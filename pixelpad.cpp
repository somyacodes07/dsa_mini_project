// PixelPad - Pixel Art Editor
// Group Case Study 9 | DSA-II | Modules I, IV, V
//
//   Part A  paint bucket      flood fill, BFS with a hand-made queue
//   Part B  area statistics   2D prefix sums
//   Part C  colour counter    hand-made hash table
//   Part D  row compressor    run-length encoding with two pointers
//   Menu    joins the four parts on one shared picture
//
// Library use is limited to helpers: vector, string, streams, chrono, random.

#include <iostream>
#include <fstream>
#include <sstream>
#include <iomanip>
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>
#include <random>
using namespace std;

// ===========================================================================
// Shared data and small helpers
// ===========================================================================
struct Picture {                         // grid of colour tokens: "R", "W", "#ff8800" ...
    int rows = 0, cols = 0;
    vector<string> px;                   // row-major
    bool empty() const { return rows == 0; }
    string& at(int r, int c) { return px[(size_t)r * cols + c]; }
    const string& at(int r, int c) const { return px[(size_t)r * cols + c]; }
};

struct Brightness {                      // grid of brightness values 0..255
    int rows = 0, cols = 0;
    vector<int> v;
    bool empty() const { return rows == 0; }
    int at(int r, int c) const { return v[(size_t)r * cols + c]; }
};

static string trim(const string& s) {
    size_t a = s.find_first_not_of(" \t\r\n");
    if (a == string::npos) return "";
    size_t b = s.find_last_not_of(" \t\r\n");
    return s.substr(a, b - a + 1);
}

static vector<string> split(const string& line) {
    vector<string> out;
    istringstream ss(line);
    string t;
    while (ss >> t) out.push_back(t);
    return out;
}

static bool parseInt(const string& t, int& out) {
    if (t.empty() || t.size() > 9) return false;
    size_t i = (t[0] == '-') ? 1 : 0;
    if (i == t.size()) return false;
    for (; i < t.size(); i++)
        if (!isdigit((unsigned char)t[i])) return false;
    out = stoi(t);
    return true;
}

// reads a text grid, one row per line; every row must have the same width
static bool readGrid(const string& path, vector<vector<string>>& rows, string& err) {
    ifstream in(path);
    if (!in) { err = "cannot open '" + path + "'"; return false; }
    string raw;
    int lineNo = 0;
    while (getline(in, raw)) {
        lineNo++;
        vector<string> t = split(raw);
        if (t.empty()) continue;
        if (!rows.empty() && t.size() != rows[0].size()) {
            err = "line " + to_string(lineNo) + " has " + to_string(t.size()) +
                  " values, expected " + to_string(rows[0].size());
            return false;
        }
        rows.push_back(t);
    }
    if (rows.empty()) { err = "file has no rows"; return false; }
    return true;
}

static Picture makePicture(const vector<vector<string>>& g) {
    Picture p;
    p.rows = (int)g.size();
    p.cols = (int)g[0].size();
    for (auto& row : g)
        for (auto& t : row) p.px.push_back(t);
    return p;
}

static bool makeBrightness(const vector<vector<string>>& g, Brightness& b, string& err) {
    Brightness tmp;
    tmp.rows = (int)g.size();
    tmp.cols = (int)g[0].size();
    for (auto& row : g)
        for (auto& t : row) {
            int x;
            if (!parseInt(t, x) || x < 0 || x > 255) {
                err = "'" + t + "' is not a brightness value from 0 to 255";
                return false;
            }
            tmp.v.push_back(x);
        }
    b = tmp;
    return true;
}

static void showPicture(const Picture& p) {
    size_t w = 1;
    for (auto& s : p.px) w = max(w, s.size());
    for (int r = 0; r < p.rows; r++) {
        cout << "  ";
        for (int c = 0; c < p.cols; c++) cout << left << setw((int)w + 1) << p.at(r, c);
        cout << right << '\n';
    }
}

// ===========================================================================
// PART A - Paint bucket: flood fill with BFS
// ===========================================================================
// Circular queue of pixel ids. Capacity = number of pixels, which is enough
// because a pixel is recoloured at the moment it is queued and so is queued once.
class PixelQueue {
    vector<int> buf;
    size_t head = 0, used = 0;
public:
    explicit PixelQueue(size_t cap) : buf(cap) {}
    bool empty() const { return used == 0; }
    void push(int id) { buf[(head + used) % buf.size()] = id; used++; }
    int pop() {
        int id = buf[head];
        head = (head + 1) % buf.size();
        used--;
        return id;
    }
};

// returns the number of pixels recoloured; (r, c) is 0-based and already checked
static int floodFill(Picture& img, int r, int c, const string& to) {
    const string from = img.at(r, c);
    if (from == to) return 0;                    // already that colour: stop before queueing

    static const int dr[4] = {-1, 1, 0, 0};
    static const int dc[4] = {0, 0, -1, 1};
    PixelQueue q((size_t)img.rows * img.cols);
    img.at(r, c) = to;
    q.push(r * img.cols + c);

    int changed = 0;
    while (!q.empty()) {
        int id = q.pop();
        changed++;
        int pr = id / img.cols, pc = id % img.cols;
        for (int k = 0; k < 4; k++) {
            int nr = pr + dr[k], nc = pc + dc[k];
            if (nr < 0 || nr >= img.rows || nc < 0 || nc >= img.cols) continue;
            if (img.at(nr, nc) != from) continue;
            img.at(nr, nc) = to;                 // recolour now so it cannot be queued twice
            q.push(nr * img.cols + nc);
        }
    }
    return changed;
}

// brute force for the benchmark: without a queue the only way to find "the next
// pixels to recolour" is to sweep the whole picture once per ring of growth
static int floodFillRescan(Picture& img, int r, int c, const string& to) {
    const string from = img.at(r, c);
    if (from == to) return 0;
    vector<int> ring((size_t)img.rows * img.cols, -1);   // sweep number in which a pixel joined
    img.at(r, c) = to;
    ring[(size_t)r * img.cols + c] = 0;
    int changed = 1;
    for (int pass = 1; ; pass++) {
        bool grew = false;
        for (int i = 0; i < img.rows; i++)
            for (int j = 0; j < img.cols; j++) {
                if (ring[(size_t)i * img.cols + j] != -1 || img.at(i, j) != from) continue;
                bool touches = (i > 0 && ring[(size_t)(i - 1) * img.cols + j] == pass - 1) ||
                               (i + 1 < img.rows && ring[(size_t)(i + 1) * img.cols + j] == pass - 1) ||
                               (j > 0 && ring[(size_t)i * img.cols + j - 1] == pass - 1) ||
                               (j + 1 < img.cols && ring[(size_t)i * img.cols + j + 1] == pass - 1);
                if (!touches) continue;
                img.at(i, j) = to;
                ring[(size_t)i * img.cols + j] = pass;
                changed++;
                grew = true;
            }
        if (!grew) break;
    }
    return changed;
}

// ===========================================================================
// PART B - Area statistics: 2D prefix sums
// ===========================================================================
// P has an extra row 0 and column 0 of zeros, so no query ever needs an "if r1 == 1" case.
class AreaStats {
    int R = 0, C = 0;
    vector<long long> P;
    long long& cell(int r, int c) { return P[(size_t)r * (C + 1) + c]; }
    long long get(int r, int c) const { return P[(size_t)r * (C + 1) + c]; }
public:
    void build(const Brightness& b) {
        R = b.rows;
        C = b.cols;
        P.assign((size_t)(R + 1) * (C + 1), 0);
        for (int r = 1; r <= R; r++)
            for (int c = 1; c <= C; c++)
                cell(r, c) = b.at(r - 1, c - 1) + cell(r - 1, c) + cell(r, c - 1) - cell(r - 1, c - 1);
    }
    bool ready() const { return R > 0; }
    int rows() const { return R; }
    int cols() const { return C; }
    // rows and columns are 1-based and inclusive, as the user types them
    bool inside(int r1, int c1, int r2, int c2) const {
        return r1 >= 1 && r1 <= r2 && r2 <= R && c1 >= 1 && c1 <= c2 && c2 <= C;
    }
    long long sum(int r1, int c1, int r2, int c2) const {
        return get(r2, c2) - get(r1 - 1, c2) - get(r2, c1 - 1) + get(r1 - 1, c1 - 1);
    }
    double average(int r1, int c1, int r2, int c2) const {
        return (double)sum(r1, c1, r2, c2) / ((double)(r2 - r1 + 1) * (c2 - c1 + 1));
    }
    void show() const {
        for (int r = 0; r <= R; r++) {
            cout << "  ";
            for (int c = 0; c <= C; c++) cout << setw(5) << get(r, c);
            cout << '\n';
        }
    }
};

static long long sumBrute(const Brightness& b, int r1, int c1, int r2, int c2) {
    long long s = 0;
    for (int r = r1 - 1; r < r2; r++)
        for (int c = c1 - 1; c < c2; c++) s += b.at(r, c);
    return s;
}

// ===========================================================================
// PART C - Colour counter: hash table, colour -> number of pixels
// ===========================================================================
// Separate chaining, FNV-1a hash, table doubles when distinct colours reach the
// bucket count. Nodes are also listed in first-seen order so output is stable.
class ColourTable {
    struct Node {
        string key;
        int count;
        Node* next;
    };
    vector<Node*> slot;
    vector<Node*> seen;                          // first-seen order

    static size_t fnv1a(const string& s) {
        size_t h = 1469598103934665603ULL;
        for (unsigned char c : s) { h ^= c; h *= 1099511628211ULL; }
        return h;
    }
    void grow() {
        vector<Node*> prev(slot.size() * 2, nullptr);
        prev.swap(slot);
        for (Node* n : prev)
            while (n) {
                Node* nx = n->next;
                size_t i = fnv1a(n->key) % slot.size();
                n->next = slot[i];
                slot[i] = n;
                n = nx;
            }
    }
public:
    ColourTable() : slot(8, nullptr) {}
    ColourTable(const ColourTable&) = delete;
    ColourTable& operator=(const ColourTable&) = delete;
    ~ColourTable() {
        for (Node* n : slot)
            while (n) { Node* nx = n->next; delete n; n = nx; }
    }

    void add(const string& key) {
        for (Node* n = slot[fnv1a(key) % slot.size()]; n; n = n->next)
            if (n->key == key) { n->count++; return; }
        if (seen.size() >= slot.size()) grow();
        size_t i = fnv1a(key) % slot.size();
        slot[i] = new Node{key, 1, slot[i]};
        seen.push_back(slot[i]);
    }
    int distinct() const { return (int)seen.size(); }
    const string& keyAt(int i) const { return seen[i]->key; }
    int countAt(int i) const { return seen[i]->count; }
    int mostUsed() const {                       // index of the biggest count, first seen wins a tie
        int best = 0;
        for (int i = 1; i < distinct(); i++)
            if (seen[i]->count > seen[best]->count) best = i;
        return best;
    }
};

static void countColours(const Picture& img, ColourTable& t) {
    for (const string& c : img.px) t.add(c);     // one pass over the grid
}

static string countsLine(const ColourTable& t) {
    vector<int> order;
    for (int i = 0; i < t.distinct(); i++) order.push_back(i);
    stable_sort(order.begin(), order.end(), [&](int a, int b) { return t.countAt(a) > t.countAt(b); });
    string s;
    for (size_t k = 0; k < order.size(); k++) {
        if (k) s += ", ";
        s += t.keyAt(order[k]) + " " + to_string(t.countAt(order[k]));
    }
    return s;
}

// ===========================================================================
// PART D - Row compressor: run-length encoding with two pointers
// ===========================================================================
struct Run {
    string colour;
    int len;
};

static vector<Run> encodeRow(const Picture& img, int r) {
    vector<Run> out;
    int i = 0;
    while (i < img.cols) {
        int j = i;
        while (j < img.cols && img.at(r, j) == img.at(r, i)) j++;   // j runs to the end of the run
        out.push_back({img.at(r, i), j - i});
        i = j;                                                       // next run starts where this one ended
    }
    return out;
}

static vector<string> decodeRow(const vector<Run>& runs) {
    vector<string> row;
    for (const Run& r : runs)
        for (int k = 0; k < r.len; k++) row.push_back(r.colour);
    return row;
}

static string runsText(const vector<Run>& runs) {
    string s;
    for (size_t k = 0; k < runs.size(); k++) {
        if (k) s += ' ';
        s += runs[k].colour + to_string(runs[k].len);
    }
    return s;
}

// ===========================================================================
// Session: the one set of data every menu option works on
// ===========================================================================
struct Session {
    Picture img;
    Brightness heat;
    AreaStats stats;
    vector<vector<Run>> packed;                  // result of the last compress
    bool hasPacked = false;
};

static void loadSample(Session& s) {
    const char* pic[4] = {"R R B B B", "R W W B G", "R W W G G", "R R R G G"};
    const char* hot[3] = {"1 2 3", "4 5 6", "7 8 9"};
    vector<vector<string>> g, h;
    for (auto l : pic) g.push_back(split(l));
    for (auto l : hot) h.push_back(split(l));
    s.img = makePicture(g);
    string err;
    makeBrightness(h, s.heat, err);
    s.stats.build(s.heat);
    s.hasPacked = false;
}

// ---- menu actions ---------------------------------------------------------
static bool needPicture(const Session& s) {
    if (!s.img.empty()) return true;
    cout << "  no picture loaded, use option 1 or 2 first\n";
    return false;
}

static void doPaintBucket(Session& s, const string& line) {
    vector<string> t = split(line);
    int r, c;
    if (t.size() != 3 || !parseInt(t[0], r) || !parseInt(t[1], c)) {
        cout << "  invalid input, expected: row col colour\n";
        return;
    }
    if (r < 1 || r > s.img.rows || c < 1 || c > s.img.cols) {
        cout << "  pixel (" << r << ", " << c << ") is outside the " << s.img.rows << "x"
             << s.img.cols << " picture\n";
        return;
    }
    int n = floodFill(s.img, r - 1, c - 1, t[2]);
    if (n == 0) cout << "  pixel already has colour " << t[2] << ", 0 pixels changed\n";
    else cout << "  after filling, " << n << (n == 1 ? " pixel" : " pixels") << " changed:\n";
    showPicture(s.img);
}

static void doRectangle(Session& s, const string& line) {
    if (!s.stats.ready()) { cout << "  no brightness grid loaded, use option 1 or 3 first\n"; return; }
    vector<string> t = split(line);
    int v[4];
    if (t.size() != 4 || !parseInt(t[0], v[0]) || !parseInt(t[1], v[1]) || !parseInt(t[2], v[2]) ||
        !parseInt(t[3], v[3])) {
        cout << "  invalid input, expected: r1 c1 r2 c2\n";
        return;
    }
    if (!s.stats.inside(v[0], v[1], v[2], v[3])) {
        cout << "  rectangle must satisfy 1 <= r1 <= r2 <= " << s.stats.rows()
             << " and 1 <= c1 <= c2 <= " << s.stats.cols() << "\n";
        return;
    }
    long long total = s.stats.sum(v[0], v[1], v[2], v[3]);
    cout << "  Brightness of rows " << v[0] << "-" << v[2] << ", columns " << v[1] << "-" << v[3] << ": ";
    int area = (v[2] - v[0] + 1) * (v[3] - v[1] + 1);
    if (area > 1 && area <= 12) {                // small rectangles: list the values that were added
        bool first = true;
        for (int r = v[0]; r <= v[2]; r++)
            for (int c = v[1]; c <= v[3]; c++) {
                if (!first) cout << " + ";
                cout << s.heat.at(r - 1, c - 1);
                first = false;
            }
        cout << " = ";
    }
    cout << total << ", average " << fixed << setprecision(2) << s.stats.average(v[0], v[1], v[2], v[3])
         << "\n";
}

static void doColourCount(const Session& s) {
    if (!needPicture(s)) return;
    ColourTable t;
    countColours(s.img, t);
    cout << "  Colour counts: " << countsLine(t) << "; most used: " << t.keyAt(t.mostUsed()) << "; "
         << t.distinct() << (t.distinct() == 1 ? " colour" : " different colours") << "\n";
}

static void doCompress(Session& s, const string& line) {
    if (!needPicture(s)) return;
    int row;
    if (!parseInt(line, row) || row < 0 || row > s.img.rows) {
        cout << "  row must be 0 (all rows) or 1 to " << s.img.rows << "\n";
        return;
    }
    s.packed.assign(s.img.rows, {});
    size_t runs = 0;
    for (int r = 0; r < s.img.rows; r++) {
        s.packed[r] = encodeRow(s.img, r);
        runs += s.packed[r].size();
        if (row == 0 || row == r + 1)
            cout << "  Row " << r + 1 << " compressed: " << runsText(s.packed[r]) << "\n";
    }
    s.hasPacked = true;
    cout << "  whole picture: " << s.img.px.size() << " pixels stored as " << runs << " runs\n";
}

static void doDecode(const Session& s) {
    if (!s.hasPacked) { cout << "  nothing compressed yet, use option 8 first\n"; return; }
    Picture back;
    back.rows = (int)s.packed.size();
    back.cols = s.img.cols;
    for (auto& runs : s.packed)
        for (auto& c : decodeRow(runs)) back.px.push_back(c);
    cout << "  decoded picture:\n";
    showPicture(back);
    cout << (back.px == s.img.px ? "  matches the current picture\n"
                                 : "  differs from the current picture (it was edited after compressing)\n");
}

static void loadPicture(Session& s, const string& path) {
    vector<vector<string>> g;
    string err;
    if (!readGrid(path, g, err)) { cout << "  " << err << "\n"; return; }
    s.img = makePicture(g);
    s.hasPacked = false;
    cout << "  loaded picture " << s.img.rows << "x" << s.img.cols << "\n";
}

static void loadBrightness(Session& s, const string& path) {
    vector<vector<string>> g;
    string err;
    Brightness b;
    if (!readGrid(path, g, err) || !makeBrightness(g, b, err)) { cout << "  " << err << "\n"; return; }
    s.heat = b;
    s.stats.build(b);
    cout << "  loaded brightness grid " << b.rows << "x" << b.cols << "\n";
}

// the sample from the case study, printed in the order of the expected output
static void runSample(Session& s) {
    loadSample(s);
    ColourTable before;
    countColours(s.img, before);
    cout << "  Colour counts before filling: " << countsLine(before)
         << "; most used: " << before.keyAt(before.mostUsed()) << "\n";
    int n = floodFill(s.img, 1, 1, "Y");
    cout << "  After filling, " << n << " pixels changed:\n";
    showPicture(s.img);
    cout << "  Row 1 compressed: " << runsText(encodeRow(s.img, 0)) << "; row 4 compressed: "
         << runsText(encodeRow(s.img, 3)) << "\n";
    long long total = s.stats.sum(2, 2, 3, 3);
    cout << "  Brightness of rows 2-3, columns 2-3: " << s.heat.at(1, 1) << " + " << s.heat.at(1, 2)
         << " + " << s.heat.at(2, 1) << " + " << s.heat.at(2, 2) << " = " << total << "\n";
}

// ===========================================================================
// Benchmark: each part against its brute-force version
// ===========================================================================
using Clock = chrono::steady_clock;
static double usSince(Clock::time_point t0) {
    return chrono::duration<double, micro>(Clock::now() - t0).count();
}

static void benchmark() {
    mt19937 rng(9);
    volatile long long sink = 0;
    auto best = [](int reps, auto&& fn) {
        double b = 1e18;
        for (int r = 0; r < reps; r++) {
            auto t0 = Clock::now();
            fn();
            b = min(b, usSince(t0));
        }
        return b;
    };
    auto row = [&](const string& title, double fast, double slow) {
        cout << left << setw(56) << ("  " + title) << right << setw(12) << setprecision(0) << fixed << fast
             << setw(14) << slow << setw(8) << setprecision(1) << slow / max(fast, 1.0) << "x\n";
    };

    cout << left << setw(56) << "  task" << right << setw(12) << "ours (us)" << setw(14)
         << "brute (us)" << setw(9) << "ratio" << "\n  " << string(89, '-') << "\n";

    // A: 300x300 picture, mostly white with 5% black noise, fill from the corner
    Picture big;
    big.rows = big.cols = 300;
    for (int i = 0; i < 300 * 300; i++) big.px.push_back(rng() % 20 == 0 ? "K" : "W");
    big.px[0] = "W";
    int a1 = 0, a2 = 0;
    double bfsT = best(3, [&] { Picture p = big; a1 = floodFill(p, 0, 0, "Y"); });
    double scanT = best(3, [&] { Picture p = big; a2 = floodFillRescan(p, 0, 0, "Y"); });
    row("A  paint bucket, 300x300: BFS vs sweep per ring", bfsT, scanT);

    // B: 1000x1000 brightness, 1000 random rectangles
    Brightness hb;
    hb.rows = hb.cols = 1000;
    for (int i = 0; i < 1000 * 1000; i++) hb.v.push_back(rng() % 256);
    AreaStats as;
    double buildT = best(3, [&] { as.build(hb); });
    struct Q { int r1, c1, r2, c2; };
    vector<Q> qs;
    for (int i = 0; i < 1000; i++) {
        int r1 = rng() % 1000 + 1, r2 = rng() % 1000 + 1, c1 = rng() % 1000 + 1, c2 = rng() % 1000 + 1;
        qs.push_back({min(r1, r2), min(c1, c2), max(r1, r2), max(c1, c2)});
    }
    bool same = true;
    double prefT = best(3, [&] { for (auto& q : qs) sink += as.sum(q.r1, q.c1, q.r2, q.c2); });
    double sumT = best(3, [&] { for (auto& q : qs) sink += sumBrute(hb, q.r1, q.c1, q.r2, q.c2); });
    for (auto& q : qs) same = same && as.sum(q.r1, q.c1, q.r2, q.c2) == sumBrute(hb, q.r1, q.c1, q.r2, q.c2);
    row("B  1000 rectangle sums, 1000x1000: prefix vs add up", prefT, sumT);

    // C: 500x500 picture with 200 different hex colours
    vector<string> pal;
    for (int i = 0; i < 200; i++) {
        char buf[16];
        snprintf(buf, sizeof buf, "#%06x", (unsigned)(rng() & 0xffffff));
        pal.push_back(buf);
    }
    Picture col;
    col.rows = col.cols = 500;
    for (int i = 0; i < 500 * 500; i++) col.px.push_back(pal[rng() % 200]);
    double hashT = best(3, [&] { ColourTable t; countColours(col, t); sink += t.distinct(); });
    double listT = best(3, [&] {
        vector<pair<string, int>> found;         // brute force: a plain list searched pixel by pixel
        for (auto& p : col.px) {
            bool hit = false;
            for (auto& f : found)
                if (f.first == p) { f.second++; hit = true; break; }
            if (!hit) found.push_back({p, 1});
        }
        sink += found.size();
    });
    row("C  colour count, 500x500, 200 colours: hash vs list", hashT, listT);

    cout << "\n  checks    fill results equal: " << (a1 == a2 ? "yes" : "NO") << " (" << a1
         << " pixels)   rectangle sums equal: " << (same ? "yes" : "NO") << "\n"
         << "  B build   prefix table for 1000x1000 built once in " << setprecision(0) << fixed << buildT
         << " us\n";

    // D: how much one 1000-pixel row shrinks for different patterns
    cout << "\n  D  one row of 1000 pixels\n"
         << "  " << left << setw(30) << "pattern" << right << setw(8) << "runs" << setw(14) << "stored items"
         << setw(12) << "vs 1000" << "\n  " << string(64, '-') << "\n";
    auto rle = [&](const string& name, auto&& colourAt) {
        Picture p;
        p.rows = 1;
        p.cols = 1000;
        for (int i = 0; i < 1000; i++) p.px.push_back(colourAt(i));
        size_t runs = encodeRow(p, 0).size();
        cout << "  " << left << setw(30) << name << right << setw(8) << runs << setw(14) << runs * 2
             << setw(11) << setprecision(1) << fixed << 100.0 * runs * 2 / 1000 << "%\n";
    };
    rle("one flat colour", [](int) { return string("W"); });
    rle("stripes 10 pixels wide", [](int i) { return string(i / 10 % 2 ? "B" : "W"); });
    mt19937 r2(5);
    vector<int> noise(1000);
    for (auto& x : noise) x = r2() % 2;
    rle("random two colours", [&](int i) { return string(noise[i] ? "B" : "W"); });
    rle("alternating every pixel", [](int i) { return string(i % 2 ? "B" : "W"); });
    (void)sink;
}

// ===========================================================================
// Menu
// ===========================================================================
static bool readLine(const string& prompt, string& out) {
    cout << prompt << flush;
    if (!getline(cin, out)) return false;
    out = trim(out);
    return true;
}

static void printMenu() {
    cout << "\n  ===== PixelPad : Pixel Art Editor =====\n"
         << "   1. Load the sample picture and brightness grid\n"
         << "   2. Load a picture from file\n"
         << "   3. Load a brightness grid from file\n"
         << "   4. Show picture, brightness grid and prefix table\n"
         << "   5. Paint bucket                      (Part A)\n"
         << "   6. Rectangle brightness              (Part B)\n"
         << "   7. Colour counter                    (Part C)\n"
         << "   8. Compress rows                     (Part D)\n"
         << "   9. Decode rows and check             (Part D)\n"
         << "  10. Run the full sample\n"
         << "  11. Benchmark against brute force\n"
         << "   0. Exit\n";
}

int main() {
    Session s;
    string in, arg;
    printMenu();
    while (true) {
        if (!readLine("\n  choice (m = menu)> ", in)) break;
        if (in == "0") break;

        if (in == "m" || in == "M") {
            printMenu();
        } else if (in == "1") {
            loadSample(s);
            cout << "  sample loaded: picture 4x5, brightness grid 3x3\n";
        } else if (in == "2") {
            if (!readLine("  file path> ", arg)) break;
            loadPicture(s, arg);
        } else if (in == "3") {
            if (!readLine("  file path> ", arg)) break;
            loadBrightness(s, arg);
        } else if (in == "4") {
            if (s.img.empty() && !s.stats.ready()) { cout << "  nothing loaded yet\n"; continue; }
            if (!s.img.empty()) { cout << "  picture " << s.img.rows << "x" << s.img.cols << ":\n"; showPicture(s.img); }
            if (s.stats.ready()) {
                cout << "  brightness grid " << s.heat.rows << "x" << s.heat.cols << ":\n";
                for (int r = 0; r < s.heat.rows; r++) {
                    cout << "  ";
                    for (int c = 0; c < s.heat.cols; c++) cout << setw(5) << s.heat.at(r, c);
                    cout << "\n";
                }
                cout << "  prefix-sum table (first row and column are zero padding):\n";
                s.stats.show();
            }
        } else if (in == "5") {
            if (!needPicture(s)) continue;
            if (!readLine("  row col colour> ", arg)) break;
            doPaintBucket(s, arg);
        } else if (in == "6") {
            if (!s.stats.ready()) { cout << "  no brightness grid loaded, use option 1 or 3 first\n"; continue; }
            if (!readLine("  r1 c1 r2 c2> ", arg)) break;
            doRectangle(s, arg);
        } else if (in == "7") {
            doColourCount(s);
        } else if (in == "8") {
            if (!needPicture(s)) continue;
            if (!readLine("  row (0 = all)> ", arg)) break;
            doCompress(s, arg);
        } else if (in == "9") {
            doDecode(s);
        } else if (in == "10") {
            runSample(s);
        } else if (in == "11") {
            benchmark();
        } else {
            cout << "  invalid choice, enter 0-11 (m shows the menu)\n";
        }
    }
    cout << "  bye\n";
    return 0;
}
