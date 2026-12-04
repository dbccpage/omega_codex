// Exact closed-cell traversal for the two Fourier–Diţă collars (C++17).
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::int64_t;
using Word = std::uint64_t;

struct Wide { Word high, low; };

Wide add(Wide a, Wide b) {
    Word low = a.low + b.low;
    return {a.high + b.high + (low < a.low), low};
}

// Write x = 2^32 h + l, then x² = 2^64 h² + 2^33 hl + l².
Wide square(Word x) {
    Word l = static_cast<std::uint32_t>(x), h = x >> 32, cross = l*h;
    return add({h*h + (cross >> 31), cross << 33}, {0, l*l});
}

bool less(Wide a, Wide b) {
    return a.high < b.high || (a.high == b.high && a.low < b.low);
}

struct Range { Integer lo, hi; };
struct Rect { Range re, im; };
using Columns = std::array<Rect, 6>;
using Label = std::array<Range, 5>;

Range product(Range a, Range b) {
    std::array<Integer, 4> endpoints = {a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi};
    auto extrema = std::minmax_element(endpoints.begin(), endpoints.end());
    return {*extrema.first, *extrema.second};
}

Rect product(Rect a, Rect b) {
    Range xx = product(a.re, b.re), yy = product(a.im, b.im);
    Range xy = product(a.re, b.im), yx = product(a.im, b.re);
    return {{xx.lo-yy.hi, xx.hi-yy.lo}, {xy.lo+yx.lo, xy.hi+yx.hi}};
}

Rect add(Rect a, Rect b) {
    return {{a.re.lo+b.re.lo, a.re.hi+b.re.hi}, {a.im.lo+b.im.lo, a.im.hi+b.im.hi}};
}

// Adding this to the parent's sum replaces the exact endpoints of one term.
Rect endpoint_change(Rect child, Rect parent) {
    return {{child.re.lo-parent.re.lo, child.re.hi-parent.re.hi},
            {child.im.lo-parent.im.lo, child.im.hi-parent.im.hi}};
}

Word min_abs(Range z) { return std::max<Integer>({0, z.lo, -z.hi}); }
Word max_abs(Range z) { return std::max(-z.lo, z.hi); }

Rect read_rect(std::istream &in, Integer limit) {
    Rect r;
    if (!(in >> r.re.lo >> r.re.hi >> r.im.lo >> r.im.hi)
        || r.re.lo > r.re.hi || r.im.lo > r.im.hi
        || r.re.lo < -limit || r.im.lo < -limit || r.re.hi > limit || r.im.hi > limit)
        throw std::runtime_error("invalid rectangle");
    return r;
}

template<class Container>
void print_array(const Container &items) {
    std::cout << '[';
    for (std::size_t i = 0; i < items.size(); ++i) {
        if (i) std::cout << ',';
        std::cout << items[i];
    }
    std::cout << ']';
}

class Replay {
    using LabelMask = std::array<Word, 2>;
    static constexpr Integer matrix_unit = 1 << 20;
    Wide target{};
    Columns root{};
    std::array<std::vector<Columns>, 5> changes;
    std::array<std::vector<LabelMask>, 5> membership;
    std::array<int, 5> cell = {1, 1, 1, 1, 1};
    std::array<Word, 6> excluded{};
    std::vector<Word> hits, terminals;
    Word contained = 0, forks = 0;
    int max_depth = 0, limit = 0;

    int containing_label() const {
        LabelMask mask = membership[0][cell[0]];
        for (int axis = 1; axis < 5; ++axis) {
            const auto &current = membership[axis][cell[axis]];
            mask[0] &= current[0];
            mask[1] &= current[1];
        }
        for (int word = 0; word < 2; ++word) {
            if (mask[word]) {
                int bit = 0;
                while (!(mask[word] & (Word(1) << bit))) ++bit;
                return word*64 + bit;
            }
        }
        return -1;
    }

    int excluding_column(const Columns &sums) const {
        for (int c = 0; c < 6; ++c) {
            const auto &r = sums[c];
            Wide lo = add(square(min_abs(r.re)), square(min_abs(r.im)));
            Wide hi = add(square(max_abs(r.re)), square(max_abs(r.im)));
            if (less(target, lo) || less(hi, target)) return c;
        }
        return -1;
    }

    void visit(int depth, const Columns &sums) {
        int label = containing_label();
        int column = label < 0 ? excluding_column(sums) : -1;
        if (label >= 0 || column >= 0) {
            if (label >= 0) {
                ++hits[label];
                ++contained;
            } else {
                ++excluded[column];
            }
            ++terminals[depth];
            max_depth = std::max(max_depth, depth);
            return;
        }
        if (depth == limit)
            throw std::runtime_error("unresolved closed cell at depth " + std::to_string(depth));

        ++forks;
        int axis = depth % 5, parent = cell[axis];
        for (int child : {2*parent, 2*parent+1}) {
            cell[axis] = child;
            Columns next;
            for (int c = 0; c < 6; ++c) next[c] = add(sums[c], changes[axis][child][c]);
            visit(depth+1, next);
        }
        cell[axis] = parent;
    }

public:
    explicit Replay(std::istream &in) {
        int depth, bits, label_count;
        // At most 2^(5*12) leaves, so all counts fit in one unsigned word.
        if (!(in >> depth >> bits >> label_count) || depth < 9 || depth > 12
            || bits < 12 || bits > 34 || label_count < 1 || label_count > 128)
            throw std::runtime_error("invalid dimensions");
        int grid = 1 << depth;
        Integer phase_unit = Integer(1) << bits;
        limit = 5*depth;
        terminals.resize(limit+1);
        hits.resize(label_count);
        Wide unit_squared = square(Word(matrix_unit*phase_unit));
        for (int i = 0; i < 6; ++i) target = add(target, unit_squared);

        std::array<Columns, 6> coefficients;
        for (auto &column : coefficients)
            for (auto &entry : column) entry = read_rect(in, 2*matrix_unit);
        std::vector<Label> labels(label_count);
        for (auto &label : labels) {
            for (auto &axis : label) {
                if (!(in >> axis.lo >> axis.hi) || axis.lo < 0 || axis.hi > grid
                    || axis.lo >= axis.hi || 8*(axis.hi-axis.lo) > grid)
                    throw std::runtime_error("invalid label bounds or self-exclusion");
            }
        }
        std::vector<Rect> arcs(2*grid);
        for (int id = 1; id < 2*grid; ++id) arcs[id] = read_rect(in, phase_unit);
        std::string extra;
        if (in >> extra) throw std::runtime_error("extra input");

        Rect unit_ray = {{phase_unit, phase_unit}, {0, 0}};
        for (int c = 0; c < 6; ++c) root[c] = product(coefficients[c][0], unit_ray);
        for (int axis = 0; axis < 5; ++axis) {
            changes[axis].resize(2*grid);
            membership[axis].resize(2*grid);
            for (int level = 0; level <= depth; ++level) {
                int count = 1 << level, step = grid/count;
                for (int k = 0; k < count; ++k) {
                    int id = count+k, lo = k*step, hi = lo+step;
                    for (int j = 0; j < label_count; ++j) {
                        if (labels[j][axis].lo <= lo && hi <= labels[j][axis].hi)
                            membership[axis][id][j/64] |= Word(1) << (j%64);
                    }
                    for (int c = 0; c < 6; ++c) {
                        auto coefficient = coefficients[c][axis+1];
                        Rect term = product(coefficient, arcs[id]);
                        if (id == 1) root[c] = add(root[c], term);
                        else changes[axis][id][c] = endpoint_change(term, product(coefficient, arcs[id/2]));
                    }
                }
            }
        }
    }

    void run() {
        visit(0, root);
        Word open = 1, leaves = 0, excluded_count = 0;
        for (Word count : terminals) {
            if (count > open) throw std::runtime_error("invalid dyadic volume");
            open = 2*(open-count);
            leaves += count;
        }
        for (Word count : excluded) excluded_count += count;
        if (open || leaves != forks+1 || leaves != excluded_count+contained)
            throw std::runtime_error("incomplete cell partition");
        std::cout << "{\"excluded\":" << excluded_count << ",\"contained\":" << contained
                  << ",\"forks\":" << forks << ",\"max_total_depth\":" << max_depth
                  << ",\"closed_cube_volume\":\"1\",\"exclusions_by_column\":";
        print_array(excluded);
        std::cout << ",\"hits_by_label\":";
        print_array(hits);
        std::cout << ",\"terminal_counts_by_depth\":";
        print_array(terminals);
        std::cout << "}\n";
    }
};

int main(int argc, char **argv) {
    try {
        if (argc != 2) throw std::runtime_error("usage: coverage INPUT");
        std::ifstream in(argv[1]);
        Replay(in).run();
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
