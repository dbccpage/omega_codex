// Four-dimensional bisection for the projection that forgets the fifth ray phase.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::int64_t;
constexpr Integer unit = 1 << 20;
struct Interval { Integer lo, hi; };
struct Complex { Interval re, im; };
using Columns = std::array<Complex, 6>;
using Label = std::array<Interval, 5>;
struct Equation { Interval p, q, t; };  // p*x + q*y = t with x²+y²=1
using Equations = std::array<Equation, 6>;

Integer floor_div(Integer n, Integer d) { return n/d - (n%d < 0); }  // d > 0
Integer ceil_div(Integer n, Integer d) { return -floor_div(-n,d); }
Interval add(Interval a, Interval b) { return {a.lo+b.lo, a.hi+b.hi}; }
Interval neg(Interval a) { return {-a.hi,-a.lo}; }
Interval sub(Interval a, Interval b) { return add(a,neg(b)); }
bool contains(Interval a, Integer x) { return a.lo<=x && x<=a.hi; }
bool intersect(Interval &a, Interval b) {
    a = {std::max(a.lo,b.lo),std::min(a.hi,b.hi)};
    return a.lo<=a.hi;
}
Interval mul(Interval a, Interval b) {
    auto v = {a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi};
    return {floor_div(*std::min_element(v.begin(),v.end()),unit),
            ceil_div(*std::max_element(v.begin(),v.end()),unit)};
}
Interval square(Interval a) {
    Integer l=std::max({Integer(0),a.lo,-a.hi}), h=std::max(-a.lo,a.hi);
    return {floor_div(l*l,unit),ceil_div(h*h,unit)};
}
Interval divide(Interval a, Interval b) {
    if (b.hi<0) return divide(neg(a),neg(b));
    if (b.lo<=0) throw std::runtime_error("denominator contains zero");
    return {floor_div(unit*a.lo,a.lo<0 ? b.lo : b.hi),
            ceil_div(unit*a.hi,a.hi>0 ? b.lo : b.hi)};
}
Complex add(Complex a, Complex b) { return {add(a.re,b.re),add(a.im,b.im)}; }
Complex mul(Complex a, Complex b) {
    return {sub(mul(a.re,b.re),mul(a.im,b.im)), add(mul(a.re,b.im),mul(a.im,b.re))};
}
Interval norm_sq(Complex z) { return add(square(z.re),square(z.im)); }

Integer root_floor(Integer v) {
    if (v==0) return 0;
    Integer n=v*unit, bits=n;
    int order=0;
    for (int shift : {32,16,8,4,2,1}) {
        if (bits>>shift) {bits>>=shift; order+=shift;}
    }
    Integer r=Integer(1)<<((order+2)/2);
    for (;;) {
        Integer next=(r+n/r)/2;
        if (next>=r) return r;
        r=next;
    }
}
Interval roots(Interval v) {
    // Caller already rejected v.hi<0. Zero discriminant is retained.
    return {root_floor(std::max(Integer(0),v.lo)),root_floor(v.hi)+1};
}
bool tighten_circle(Interval &target, Interval other) {
    Interval radicand=sub({unit,unit},square(other));
    if (radicand.hi<0) return false;
    Interval root=roots(radicand);
    return intersect(target,{target.lo>=0 ? root.lo : -root.hi,
                             target.hi<=0 ? -root.lo : root.hi});
}

class ProjectedCover {
    int depth, grid;
    std::array<Columns,6> coefficient;
    std::vector<Label> labels;
    std::vector<Complex> endpoints;
    std::array<std::vector<Columns>,4> changes;
    std::array<int,4> cell={1,1,1,1}, lows={}, highs={};
    Columns root{};
    std::uint64_t excluded=0, covered=0, forks=0;
    std::vector<std::uint64_t> terminals;

    Equations equations(const Columns &a) const {
        Equations result;
        for (int c=0;c<6;++c) {
            auto b=coefficient[c][5], w=mul({a[c].re,neg(a[c].im)},b);
            auto t=sub(sub({6*unit,6*unit},norm_sq(a[c])),norm_sq(b));
            result[c]={add(w.re,w.re),neg(add(w.im,w.im)),t};
        }
        return result;
    }
    bool possible(const Equations &eq, Complex z) const {
        if (!contains(norm_sq(z),unit)) return false;
        for (auto e : eq) {
            auto lhs=add(mul(e.p,z.re),mul(e.q,z.im));
            if (!intersect(lhs,e.t)) return false;
        }
        return true;
    }
    bool solve_pairs(const Equations &eq, Complex &z) const {
        for (int c=0;c<6;++c) for (int d=c+1;d<6;++d) {
            auto u=eq[c], v=eq[d];
            auto det=sub(mul(u.p,v.q),mul(u.q,v.p));
            if (contains(det,0)) continue;
            if (!intersect(z.re,divide(sub(mul(u.t,v.q),mul(u.q,v.t)),det)) ||
                !intersect(z.im,divide(sub(mul(u.p,v.t),mul(v.p,u.t)),det))) return false;
        }
        return true;
    }
    bool tighten(const Equations &eq, const Columns &a, Complex &z) const {
        for (int pass=0;pass<2;++pass) {
            for (int c=0;c<6;++c) {
                auto e=eq[c];
                if (!contains(e.p,0) && !intersect(z.re,divide(sub(e.t,mul(e.q,z.im)),e.p))) return false;
                if (!contains(e.q,0) && !intersect(z.im,divide(sub(e.t,mul(e.p,z.re)),e.q))) return false;
                if (!contains(norm_sq(add(a[c],mul(coefficient[c][5],z))),6*unit)) return false;
            }
            if (!tighten_circle(z.re,z.im) || !tighten_circle(z.im,z.re)) return false;
        }
        return possible(eq,z);
    }
    bool excludes_arc(Integer low, Integer high, Complex z, const Columns &a, const Equations &eq) const {
        // Each gap lies in one closed quadrant, where both coordinates are monotone.
        auto l=endpoints[low], h=endpoints[high];
        if (!intersect(z.re,{std::min(l.re.lo,h.re.lo),std::max(l.re.hi,h.re.hi)}) ||
            !intersect(z.im,{std::min(l.im.lo,h.im.lo),std::max(l.im.hi,h.im.hi)}) ||
            !tighten(eq,a,z)) return true;
        for (auto e : eq) {
            auto len=add(square(e.p),square(e.q)), disc=sub(len,square(e.t));
            if (disc.hi<0) return true;
            if (len.lo<unit/4) continue;  // This column can be skipped without excluding any ray.
            auto rad=roots(disc);
            bool both_excluded=true;
            for (auto sign : {neg(rad),rad}) {
                Complex branch=z;
                if (intersect(branch.re,divide(sub(mul(e.p,e.t),mul(e.q,sign)),len)) &&
                    intersect(branch.im,divide(add(mul(e.q,e.t),mul(e.p,sign)),len)) &&
                    tighten(eq,a,branch)) { both_excluded=false; break; }
            }
            if (both_excluded) return true;
        }
        return false;
    }
    enum class Verdict { split, empty, contained };
    Verdict decide(const Columns &a) const {
        auto eq=equations(a);
        Complex z={{-unit,unit},{-unit,unit}};
        if (!possible(eq,z) || !solve_pairs(eq,z) || !tighten(eq,a,z)) return Verdict::empty;
        std::vector<Interval> allowed;
        for (const auto &label : labels) {
            bool eligible=true;
            for (int j=0;j<4;++j)
                if (label[j].lo>lows[j] || label[j].hi<highs[j]) {eligible=false; break;}
            if (!eligible) continue;
            auto arc=label[4];
            auto cross=[&](Complex v) {return sub(mul(v.re,z.im),mul(v.im,z.re));};
            if (cross(endpoints[arc.lo]).lo>=0 && cross(endpoints[arc.hi]).hi<=0)
                return Verdict::contained;
            allowed.push_back(arc);
        }
        std::sort(allowed.begin(),allowed.end(),[](auto x,auto y) {return x.lo<y.lo;});
        for (int quadrant=0;quadrant<4;++quadrant) {
            Integer next=quadrant*grid/4, end=(quadrant+1)*grid/4;
            for (auto arc : allowed) {
                if (arc.hi<=next) continue;
                if (arc.lo>=end) break;
                if (next<arc.lo && !excludes_arc(next,arc.lo,z,a,eq)) return Verdict::split;
                next=std::max(next,arc.hi);
                if (next>=end) break;
            }
            if (next<end && !excludes_arc(next,end,z,a,eq)) return Verdict::split;
        }
        return allowed.empty() ? Verdict::empty : Verdict::contained;
    }
    void visit(int level,const Columns &sums) {
        auto verdict=decide(sums);
        if (verdict!=Verdict::split) {
            ++terminals[level];
            if (verdict==Verdict::empty) ++excluded; else ++covered;
            return;
        }
        if (level==4*depth) throw std::runtime_error("unresolved projected cell at depth "+std::to_string(level));
        ++forks;
        int j=level%4, parent=cell[j], low=lows[j], high=highs[j], mid=(low+high)/2;
        for (int side : {0,1}) {
            int child=2*parent+side;
            cell[j]=child; lows[j]=side ? mid : low; highs[j]=side ? high : mid;
            Columns next;
            for (int c=0;c<6;++c) next[c]=add(sums[c],changes[j][child][c]);
            visit(level+1,next);
        }
        cell[j]=parent; lows[j]=low; highs[j]=high;
    }
public:
    explicit ProjectedCover(std::istream &in) {
        int bits,count;
        if (!(in>>depth>>bits>>count) || depth<8 || depth>12 || bits!=20 || count<1 || count>128)
            throw std::runtime_error("invalid input dimensions");
        grid=1<<depth; highs.fill(grid); terminals.resize(4*depth+1);
        auto read_rect=[&](Integer limit) {
            Complex z;
            if (!(in>>z.re.lo>>z.re.hi>>z.im.lo>>z.im.hi) || z.re.lo>z.re.hi || z.im.lo>z.im.hi ||
                z.re.lo < -limit || z.im.lo < -limit || z.re.hi>limit || z.im.hi>limit)
                throw std::runtime_error("invalid rectangle");
            return z;
        };
        for (auto &column : coefficient) for (auto &z : column) z=read_rect(2*unit);
        labels.resize(count);
        for (auto &label : labels) for (auto &v : label) {
            if (!(in>>v.lo>>v.hi) || v.lo<0 || v.hi>grid || v.lo>=v.hi || 8*(v.hi-v.lo)>grid)
                throw std::runtime_error("invalid label arc");
        }
        std::vector<Complex> arcs(2*grid);
        for (int i=1;i<2*grid;++i) arcs[i]=read_rect(unit);
        for (int i=0;i<=grid;++i) endpoints.push_back(read_rect(unit));
        std::string extra;
        if (in>>extra) throw std::runtime_error("extra input");
        for (int c=0;c<6;++c) root[c]=coefficient[c][0];
        for (int j=0;j<4;++j) {
            changes[j].resize(2*grid);
            for (int id=1;id<2*grid;++id) for (int c=0;c<6;++c) {
                auto term=mul(coefficient[c][j+1],arcs[id]);
                if (id==1) {root[c]=add(root[c],term); continue;}
                auto p=mul(coefficient[c][j+1],arcs[id/2]);
                changes[j][id][c]={{term.re.lo-p.re.lo,term.re.hi-p.re.hi},
                                   {term.im.lo-p.im.lo,term.im.hi-p.im.hi}};
            }
        }
    }
    void run() {
        visit(0,root);
        std::uint64_t cells=1;
        for (auto n : terminals) {
            if (n>cells) throw std::runtime_error("invalid projected volume");
            cells=2*(cells-n);
        }
        if (cells || forks+1!=excluded+covered) throw std::runtime_error("incomplete projected cover");
        std::cout<<"{\"excluded\":"<<excluded<<",\"covered\":"<<covered<<",\"terminals_by_depth\":[";
        for (std::size_t i=0;i<terminals.size();++i) std::cout<<(i?",":"")<<terminals[i];
        std::cout<<"]}\n";
    }
};

int main(int argc,char **argv) {
    try {
        if (argc!=2) throw std::runtime_error("usage: fiber_coverage INPUT");
        std::ifstream file(argv[1]);
        ProjectedCover(file).run();
    } catch (const std::exception &e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
