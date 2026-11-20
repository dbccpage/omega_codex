//! Finite computation: natural sections over many objects, the holonomy criterion against an
//! independent section search, and the hard-core hop fixtures with their holonomy group
//! orders. Port of the former `scripts/check_natural_section_holonomy_census.py`.
//!
//! OBJECTS. A finite graph; an invertible transport (a permutation of a fibre of m points)
//! on each arrow; a natural section is one fibre point per object that every arrow carries
//! to the chosen point of its target; the holonomy at a base object is the group generated
//! by the transports of closed walks at that base.
//! PART A. For chains P2..P6, triangle, square, star K1,3 and the 2x3 ladder (one arrow per
//! edge, lower vertex to higher) EVERY assignment of permutations of k points to the arrows
//! is examined at the listed (graph, k) bounds. Path (i) is a backtracking search over all
//! point choices; path (ii) is the holonomy criterion (breadth-first tree from vertex 0,
//! generators of the non-tree arrows, group closure, common fixed points). The two paths
//! share only the encoding.
//! PART B. Objects are sorted k-subsets of occupied sites of a site graph, an arrow is one
//! particle hopping to an adjacent empty site, the transport is the induced permutation of
//! sorted indices, and a section is an ordered pair of distinct indices per object.
//! NEGATIVE CASES. A claimed section failing one arrow is refused by the verifier; the
//! arrow-wise criterion and the parity criterion each disagree with the search on a named
//! instance.
//!
//! Bound: Part A k=2,3 on all nine graphs; k=4 on P2, P3, P4, triangle, square, star (not
//! run: k=4 on P5, P6 and the ladder). Part B: nine graphs at k = 2, 3, 4 plus square plus
//! a disjoint edge at k = 4. Cost: assignments examined in Part A plus configuration graphs
//! analysed in Part B; search nodes are not counted.
//!
//! A pass shows that at those bounds the two paths agree on every (assignment, start
//! point), that every chain assignment has a section through every start point, that the
//! Part B numbers equal the stored table, and that the negative cases are refused. It shows
//! nothing for larger graphs, larger k or other families, and it is not a derivation of the
//! criterion. Source of the Part B numbers: 19L57G1 at
//! 217130a61a1c591d42f746f7508ffa27b6f7b03b (research/natural_sections receipts); the code
//! is written anew. Lean counterpart: WitnessedDifference.NaturalSectionHolonomy (DER-132),
//! at these finite instances only. The expected table is
//! `data/natural_section_holonomy_expected.json`.

use crate::pyjson::{self, obj, J};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::sync::OnceLock;

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const BOUND: &str = "PartA k=2,3:P2-P6,C3,square,star,ladder; k=4:P2-P4,C3,square,star; \
PartB: nine graphs k=2,3,4 plus square_plus_edge k=4";

const MAXP: usize = 12;

/// A permutation of `len` points (at most 12: the ordered pairs of 4 indices).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Perm {
    len: u8,
    a: [u8; MAXP],
}

impl Perm {
    pub fn new(v: &[u8]) -> Perm {
        assert!(v.len() <= MAXP);
        let mut a = [0u8; MAXP];
        a[..v.len()].copy_from_slice(v);
        Perm { len: v.len() as u8, a }
    }
    pub fn id(m: usize) -> Perm {
        Perm::new(&(0..m as u8).collect::<Vec<_>>())
    }
    pub fn at(&self, x: u8) -> u8 {
        self.a[x as usize]
    }
    pub fn len(&self) -> usize {
        self.len as usize
    }
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
    pub fn as_slice(&self) -> &[u8] {
        &self.a[..self.len as usize]
    }
    /// Apply `f` first, then `self`.
    pub fn after(&self, f: &Perm) -> Perm {
        let mut a = [0u8; MAXP];
        for i in 0..f.len as usize {
            a[i] = self.a[f.a[i] as usize];
        }
        Perm { len: f.len, a }
    }
    pub fn inv(&self) -> Perm {
        let mut a = [0u8; MAXP];
        for i in 0..self.len as usize {
            a[self.a[i] as usize] = i as u8;
        }
        Perm { len: self.len, a }
    }
    pub fn is_even(&self) -> bool {
        let n = self.len as usize;
        let mut seen = [false; MAXP];
        let mut tr = 0;
        for i in 0..n {
            if !seen[i] {
                let (mut j, mut c) = (i, 0);
                while !seen[j] {
                    seen[j] = true;
                    j = self.a[j] as usize;
                    c += 1;
                }
                tr += c - 1;
            }
        }
        tr % 2 == 0
    }
}

pub type Arrow = (usize, usize, Perm);
pub type Graph = (usize, Vec<(usize, usize)>);

pub fn path_graph(n: usize) -> Graph {
    (n, (0..n.saturating_sub(1)).map(|i| (i, i + 1)).collect())
}

pub fn grid_graph(r: usize, c: usize) -> Graph {
    let mut es = Vec::new();
    for i in 0..r {
        for j in 0..c {
            let s = i * c + j;
            if j + 1 < c {
                es.push((s, s + 1));
            }
            if i + 1 < r {
                es.push((s, s + c));
            }
        }
    }
    (r * c, es)
}

pub fn graph(name: &str) -> Graph {
    match name {
        "P2" => path_graph(2),
        "P3" => path_graph(3),
        "P4" => path_graph(4),
        "P5" => path_graph(5),
        "P6" => path_graph(6),
        "triangle" => (3, vec![(0, 1), (0, 2), (1, 2)]),
        "square" => grid_graph(2, 2),
        "star" => (4, vec![(0, 1), (0, 2), (0, 3)]),
        "ladder" => grid_graph(2, 3),
        other => panic!("unknown graph {other}"),
    }
}

const ALL9: [&str; 9] = ["P2", "P3", "P4", "P5", "P6", "triangle", "square", "star", "ladder"];

pub fn assignment_bound() -> Vec<(usize, Vec<&'static str>)> {
    vec![(2, ALL9.to_vec()), (3, ALL9.to_vec()), (4, vec!["P2", "P3", "P4", "triangle", "square", "star"])]
}

pub fn all_perms(k: usize) -> Vec<Perm> {
    fn rec(k: usize, cur: &mut Vec<u8>, out: &mut Vec<Perm>) {
        if cur.len() == k {
            out.push(Perm::new(cur));
            return;
        }
        for v in 0..k as u8 {
            if !cur.contains(&v) {
                cur.push(v);
                rec(k, cur, out);
                cur.pop();
            }
        }
    }
    let mut out = Vec::new();
    rec(k, &mut Vec::new(), &mut out);
    out
}

pub fn group_closure(gens: &[Perm], m: usize) -> HashSet<Perm> {
    let ident = Perm::id(m);
    let mut seen = HashSet::from([ident]);
    let mut todo = vec![ident];
    while let Some(g) = todo.pop() {
        for h in gens {
            let x = h.after(&g);
            if seen.insert(x) {
                todo.push(x);
            }
        }
    }
    seen
}

// ---------------------------------------------------------------- verifier and search

/// True iff every arrow carries the section's point at its source to the point at its target.
pub fn verify_section(arrows: &[Arrow], section: &[u8]) -> bool {
    arrows.iter().all(|(a, b, p)| p.at(section[*a]) == section[*b])
}

/// Connected components, each in breadth-first order from its least object.
pub fn components(nobj: usize, arrows: &[Arrow]) -> Vec<Vec<usize>> {
    let mut adj = vec![Vec::new(); nobj];
    for (a, b, _) in arrows {
        adj[*a].push(*b);
        adj[*b].push(*a);
    }
    let mut seen = vec![false; nobj];
    let mut comps = Vec::new();
    for s in 0..nobj {
        if seen[s] {
            continue;
        }
        let mut order = vec![s];
        let mut q = VecDeque::from([s]);
        seen[s] = true;
        while let Some(x) = q.pop_front() {
            for &y in &adj[x] {
                if !seen[y] {
                    seen[y] = true;
                    order.push(y);
                    q.push_back(y);
                }
            }
        }
        comps.push(order);
    }
    comps
}

/// Exhaustive backtracking over all choices of a point for each object of one component
/// (given in an order). Returns, as a bit set, the points at `order[0]` that extend to a
/// natural section of the component.
pub fn search_base_points(order: &[usize], arrows: &[Arrow], m: usize) -> u32 {
    let n = order.len();
    let size = order.iter().chain(arrows.iter().flat_map(|(a, b, _)| [a, b])).max().map_or(0, |x| x + 1);
    let mut pos: Vec<Option<usize>> = vec![None; size];
    for (i, o) in order.iter().enumerate() {
        pos[*o] = Some(i);
    }
    // constraints are checked when the later endpoint is assigned
    let mut cons: Vec<Vec<(usize, usize, Perm)>> = vec![Vec::new(); n];
    for (a, b, p) in arrows {
        if let (Some(pa), Some(pb)) = (pos[*a], pos[*b]) {
            cons[pa.max(pb)].push((pa, pb, *p));
        }
    }
    fn rec(i: usize, n: usize, m: usize, cur: &mut [u8], cons: &[Vec<(usize, usize, Perm)>], found: &mut u32) {
        if i == n {
            *found |= 1 << cur[0];
            return;
        }
        for v in 0..m as u8 {
            cur[i] = v;
            if cons[i].iter().all(|(x, y, p)| p.at(cur[*x]) == cur[*y]) {
                rec(i + 1, n, m, cur, cons, found);
            }
        }
    }
    let mut found = 0u32;
    if n == 0 {
        return found;
    }
    let mut cur = vec![0u8; n];
    rec(0, n, m, &mut cur, &cons, &mut found);
    found
}

/// Per component, the set (bit set) of base points through which a section exists.
pub fn section_points_by_search(nobj: usize, arrows: &[Arrow], m: usize) -> Vec<u32> {
    components(nobj, arrows).iter().map(|c| search_base_points(c, arrows, m)).collect()
}

/// Plain enumeration of all m^nobj choices (small instances only).
pub fn product_exists(nobj: usize, arrows: &[Arrow], m: usize) -> bool {
    let mut sec = vec![0u8; nobj];
    loop {
        if verify_section(arrows, &sec) {
            return true;
        }
        let mut i = nobj;
        loop {
            if i == 0 {
                return false;
            }
            i -= 1;
            if (sec[i] as usize) + 1 < m {
                sec[i] += 1;
                break;
            }
            sec[i] = 0;
        }
    }
}

// ---------------------------------------------------------------- holonomy

pub struct Holonomy {
    /// Number of arrows whose generator at the base is not the identity.
    pub gens: usize,
    pub group: HashSet<Perm>,
    /// Points fixed by every element of the group, increasing.
    pub fixed: Vec<u8>,
}

/// For one component (base first): the generators at the base of the non-tree arrows, the
/// group they generate and its common fixed points. The base is the root of every object.
pub fn holonomy(comp: &[usize], arrows: &[Arrow], m: usize) -> Holonomy {
    let base = comp[0];
    let size = comp.iter().chain(arrows.iter().flat_map(|(a, b, _)| [a, b])).max().map_or(0, |x| x + 1);
    let mut in_comp = vec![false; size];
    for o in comp {
        in_comp[*o] = true;
    }
    let mut inc: Vec<Vec<(usize, Perm)>> = vec![Vec::new(); size];
    for (a, b, p) in arrows {
        if in_comp[*a] {
            inc[*a].push((*b, *p));
            inc[*b].push((*a, p.inv()));
        }
    }
    let mut pot: Vec<Option<Perm>> = vec![None; size];
    pot[base] = Some(Perm::id(m));
    let mut q = VecDeque::from([base]);
    while let Some(x) = q.pop_front() {
        let px = pot[x].expect("queued objects have a potential");
        for (y, p) in &inc[x] {
            if pot[*y].is_none() {
                pot[*y] = Some(p.after(&px));
                q.push_back(*y);
            }
        }
    }
    let ident = Perm::id(m);
    let mut gens = Vec::new();
    for (a, b, p) in arrows {
        if let (Some(pa), Some(pb)) = (pot[*a], pot[*b]) {
            let g = pb.inv().after(&p.after(&pa));
            if g != ident {
                gens.push(g);
            }
        }
    }
    let group = group_closure(&gens, m);
    let fixed = (0..m as u8).filter(|&p| group.iter().all(|g| g.at(p) == p)).collect();
    Holonomy { gens: gens.len(), group, fixed }
}

// ---------------------------------------------------------------- Part A

pub fn assignment_arrows(edges: &[(usize, usize)], perms: &[Perm]) -> Vec<Arrow> {
    edges.iter().zip(perms).map(|(&(a, b), &p)| (a, b, p)).collect()
}

/// Wrong criterion (negative case): every arrow transport fixes p.
pub fn arrowwise_wrong(arrows: &[Arrow], p: u8) -> bool {
    arrows.iter().all(|(_, _, perm)| perm.at(p) == p)
}

/// Calls `f` on every assignment of one of `perms` to each of `slots` arrows, in the order
/// of the last slot varying fastest.
fn for_each_assignment(perms: &[Perm], slots: usize, mut f: impl FnMut(&[Perm])) {
    let mut idx = vec![0usize; slots];
    let mut cur: Vec<Perm> = vec![perms[0]; slots];
    loop {
        f(&cur);
        let mut i = slots;
        loop {
            if i == 0 {
                return;
            }
            i -= 1;
            if idx[i] + 1 < perms.len() {
                idx[i] += 1;
                cur[i] = perms[idx[i]];
                break;
            }
            idx[i] = 0;
            cur[i] = perms[0];
        }
    }
}

/// The census of one (graph, k): counters keyed as in the stored table. A key is present
/// only when it was touched (`disagreements` only when the two paths disagree somewhere).
pub fn census_graph(name: &str, k: usize) -> BTreeMap<String, i64> {
    let (nobj, edges) = graph(name);
    let perms = all_perms(k);
    let mut c: BTreeMap<String, i64> = BTreeMap::new();
    for_each_assignment(&perms, edges.len(), |assign| {
        let arrows = assignment_arrows(&edges, assign);
        let comp = components(nobj, &arrows);
        assert_eq!(comp.len(), 1, "census graphs are connected");
        let s = search_base_points(&comp[0], &arrows, k);
        let h = holonomy(&comp[0], &arrows, k);
        *c.entry("assignments".into()).or_insert(0) += 1;
        *c.entry("with_section".into()).or_insert(0) += (s != 0) as i64;
        *c.entry("without_section".into()).or_insert(0) += (s == 0) as i64;
        *c.entry("start_points_through_section".into()).or_insert(0) += s.count_ones() as i64;
        *c.entry("start_point_pairs".into()).or_insert(0) += k as i64;
        let mut arrowwise_off = false;
        for p in 0..k as u8 {
            let in_s = s >> p & 1 == 1;
            if in_s != h.fixed.contains(&p) {
                *c.entry("disagreements".into()).or_insert(0) += 1;
            }
            if arrowwise_wrong(&arrows, p) != in_s {
                arrowwise_off = true;
            }
        }
        if h.gens == 0 {
            *c.entry("all_generators_identity".into()).or_insert(0) += 1;
        }
        *c.entry(format!("order_{}", h.group.len())).or_insert(0) += 1;
        if arrowwise_off {
            *c.entry("arrowwise_wrong_disagreements".into()).or_insert(0) += 1;
        }
    });
    c
}

pub fn part_a() -> Vec<(String, BTreeMap<String, i64>)> {
    let mut out = Vec::new();
    for (k, names) in assignment_bound() {
        for nm in names {
            out.push((format!("{nm}@k{k}"), census_graph(nm, k)));
        }
    }
    out
}

/// Plain m^n enumeration against the backtracking search on all assignments of four small
/// cases: (assignments, disagreements).
pub fn product_agreement() -> (i64, i64) {
    let (mut dis, mut total) = (0, 0);
    for (nm, k) in [("square", 2), ("triangle", 3), ("star", 3), ("P4", 3)] {
        let (nobj, edges) = graph(nm);
        let order: Vec<usize> = (0..nobj).collect();
        for_each_assignment(&all_perms(k), edges.len(), |assign| {
            let arrows = assignment_arrows(&edges, assign);
            let a = product_exists(nobj, &arrows, k);
            let b = search_base_points(&order, &arrows, k) != 0;
            total += 1;
            dis += (a != b) as i64;
        });
    }
    (total, dis)
}

// ---------------------------------------------------------------- Part B

pub fn site_fixtures() -> Vec<(&'static str, usize, Vec<(usize, usize)>)> {
    vec![
        ("chain_P2", 2, path_graph(2).1),
        ("chain_P3", 3, path_graph(3).1),
        ("chain_P4", 4, path_graph(4).1),
        ("chain_P5", 5, path_graph(5).1),
        ("chain_P6", 6, path_graph(6).1),
        ("square_2x2", 4, grid_graph(2, 2).1),
        ("ladder_2x3", 6, grid_graph(2, 3).1),
        ("star_K13", 4, vec![(0, 1), (0, 2), (0, 3)]),
        ("triangle_C3", 3, vec![(0, 1), (0, 2), (1, 2)]),
    ]
}

fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    fn rec(start: usize, n: usize, k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        for v in start..n {
            cur.push(v);
            rec(v + 1, n, k, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    rec(0, n, k, &mut Vec::new(), &mut out);
    out
}

/// Objects: sorted k-subsets of sites. Arrows: one particle hops along a site edge to an
/// empty site; the transport sends each sorted index to the index of the same particle after.
pub fn hop_graph(nsites: usize, sedges: &[(usize, usize)], k: usize) -> (Vec<Vec<usize>>, Vec<Arrow>) {
    let adjacent = |x: usize, y: usize| sedges.iter().any(|&(a, b)| (a, b) == (x, y) || (a, b) == (y, x));
    let objs = combinations(nsites, k);
    let idx: HashMap<&Vec<usize>, usize> = objs.iter().enumerate().map(|(i, o)| (o, i)).collect();
    let mut arrows = Vec::new();
    for a in &objs {
        for &mover in a {
            for t in 0..nsites {
                if a.contains(&t) || !adjacent(mover, t) {
                    continue;
                }
                let moved: Vec<usize> = a.iter().map(|&s| if s == mover { t } else { s }).collect();
                let mut b = moved.clone();
                b.sort();
                let perm: Vec<u8> = moved.iter().map(|s| b.iter().position(|x| x == s).unwrap() as u8).collect();
                arrows.push((idx[a], idx[&b], Perm::new(&perm)));
            }
        }
    }
    (objs, arrows)
}

/// The ordered pairs of distinct indices, and the action of an index permutation on them.
pub fn pair_lift(k: usize) -> (Vec<(u8, u8)>, impl Fn(&Perm) -> Perm) {
    let mut pairs = Vec::new();
    for i in 0..k as u8 {
        for j in 0..k as u8 {
            if i != j {
                pairs.push((i, j));
            }
        }
    }
    let table = pairs.clone();
    let lift = move |p: &Perm| {
        let img: Vec<u8> = table.iter().map(|&(i, j)| table.iter().position(|&q| q == (p.at(i), p.at(j))).unwrap() as u8).collect();
        Perm::new(&img)
    };
    (pairs, lift)
}

pub struct CompInfo {
    pub size: usize,
    pub order: usize,
    pub fixed: usize,
    /// The criterion: at least two common fixed indices.
    pub crit: bool,
    /// The search over the pair fibre found a section.
    pub search: bool,
    pub even: bool,
}

pub struct HopAnalysis {
    pub objects: usize,
    pub arrows: usize,
    pub comps: Vec<CompInfo>,
    pub section: bool,
    pub crit: bool,
    pub parity_clean: bool,
}

pub fn analyse_hop(nsites: usize, sedges: &[(usize, usize)], k: usize, uniform_flip: bool) -> HopAnalysis {
    let (objs, mut arrows) = hop_graph(nsites, sedges, k);
    if uniform_flip {
        let swap = Perm::new(&[1, 0]);
        arrows = arrows.into_iter().map(|(a, b, _)| (a, b, swap)).collect();
    }
    let comps = components(objs.len(), &arrows);
    let (pairs, lift) = pair_lift(k);
    let parrows: Vec<Arrow> = arrows.iter().map(|(a, b, p)| (*a, *b, lift(p))).collect();
    let info: Vec<CompInfo> = comps
        .iter()
        .map(|c| {
            let h = holonomy(c, &arrows, k);
            CompInfo {
                size: c.len(),
                order: h.group.len(),
                fixed: h.fixed.len(),
                crit: h.fixed.len() >= 2,
                search: search_base_points(c, &parrows, pairs.len()) != 0,
                even: h.group.iter().all(Perm::is_even),
            }
        })
        .collect();
    HopAnalysis {
        objects: objs.len(),
        arrows: arrows.len(),
        section: info.iter().all(|c| c.search),
        crit: info.iter().all(|c| c.crit),
        parity_clean: info.iter().all(|c| c.even),
        comps: info,
    }
}

/// Two-label flip bit: (objects, arrows, objects reached from object 0, arrows whose swap
/// parity disagrees with the breadth-first potential). The last count depends on the tree:
/// neighbours are visited in increasing object index, or decreasing when `reverse`.
pub fn odd_generators(nsites: usize, sedges: &[(usize, usize)], reverse: bool) -> (usize, usize, usize, usize) {
    let (objs, arrows) = hop_graph(nsites, sedges, 2);
    let ident = Perm::new(&[0, 1]);
    // one flip per ordered pair of objects, the last arrow winning, in first-seen order
    let mut flip: Vec<((usize, usize), u8)> = Vec::new();
    for (a, b, p) in &arrows {
        let f = (*p != ident) as u8;
        match flip.iter_mut().find(|(k, _)| *k == (*a, *b)) {
            Some(slot) => slot.1 = f,
            None => flip.push(((*a, *b), f)),
        }
    }
    let mut par: HashMap<usize, u8> = HashMap::new();
    let mut q = VecDeque::new();
    if !objs.is_empty() {
        par.insert(0, 0);
        q.push_back(0);
    }
    let mut nb: HashMap<usize, Vec<(usize, u8)>> = HashMap::new();
    for ((a, b), f) in &flip {
        nb.entry(*a).or_default().push((*b, *f));
    }
    while let Some(x) = q.pop_front() {
        let mut next = nb.get(&x).cloned().unwrap_or_default();
        next.sort();
        if reverse {
            next.reverse();
        }
        for (y, f) in next {
            if !par.contains_key(&y) {
                par.insert(y, par[&x] ^ f);
                q.push_back(y);
            }
        }
    }
    let odd = flip.iter().filter(|((a, b), f)| matches!((par.get(a), par.get(b)), (Some(pa), Some(pb)) if pa ^ f != *pb)).count();
    (objs.len(), arrows.len(), par.len(), odd)
}

fn hop_row(r: &HopAnalysis) -> J {
    obj(vec![
        ("objects", J::from(r.objects)),
        ("arrows", J::from(r.arrows)),
        ("orders", J::Arr(r.comps.iter().map(|c| J::from(c.order)).collect())),
        ("section", J::Bool(r.section)),
        ("criterion_agrees", J::Bool(r.comps.iter().all(|c| c.crit == c.search))),
        ("parity_clean", J::Bool(r.parity_clean)),
    ])
}

fn square_plus_edge() -> Vec<(usize, usize)> {
    let mut es = grid_graph(2, 2).1;
    es.push((4, 5));
    es
}

/// (rows, odd generators, odd generators under the reversed tree order, uniform-flip
/// section verdicts, number of configuration graphs analysed).
pub fn part_b() -> (J, J, J, J, i64) {
    let fx = site_fixtures();
    let mut rows = Vec::new();
    let mut graphs = 0;
    for k in [2, 3, 4] {
        for (nm, ns, es) in &fx {
            rows.push((format!("{nm}@k{k}"), hop_row(&analyse_hop(*ns, es, k, false))));
            graphs += 1;
        }
    }
    rows.push(("square_plus_edge@k4".to_string(), hop_row(&analyse_hop(6, &square_plus_edge(), 4, false))));
    graphs += 1;
    let odd = J::Obj(
        fx.iter()
            .map(|(nm, ns, es)| {
                let (a, b, c, d) = odd_generators(*ns, es, false);
                (nm.to_string(), J::Arr(vec![J::from(a), J::from(b), J::from(c), J::from(d)]))
            })
            .collect(),
    );
    let odd_alt = J::Obj(fx.iter().map(|(nm, ns, es)| (nm.to_string(), J::from(odd_generators(*ns, es, true).3))).collect());
    let mut uni = Vec::new();
    for (nm, ns, es) in &fx {
        uni.push((nm.to_string(), J::Bool(analyse_hop(*ns, es, 2, true).section)));
        graphs += 1;
    }
    (J::Obj(rows), odd, odd_alt, J::Obj(uni), graphs)
}

// ---------------------------------------------------------------- negative cases

pub fn negative_cases() -> J {
    let (swap, ident) = (Perm::new(&[1, 0]), Perm::new(&[0, 1]));
    // (1) a claimed section failing one arrow: square, k=2, the arrow (2,3) swapped
    let (nobj, edges) = graph("square");
    let arrows = assignment_arrows(&edges, &[ident, ident, ident, swap]);
    let claimed = [0u8; 4];
    // (2) the arrow-wise criterion on P2 with the swap, p = 0
    let (n2, e2) = graph("P2");
    let a2 = assignment_arrows(&e2, &[swap]);
    let s2 = section_points_by_search(n2, &a2, 2)[0];
    let through0 = s2 & 1 == 1;
    // (3) the parity criterion against the search on the k=3 square fixture
    let r = analyse_hop(4, &grid_graph(2, 2).1, 3, false);
    obj(vec![
        ("claimed_section_refused", J::Bool(!verify_section(&arrows, &claimed))),
        ("square_one_swap_has_no_section", J::Bool(section_points_by_search(nobj, &arrows, 2)[0] == 0)),
        ("control_unswapped_square_claim_accepted", J::Bool(verify_section(&assignment_arrows(&edges, &[ident; 4]), &claimed))),
        ("arrowwise_instance", J::from("P2, k=2, arrow swaps 0 and 1, p=0")),
        ("arrowwise_search_has_section_through_0", J::Bool(through0)),
        ("arrowwise_criterion_says", J::Bool(arrowwise_wrong(&a2, 0))),
        ("arrowwise_disagrees", J::Bool(through0 != arrowwise_wrong(&a2, 0))),
        ("parity_instance", J::from("square_2x2 at k=3 (hard-core fixture)")),
        ("parity_says_clean", J::Bool(r.parity_clean)),
        ("search_has_section", J::Bool(r.section)),
        ("parity_disagrees", J::Bool(r.parity_clean != r.section)),
    ])
}

// ---------------------------------------------------------------- expected and driver

/// The stored table: Part A counts (computed here first, no legacy receipt), Part B rows and
/// the odd-generator table (equal to the legacy receipts), and the totals.
pub fn expected() -> J {
    pyjson::parse(include_str!("../data/natural_section_holonomy_expected.json")).expect("expected table is JSON")
}

fn compute_uncached() -> J {
    let a = part_a();
    let (pa_total, pa_dis) = product_agreement();
    let (b, odd, odd_alt, uni, graphs) = part_b();
    let assignments: i64 = a.iter().map(|(_, v)| v.get("assignments").copied().unwrap_or(0)).sum();
    let part_a = J::Obj(a.into_iter().map(|(k, v)| (k, J::Obj(v.into_iter().map(|(f, n)| (f, J::Int(n))).collect()))).collect());
    obj(vec![
        ("part_a", part_a),
        ("product_agreement", obj(vec![("assignments", J::Int(pa_total)), ("disagreements", J::Int(pa_dis))])),
        ("part_b", b),
        ("odd_generators", odd),
        ("odd_generators_other_tree", odd_alt),
        ("uniform_flip_section", uni),
        ("negative", negative_cases()),
        ("assignments_total", J::Int(assignments)),
        ("graphs_analysed", J::Int(graphs)),
        ("cost", J::Int(assignments + graphs)),
    ])
}

/// Everything recomputed once per process; `run_checks` only compares.
pub fn compute() -> J {
    static CACHE: OnceLock<J> = OnceLock::new();
    CACHE.get_or_init(compute_uncached).clone()
}

/// Compare the computation with `expected` and with the requirements that do not depend on
/// it (no disagreement between the two paths, no chain without a section, the negative
/// cases refused). Returns the computation with `ok`, `mismatches` and the totals added.
pub fn run_checks(expected: &J) -> J {
    let mut res = compute();
    let mut mism: Vec<J> = Vec::new();
    let mut cmp = |name: String, got: J, want: J| {
        if got != want {
            mism.push(obj(vec![("name", J::Str(name)), ("got", got), ("expected", want)]));
        }
    };
    for (key, want) in expected.at("part_a").items() {
        let got = res.at("part_a").get(key);
        for (f, w) in want.items() {
            let g = match got {
                None => J::Null,
                Some(row) => row.get(f).cloned().unwrap_or(J::Int(0)),
            };
            cmp(format!("part_a.{key}.{f}"), g, w.clone());
        }
    }
    for key in ["product_agreement", "part_b", "odd_generators", "odd_generators_other_tree", "uniform_flip_section", "assignments_total", "graphs_analysed", "cost"] {
        cmp(key.to_string(), res.at(key).clone(), expected.at(key).clone());
    }
    let total_dis: i64 = res.at("part_a").items().iter().map(|(_, v)| v.at("disagreements").as_i64().unwrap_or(0)).sum();
    cmp("disagreements_total".into(), J::Int(total_dis), J::Int(0));
    let crit_dis = res.at("part_b").items().iter().filter(|(_, v)| v.at("criterion_agrees") != &J::Bool(true)).count();
    cmp("part_b_criterion_disagreements".into(), J::from(crit_dis), J::Int(0));
    let chain_fail: i64 = res.at("part_a").items().iter().filter(|(k, _)| k.starts_with('P')).map(|(_, v)| v.at("without_section").as_i64().unwrap_or(0)).sum();
    cmp("chain_failures".into(), J::Int(chain_fail), J::Int(0));
    for f in ["claimed_section_refused", "square_one_swap_has_no_section", "control_unswapped_square_claim_accepted", "arrowwise_disagrees", "parity_disagrees"] {
        cmp(format!("negative.{f}"), res.at("negative").at(f).clone(), J::Bool(true));
    }
    res.set("ok", J::Bool(mism.is_empty()));
    res.set("mismatches", J::Arr(mism));
    res.set("label", J::from(LABEL));
    res.set("bound", J::from(BOUND));
    res.set("disagreements_total", J::Int(total_dis));
    res.set("chain_failures", J::Int(chain_fail));
    res
}
