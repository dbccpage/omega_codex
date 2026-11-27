//! Finite computation: support, re-housing, the one-occurrence object, the bill, and steps.
//!
//! Independent of the Lean module WitnessedDifference.Beginning: places are integer ranges,
//! quivers are source and target lists indexed by occurrence, relations are sets of pairs.
//! Every quiver, map, pointed relation and count on the stated finite sets is enumerated;
//! nothing is read from Lean.
//!
//! What is computed (exhaustive over the stated finite sets).
//!  1. Support. For every quiver with 1 or 2 occurrences on 1, 2 or 3 places: every related
//!     pair consists of ends; a place that is no end is in no related pair; the ends are the
//!     image of the gluing; the classes of ends under "glued to the same place", built by
//!     merging ends pairwise, map to places one class to one place and different classes to
//!     different places; that map reaches every place exactly when every place is an end.
//!     Count: supported quivers, 54 of 112.
//!  2. Re-housing. For every quiver of item 1 and every map j of its places into 1, 2 or 3
//!     places. When j is injective: (j x, j y) is related after exactly when (x, y) was; the
//!     relation has a loop after exactly when it had one; no place outside the image of j is
//!     an end; every place is an end after exactly when every place was and j reaches every
//!     place. For every j: an occurrence whose two ends j sends to one place gives a loop
//!     there. Counts: 3532 pairs of a quiver and a map, 712 with an injective map; 816 pairs
//!     in which a relation without a loop gets one (all with a map that is not injective).
//!     The fixture: the two unglued ends of one occurrence sent to one place.
//!  3. The one-occurrence object. For every pointed relation on 1, 2 or 3 points (a relation
//!     and an ordered pair it contains; 2337 of them): the number of maps from the
//!     one-occurrence object that carry the pointing and preserve the relation is 1. For the
//!     object with two occurrences, pointed at the first: 2 such maps into the two-point
//!     relation with both edges, 1 into the two-point relation with one edge, and 2323 of the
//!     2337 targets have a count other than 1 (all but the 14 relations with one edge only).
//!     The maps between the one-occurrence object and the two-point relation with one edge
//!     compose to the identity both ways. With unglued ends and 1, 2 or 3 occurrences: the
//!     gluing is the identity, every end is an end of some occurrence, and the relation has
//!     no loop and no pair related both ways.
//!  4. The bill. Among the 2337 pointed relations, those without a loop (196): the two
//!     designated points differ in every one; 192 have a third place and 4 have none; 188
//!     have a second edge and 8 have none; the map from the one-occurrence object is
//!     injective into every one. Among those with a loop, the map is injective exactly when
//!     the designated points differ.
//!  5. Steps. For every non-empty relation on 1, 2 or 3 states and every count with values
//!     0, 1, 2 on them: when every related pair strictly raises the count, the relation has
//!     no loop and no pair related both ways, and for each of its edges there is exactly one
//!     map from the one-occurrence object onto the two states of the edge and it is
//!     injective. Counts: 102 such pairs of a relation and a count. With "does not lower"
//!     for "strictly raises": 4287 pairs, 3771 of them with a loop. "Add one" on 0..5
//!     strictly raises the identity count.
//!
//! Scope: finite enumeration on the stated sizes. It supports the Lean statements on these
//! instances and establishes nothing about other carriers. Label FINITE_COMPUTATION.
//!
//! The primitive predicates are methods of the trait [`Ops`] with default bodies, so a test
//! can replace one of them (as the Python tests patched module functions) and observe that
//! the run is refused.

use crate::jobj;
use crate::pyjson::J;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const COUNT_VALUES: [usize; 3] = [0, 1, 2];

/// An end of an occurrence: (occurrence, false) is its source end, (occurrence, true) its target end.
pub type End = (usize, bool);
pub type Rel<P> = BTreeSet<(P, P)>;
/// Points, relation and pointing (a, b).
pub type PointedObject = (Vec<End>, Rel<End>, End, End);

pub fn all_ends(count: usize) -> Vec<End> {
    (0..count).flat_map(|o| [(o, false), (o, true)]).collect()
}

/// All maps of `0..domain` into `0..codomain`, in lexicographic order.
pub fn all_maps(domain: usize, codomain: usize) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new()];
    for _ in 0..domain {
        let mut next = Vec::with_capacity(out.len() * codomain);
        for prefix in &out {
            for v in 0..codomain {
                let mut m = prefix.clone();
                m.push(v);
                next.push(m);
            }
        }
        out = next;
    }
    out
}

/// All 2^(n^2) relations on `0..n`.
pub fn all_relations(n: usize) -> Vec<Rel<usize>> {
    let pairs: Vec<(usize, usize)> = (0..n).flat_map(|x| (0..n).map(move |y| (x, y))).collect();
    (0u32..(1u32 << pairs.len()))
        .map(|bits| pairs.iter().enumerate().filter(|(i, _)| bits >> i & 1 == 1).map(|(_, p)| *p).collect())
        .collect()
}

/// Relation of a quiver given as source and target lists indexed by occurrence.
pub fn q_rel(s: &[usize], t: &[usize]) -> Rel<usize> {
    (0..s.len()).map(|o| (s[o], t[o])).collect()
}

/// The primitives of the check. Every default body is the definition used by the binary.
pub trait Ops {
    fn place_sizes(&self) -> Vec<usize> {
        vec![1, 2, 3]
    }
    fn occurrence_counts(&self) -> Vec<usize> {
        vec![1, 2]
    }
    fn has_loop<P: Ord + Copy>(&self, rel: &Rel<P>) -> bool {
        rel.iter().any(|(x, y)| x == y)
    }
    fn related_both_ways<P: Ord + Copy>(&self, rel: &Rel<P>) -> bool {
        rel.iter().any(|&(x, y)| rel.contains(&(y, x)))
    }
    fn end_s(&self, o: usize) -> End {
        (o, false)
    }
    fn end_t(&self, o: usize) -> End {
        (o, true)
    }
    fn glue<P: Copy>(&self, s: &[P], t: &[P], end: End) -> P {
        if end.1 {
            t[end.0]
        } else {
            s[end.0]
        }
    }
    fn is_end(&self, s: &[usize], t: &[usize], v: usize) -> bool {
        (0..s.len()).any(|o| s[o] == v || t[o] == v)
    }
    fn supported(&self, s: &[usize], t: &[usize], n: usize) -> bool {
        (0..n).all(|v| self.is_end(s, t, v))
    }
    fn is_injective(&self, j: &[usize]) -> bool {
        j.iter().collect::<BTreeSet<_>>().len() == j.len()
    }
    /// Classes of ends under "glued to the same place", built by merging ends pairwise.
    fn glue_classes(&self, s: &[usize], t: &[usize]) -> Vec<Vec<End>> {
        default_glue_classes(self, s, t)
    }
    fn preserves<P: Ord + Copy, Q: Ord + Copy>(&self, f: &BTreeMap<P, Q>, rel_from: &Rel<P>, rel_to: &Rel<Q>) -> bool {
        rel_from.iter().all(|(x, y)| rel_to.contains(&(f[x], f[y])))
    }
    /// Points, relation and pointing of the object with unglued ends, pointed at occurrence 0.
    fn own_ends_object(&self, count: usize) -> PointedObject {
        default_own_ends_object(self, count)
    }
    fn strictly_raises(&self, rel: &Rel<usize>, mu: &[usize]) -> bool {
        default_strictly_raises(rel, mu)
    }
    fn does_not_lower(&self, rel: &Rel<usize>, mu: &[usize]) -> bool {
        default_does_not_lower(rel, mu)
    }
}

/// The definitions as stated, nothing replaced.
pub struct Standard;
impl Ops for Standard {}

pub fn default_strictly_raises(rel: &Rel<usize>, mu: &[usize]) -> bool {
    rel.iter().all(|&(x, y)| mu[x] < mu[y])
}

pub fn default_does_not_lower(rel: &Rel<usize>, mu: &[usize]) -> bool {
    rel.iter().all(|&(x, y)| mu[x] <= mu[y])
}

pub fn default_glue_classes<O: Ops + ?Sized>(ops: &O, s: &[usize], t: &[usize]) -> Vec<Vec<End>> {
    let ends = all_ends(s.len());
    let mut parent: Vec<usize> = (0..ends.len()).collect();
    fn find(parent: &[usize], mut e: usize) -> usize {
        while parent[e] != e {
            e = parent[e];
        }
        e
    }
    for p in 0..ends.len() {
        for q in 0..ends.len() {
            if ops.glue(s, t, ends[p]) == ops.glue(s, t, ends[q]) {
                let (rp, rq) = (find(&parent, p), find(&parent, q));
                parent[rp] = rq;
            }
        }
    }
    let mut classes: Vec<(usize, Vec<End>)> = Vec::new();
    for (i, e) in ends.iter().enumerate() {
        let r = find(&parent, i);
        match classes.iter_mut().find(|(root, _)| *root == r) {
            Some(slot) => slot.1.push(*e),
            None => classes.push((r, vec![*e])),
        }
    }
    classes.into_iter().map(|(_, c)| c).collect()
}

pub fn default_own_ends_object<O: Ops + ?Sized>(ops: &O, count: usize) -> PointedObject {
    (all_ends(count), (0..count).map(|o| (ops.end_s(o), ops.end_t(o))).collect(), ops.end_s(0), ops.end_t(0))
}

/// Maps of the source points into `0..dst_n` that carry the pointing and the relation.
#[allow(clippy::too_many_arguments)]
pub fn homs<O: Ops + ?Sized, P: Ord + Copy>(
    ops: &O,
    src_points: &[P],
    src_rel: &Rel<P>,
    src_a: P,
    src_b: P,
    dst_n: usize,
    dst_rel: &Rel<usize>,
    dst_a: usize,
    dst_b: usize,
) -> Vec<BTreeMap<P, usize>> {
    let mut found = Vec::new();
    for values in all_maps(src_points.len(), dst_n) {
        let f: BTreeMap<P, usize> = src_points.iter().copied().zip(values).collect();
        if f[&src_a] == dst_a && f[&src_b] == dst_b && ops.preserves(&f, src_rel, dst_rel) {
            found.push(f);
        }
    }
    found
}

fn homs_from<O: Ops + ?Sized>(ops: &O, obj: &PointedObject, n: usize, rel: &Rel<usize>, a: usize, b: usize) -> Vec<BTreeMap<End, usize>> {
    homs(ops, &obj.0, &obj.1, obj.2, obj.3, n, rel, a, b)
}

fn values_distinct<P: Ord>(f: &BTreeMap<P, usize>) -> bool {
    f.values().collect::<BTreeSet<_>>().len() == f.len()
}

/// (n, relation, a, b) for every relation on the place sizes and every pair (a, b) in it.
pub fn pointed_relations<O: Ops + ?Sized>(ops: &O) -> Vec<(usize, Rel<usize>, usize, usize)> {
    let mut out = Vec::new();
    for n in ops.place_sizes() {
        for rel in all_relations(n) {
            for &(a, b) in &rel {
                out.push((n, rel.clone(), a, b));
            }
        }
    }
    out
}

fn all_quivers<O: Ops + ?Sized>(ops: &O) -> Vec<(usize, usize, Vec<usize>, Vec<usize>)> {
    let mut out = Vec::new();
    for count in ops.occurrence_counts() {
        for n in ops.place_sizes() {
            for s in all_maps(count, n) {
                for t in all_maps(count, n) {
                    out.push((count, n, s.clone(), t));
                }
            }
        }
    }
    out
}

pub struct Support {
    pub quivers: u64,
    pub supported: u64,
    pub ok_related: bool,
    pub ok_unoccupied: bool,
    pub ok_image: bool,
    pub ok_classes: bool,
    pub ok_onto: bool,
}

pub fn check_support<O: Ops + ?Sized>(ops: &O) -> Support {
    let mut r = Support { quivers: 0, supported: 0, ok_related: true, ok_unoccupied: true, ok_image: true, ok_classes: true, ok_onto: true };
    for (count, n, s, t) in all_quivers(ops) {
        r.quivers += 1;
        let rel = q_rel(&s, &t);
        if !rel.iter().all(|&(x, y)| ops.is_end(&s, &t, x) && ops.is_end(&s, &t, y)) {
            r.ok_related = false;
        }
        for v in 0..n {
            if !ops.is_end(&s, &t, v) && rel.iter().any(|&(x, y)| x == v || y == v) {
                r.ok_unoccupied = false;
            }
        }
        let image: BTreeSet<usize> = all_ends(count).into_iter().map(|e| ops.glue(&s, &t, e)).collect();
        let ends: BTreeSet<usize> = (0..n).filter(|&v| ops.is_end(&s, &t, v)).collect();
        if image != ends {
            r.ok_image = false;
        }
        let classes = ops.glue_classes(&s, &t);
        let landing: Vec<BTreeSet<usize>> = classes.iter().map(|cls| cls.iter().map(|&e| ops.glue(&s, &t, e)).collect()).collect();
        if !landing.iter().all(|places| places.len() == 1) {
            r.ok_classes = false;
        }
        // one place per class (the least, when a faulty class lands on several)
        let reached: Vec<usize> = landing.iter().map(|places| *places.iter().next().expect("a class is not empty")).collect();
        let reached_set: BTreeSet<usize> = reached.iter().copied().collect();
        if reached_set.len() != reached.len() {
            r.ok_classes = false;
        }
        let every_place: BTreeSet<usize> = (0..n).collect();
        if (reached_set == every_place) != ops.supported(&s, &t, n) {
            r.ok_onto = false;
        }
        if ops.supported(&s, &t, n) {
            r.supported += 1;
        }
    }
    r
}

pub struct Rehousing {
    pub pairs: u64,
    pub injective_pairs: u64,
    pub loops_made: u64,
    pub loops_made_by_injective: u64,
    pub ok_rel: bool,
    pub ok_irrefl: bool,
    pub ok_outside: bool,
    pub ok_support: bool,
    pub ok_merge: bool,
    pub fixture: bool,
}

pub fn check_rehousing<O: Ops + ?Sized>(ops: &O) -> Rehousing {
    let mut r = Rehousing {
        pairs: 0,
        injective_pairs: 0,
        loops_made: 0,
        loops_made_by_injective: 0,
        ok_rel: true,
        ok_irrefl: true,
        ok_outside: true,
        ok_support: true,
        ok_merge: true,
        fixture: false,
    };
    for (count, n, s, t) in all_quivers(ops) {
        let rel = q_rel(&s, &t);
        for m in ops.place_sizes() {
            for j in all_maps(n, m) {
                r.pairs += 1;
                let js: Vec<usize> = s.iter().map(|&v| j[v]).collect();
                let jt: Vec<usize> = t.iter().map(|&v| j[v]).collect();
                let after = q_rel(&js, &jt);
                for o in 0..count {
                    if j[s[o]] == j[t[o]] && !after.contains(&(j[s[o]], j[s[o]])) {
                        r.ok_merge = false;
                    }
                }
                if !ops.has_loop(&rel) && ops.has_loop(&after) {
                    r.loops_made += 1;
                    if ops.is_injective(&j) {
                        r.loops_made_by_injective += 1;
                    }
                }
                if !ops.is_injective(&j) {
                    continue;
                }
                r.injective_pairs += 1;
                if (0..n).any(|x| (0..n).any(|y| after.contains(&(j[x], j[y])) != rel.contains(&(x, y)))) {
                    r.ok_rel = false;
                }
                if ops.has_loop(&after) != ops.has_loop(&rel) {
                    r.ok_irrefl = false;
                }
                if (0..m).filter(|v| !j.contains(v)).any(|v| ops.is_end(&js, &jt, v)) {
                    r.ok_outside = false;
                }
                let onto = j.iter().copied().collect::<BTreeSet<usize>>() == (0..m).collect::<BTreeSet<usize>>();
                if ops.supported(&js, &jt, m) != (ops.supported(&s, &t, n) && onto) {
                    r.ok_support = false;
                }
            }
        }
    }
    let (points, rel, _, _) = ops.own_ends_object(1);
    let collapsed: Rel<usize> = rel.iter().map(|_| (0, 0)).collect();
    r.fixture = !ops.has_loop(&rel) && ops.has_loop(&collapsed) && points.len() == 2;
    r
}

pub struct Object {
    pub targets: u64,
    pub one_other: u64,
    pub two_other: u64,
    pub two_into_both: u64,
    pub two_into_one_edge: u64,
    pub iso: bool,
    pub ok_own: bool,
}

pub fn check_object<O: Ops + ?Sized>(ops: &O) -> Object {
    let one = ops.own_ends_object(1);
    let two = ops.own_ends_object(2);
    let (mut targets, mut one_other, mut two_other) = (0, 0, 0);
    for (n, rel, a, b) in pointed_relations(ops) {
        targets += 1;
        if homs_from(ops, &one, n, &rel, a, b).len() != 1 {
            one_other += 1;
        }
        if homs_from(ops, &two, n, &rel, a, b).len() != 1 {
            two_other += 1;
        }
    }
    let both_edges: Rel<usize> = [(0, 1), (1, 0)].into_iter().collect();
    let one_edge: Rel<usize> = [(0, 1)].into_iter().collect();
    let two_into_both = homs_from(ops, &two, 2, &both_edges, 0, 1).len() as u64;
    let two_into_one_edge = homs_from(ops, &two, 2, &one_edge, 0, 1).len() as u64;
    let out = homs_from(ops, &one, 2, &one_edge, 0, 1);
    let (points, rel, a, b) = &one;
    // maps of the two points 0, 1 into the points of the object, carrying the pointing and the one edge
    let mut back: Vec<[End; 2]> = Vec::new();
    for &f0 in points {
        for &f1 in points {
            if f0 == *a && f1 == *b && rel.contains(&(f0, f1)) {
                back.push([f0, f1]);
            }
        }
    }
    let iso = out.len() == 1 && back.len() == 1 && points.iter().all(|p| back[0][out[0][p]] == *p) && (0..2).all(|v| out[0][&back[0][v]] == v);
    // the test for "related both ways" sees the reverse edge and nothing else
    let mut ok_own = ops.related_both_ways(&both_edges) && !ops.related_both_ways(&one_edge);
    for count in [1usize, 2, 3] {
        let s: Vec<End> = (0..count).map(|o| ops.end_s(o)).collect();
        let t: Vec<End> = (0..count).map(|o| ops.end_t(o)).collect();
        let ends = all_ends(count);
        let rel_own: Rel<End> = (0..count).map(|o| (s[o], t[o])).collect();
        if !ends.iter().all(|&e| ops.glue(&s, &t, e) == e) {
            ok_own = false;
        }
        if !ends.iter().all(|&e| (0..count).any(|o| s[o] == e || t[o] == e)) {
            ok_own = false;
        }
        if ops.related_both_ways(&rel_own) || ops.has_loop(&rel_own) {
            ok_own = false;
        }
    }
    Object { targets, one_other, two_other, two_into_both, two_into_one_edge, iso, ok_own }
}

pub struct Bill {
    pub models: u64,
    pub with_third: u64,
    pub with_second_edge: u64,
    pub ok_ne: bool,
    pub ok_embeds: bool,
    pub ok_loop_case: bool,
}

pub fn check_bill<O: Ops + ?Sized>(ops: &O) -> Bill {
    let one = ops.own_ends_object(1);
    let mut r = Bill { models: 0, with_third: 0, with_second_edge: 0, ok_ne: true, ok_embeds: true, ok_loop_case: true };
    for (n, rel, a, b) in pointed_relations(ops) {
        let maps = homs_from(ops, &one, n, &rel, a, b);
        let injective = maps.iter().all(values_distinct);
        if ops.has_loop(&rel) {
            if injective != (a != b) {
                r.ok_loop_case = false;
            }
            continue;
        }
        r.models += 1;
        if a == b {
            r.ok_ne = false;
        }
        if !injective {
            r.ok_embeds = false;
        }
        if (0..n).any(|x| x != a && x != b) {
            r.with_third += 1;
        }
        if rel.iter().any(|&pair| pair != (a, b)) {
            r.with_second_edge += 1;
        }
    }
    r
}

pub struct Steps {
    pub strict: u64,
    pub weak: u64,
    pub weak_with_loop: u64,
    pub ok_oneway: bool,
    pub ok_carries: bool,
    pub ok_succ: bool,
}

pub fn check_steps<O: Ops + ?Sized>(ops: &O) -> Steps {
    let one = ops.own_ends_object(1);
    let mut r = Steps { strict: 0, weak: 0, weak_with_loop: 0, ok_oneway: true, ok_carries: true, ok_succ: false };
    for n in ops.place_sizes() {
        for rel in all_relations(n) {
            if rel.is_empty() {
                continue;
            }
            for mu in all_maps(n, COUNT_VALUES.len()) {
                if ops.does_not_lower(&rel, &mu) {
                    r.weak += 1;
                    if ops.has_loop(&rel) {
                        r.weak_with_loop += 1;
                    }
                }
                if !ops.strictly_raises(&rel, &mu) {
                    continue;
                }
                r.strict += 1;
                if ops.has_loop(&rel) || ops.related_both_ways(&rel) {
                    r.ok_oneway = false;
                }
                for &(a, b) in &rel {
                    let maps = homs_from(ops, &one, n, &rel, a, b);
                    if maps.len() != 1 || maps[0].values().collect::<BTreeSet<_>>().len() != 2 {
                        r.ok_carries = false;
                    }
                }
            }
        }
    }
    let succ: Rel<usize> = (0..5).map(|x| (x, x + 1)).collect();
    r.ok_succ = ops.strictly_raises(&succ, &[0, 1, 2, 3, 4, 5]);
    r
}

/// The expected counts, each counted by hand.
pub fn expected() -> Vec<(&'static str, u64)> {
    vec![
        // n^2 quivers with one occurrence and n^4 with two: (1 + 4 + 9) + (1 + 16 + 81).
        ("quivers", 112),
        // one occurrence: 1 on one place, 2 on two, 0 on three. Two occurrences: 1 on one
        // place, 16 - 2 on two, and the 36 maps of four ends onto three places.
        ("supported_quivers", 3 + 1 + 14 + 36),
        // a quiver on n places times the maps into 1, 2, 3 places: 2 * (1 + 2 + 3) for n = 1,
        // 20 * (1 + 4 + 9) for n = 2, 90 * (1 + 8 + 27) for n = 3.
        ("quiver_map_pairs", 3532),
        // injective maps: n = 1 into 1, 2, 3 places: 6; n = 2: 0 + 2 + 6; n = 3: 6.
        ("quiver_map_pairs_with_injective_map", 2 * 6 + 20 * 8 + 90 * 6),
        // one occurrence without a loop: 2 quivers on two places with 1 + 2 + 3 merging maps,
        // 6 on three places with 1 + 4 + 9. Two occurrences: 4 quivers on two places with 6
        // merging maps; on three places 12 quivers on one pair of places with 14 maps and 24
        // on two pairs with 14 + 14 - 6.
        ("pairs_where_a_loop_is_made", 2 * 6 + 6 * 14 + 4 * 6 + 12 * 14 + 24 * 22),
        ("pairs_where_an_injective_map_makes_a_loop", 0),
        // relations containing the pointed pair: 1 on one point, 4 * 2^3 on two, 9 * 2^8 on three.
        ("pointed_relations", 1 + 32 + 2304),
        ("targets_where_one_occurrence_has_not_exactly_one_map", 0),
        // the second occurrence may go along any edge of the target, so the count is the
        // number of edges; it is 1 for the n^2 one-edge relations on n points only.
        ("targets_where_two_occurrences_have_not_exactly_one_map", 2337 - (1 + 4 + 9)),
        ("maps_from_two_occurrences_into_both_edges", 2),
        ("maps_from_two_occurrences_into_one_edge", 1),
        // no loop: 2 * 2 on two points, 6 * 2^5 on three.
        ("models_of_the_bill", 4 + 192),
        ("models_with_a_third_place", 192),
        // a second edge: 2 on two points, 6 * (2^5 - 1) on three.
        ("models_with_a_second_edge", 2 + 186),
        // two states: 6 counts with distinct values, one relation each. Three states: 6
        // counts with three values (7 relations each), 18 with two values (3 each).
        ("strictly_raising_pairs", 6 + 6 * 7 + 18 * 3),
        // one state: 3. Two states: 3 * 15 + 6 * 7. Three states: 3 * 511 + 6 * 63 + 18 * 127.
        ("not_lowering_pairs", 3 + 87 + 4197),
        // the same, less the relations without a loop: 3; 3 * 12 + 6 * 6;
        // 3 * 448 + 6 * 56 + 18 * 112.
        ("not_lowering_pairs_with_a_loop", 3 + 72 + 3696),
    ]
}

/// Runs the five enumerations and compares every count with [`expected`]. The report holds
/// `ok`, `label`, `mismatches`, every count and every boolean check.
pub fn run_checks<O: Ops + ?Sized>(ops: &O) -> J {
    let s = check_support(ops);
    let r = check_rehousing(ops);
    let o = check_object(ops);
    let b = check_bill(ops);
    let e = check_steps(ops);
    let counts: Vec<(&str, u64)> = vec![
        ("quivers", s.quivers),
        ("supported_quivers", s.supported),
        ("quiver_map_pairs", r.pairs),
        ("quiver_map_pairs_with_injective_map", r.injective_pairs),
        ("pairs_where_a_loop_is_made", r.loops_made),
        ("pairs_where_an_injective_map_makes_a_loop", r.loops_made_by_injective),
        ("pointed_relations", o.targets),
        ("targets_where_one_occurrence_has_not_exactly_one_map", o.one_other),
        ("targets_where_two_occurrences_have_not_exactly_one_map", o.two_other),
        ("maps_from_two_occurrences_into_both_edges", o.two_into_both),
        ("maps_from_two_occurrences_into_one_edge", o.two_into_one_edge),
        ("models_of_the_bill", b.models),
        ("models_with_a_third_place", b.with_third),
        ("models_with_a_second_edge", b.with_second_edge),
        ("strictly_raising_pairs", e.strict),
        ("not_lowering_pairs", e.weak),
        ("not_lowering_pairs_with_a_loop", e.weak_with_loop),
    ];
    let checks: Vec<(&str, bool)> = vec![
        ("related_places_are_ends", s.ok_related),
        ("unoccupied_place_is_unrelated", s.ok_unoccupied),
        ("ends_are_the_image_of_the_gluing", s.ok_image),
        ("glue_classes_map_injectively_to_places", s.ok_classes),
        ("classes_reach_every_place_iff_supported", s.ok_onto),
        ("injective_map_keeps_the_relation", r.ok_rel),
        ("injective_map_keeps_loops_and_their_absence", r.ok_irrefl),
        ("places_outside_the_image_are_no_ends", r.ok_outside),
        ("support_after_iff_support_and_onto", r.ok_support),
        ("merged_ends_make_a_loop", r.ok_merge),
        ("collapse_of_one_occurrence_makes_a_loop", r.fixture),
        ("one_occurrence_and_one_edge_are_isomorphic", o.iso),
        ("unglued_ends_supported_and_one_way", o.ok_own),
        ("models_have_distinct_designated_points", b.ok_ne),
        ("one_occurrence_embeds_in_every_model", b.ok_embeds),
        ("with_a_loop_injective_iff_points_differ", b.ok_loop_case),
        ("strict_rise_gives_no_loop_and_one_way", e.ok_oneway),
        ("every_strict_step_carries_the_one_occurrence_object", e.ok_carries),
        ("add_one_strictly_raises_the_identity_count", e.ok_succ),
    ];
    let expected: BTreeMap<&str, u64> = expected().into_iter().collect();
    let mut mismatches: Vec<J> = Vec::new();
    let mut sorted_counts = counts.clone();
    sorted_counts.sort();
    for (k, v) in sorted_counts {
        if expected[k] != v {
            mismatches.push(jobj! {"count" => k, "expected" => expected[k], "got" => v});
        }
    }
    let mut sorted_checks = checks.clone();
    sorted_checks.sort();
    for (k, v) in sorted_checks {
        if !v {
            mismatches.push(jobj! {"check" => k, "got" => v});
        }
    }
    let mut res = jobj! {"ok" => mismatches.is_empty(), "label" => LABEL, "mismatches" => J::Arr(mismatches)};
    for (k, v) in counts {
        res.set(k, J::from(v));
    }
    for (k, v) in checks {
        res.set(k, J::from(v));
    }
    res
}

/// Prints the report (one line, keys sorted) and PASS or FAIL; returns the exit code.
pub fn main_with<O: Ops + ?Sized>(ops: &O, out: &mut dyn Write) -> i32 {
    let res = run_checks(ops);
    let ok = res["ok"] == J::Bool(true);
    let _ = writeln!(out, "{}", res.dumps(None, true));
    let _ = writeln!(out, "{}", if ok { "PASS" } else { "FAIL" });
    if ok {
        0
    } else {
        1
    }
}
