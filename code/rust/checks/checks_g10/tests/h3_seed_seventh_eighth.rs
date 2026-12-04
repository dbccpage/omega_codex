//! Finite witness for the seventh and eighth seeds.
//!
//! Pin `dbccpage/H3V7N5QF` `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources named by `fm/lean/WitnessedDifference/H3SeedSeventhEighth.lean`:
//! `lean4/Seventh/{State,Step,Cost,Reach,Compare,Rename}.lean` and
//! `lean4/Eighth/{State,Step,Cost,Reach,Compare,Rename}.lean`.
//!
//! Cap: at most 2 terms, atom lists of length at most 2. This performed witnessing
//! checks that cap. It does not prove the universal Lean statements.

use std::collections::{BTreeSet, VecDeque};
use std::path::PathBuf;

const CAP_N: u32 = 2;
const CAP_LEN: usize = 2;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Atom1 {
    x: u32,
    y: u32,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct N7 {
    n: u32,
    a: Vec<Atom1>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Rel2 {
    R,
    S,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Atom2 {
    q: Rel2,
    x: u32,
    y: u32,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct D8 {
    n: u32,
    a: Vec<Atom2>,
    b: u32,
}

fn glue(n: u32, u: u32, v: u32, w: u32) -> u32 {
    let mid = if w == v { u } else { w };
    if mid == n - 1 { v } else { mid }
}

fn del<T: PartialEq + Copy>(a: T, xs: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(xs.len());
    let mut dropped = false;
    for b in xs {
        if !dropped && *b == a {
            dropped = true;
        } else {
            out.push(*b);
        }
    }
    out
}

fn count<T: PartialEq>(a: T, xs: &[T]) -> u32 {
    xs.iter().filter(|b| **b == a).count() as u32
}

fn lists<T: Copy>(atoms: &[T], cap: usize) -> Vec<Vec<T>> {
    let mut out = Vec::new();
    let mut cur = Vec::new();
    fn rec<T: Copy>(atoms: &[T], cap: usize, cur: &mut Vec<T>, out: &mut Vec<Vec<T>>) {
        out.push(cur.clone());
        if cur.len() == cap {
            return;
        }
        for a in atoms {
            cur.push(*a);
            rec(atoms, cap, cur, out);
            cur.pop();
        }
    }
    rec(atoms, cap, &mut cur, &mut out);
    out
}

impl N7 {
    fn size(&self) -> u32 {
        self.n + self.a.len() as u32
    }

    fn add_term(&self) -> Self {
        Self {
            n: self.n + 1,
            a: self.a.clone(),
        }
    }

    fn add(&self, atom: Atom1) -> Self {
        let mut a = vec![atom];
        a.extend(self.a.iter().copied());
        Self { n: self.n, a }
    }

    fn remove(&self, atom: Atom1) -> Self {
        Self {
            n: self.n,
            a: del(atom, &self.a),
        }
    }

    fn identify(&self, u: u32, v: u32) -> Self {
        let a = self
            .a
            .iter()
            .map(|t| Atom1 {
                x: glue(self.n, u, v, t.x),
                y: glue(self.n, u, v, t.y),
            })
            .collect();
        Self { n: self.n - 1, a }
    }
}

fn atoms1(n: u32) -> Vec<Atom1> {
    let mut v = Vec::new();
    for x in 0..n {
        for y in 0..n {
            v.push(Atom1 { x, y });
        }
    }
    v
}

fn states7() -> Vec<N7> {
    let mut out = Vec::new();
    for n in 0..=CAP_N {
        for a in lists(&atoms1(n), CAP_LEN) {
            out.push(N7 { n, a });
        }
    }
    out
}

fn in7(g: &N7) -> bool {
    g.n <= CAP_N && g.a.len() <= CAP_LEN && g.a.iter().all(|t| t.x < g.n && t.y < g.n)
}

fn steps7(g: &N7) -> Vec<N7> {
    let mut out = vec![g.add_term()];
    for atom in atoms1(g.n) {
        out.push(g.add(atom));
    }
    let mut seen = BTreeSet::new();
    for atom in &g.a {
        if seen.insert(*atom) {
            out.push(g.remove(*atom));
        }
    }
    for u in 0..g.n {
        for v in 0..g.n {
            if u != v {
                out.push(g.identify(u, v));
            }
        }
    }
    out
}

fn reach7(start: &N7) -> BTreeSet<N7> {
    let mut seen = BTreeSet::new();
    let mut q = VecDeque::new();
    seen.insert(start.clone());
    q.push_back(start.clone());
    while let Some(g) = q.pop_front() {
        for h in steps7(&g) {
            if in7(&h) && seen.insert(h.clone()) {
                q.push_back(h);
            }
        }
    }
    seen
}

fn dist7(start: &N7) -> std::collections::BTreeMap<N7, u32> {
    let mut dist = std::collections::BTreeMap::new();
    let mut q = VecDeque::new();
    dist.insert(start.clone(), 0);
    q.push_back(start.clone());
    while let Some(g) = q.pop_front() {
        let d = dist[&g];
        for h in steps7(&g) {
            if in7(&h) && !dist.contains_key(&h) {
                dist.insert(h.clone(), d + 1);
                q.push_back(h);
            }
        }
    }
    dist
}

const LOOP: Atom2 = Atom2 {
    q: Rel2::R,
    x: 0,
    y: 0,
};
const ARB: Atom2 = Atom2 {
    q: Rel2::R,
    x: 0,
    y: 1,
};

impl D8 {
    fn size(&self) -> u32 {
        self.n + self.a.len() as u32
    }

    fn add_term(&self) -> Self {
        Self {
            n: self.n + 1,
            a: self.a.clone(),
            b: self.b,
        }
    }

    fn add(&self, atom: Atom2) -> Self {
        let mut a = vec![atom];
        a.extend(self.a.iter().copied());
        Self { n: self.n, a, b: self.b }
    }

    fn remove(&self, atom: Atom2) -> Self {
        Self {
            n: self.n,
            a: del(atom, &self.a),
            b: self.b,
        }
    }

    fn identify(&self, v: u32) -> Self {
        let a = self
            .a
            .iter()
            .map(|t| Atom2 {
                q: t.q,
                x: glue(self.n, 0, v, t.x),
                y: glue(self.n, 0, v, t.y),
            })
            .collect();
        Self {
            n: self.n - 1,
            a,
            b: glue(self.n, 0, v, self.b),
        }
    }

    fn r_part(&self) -> Self {
        Self {
            n: self.n,
            a: self.a.iter().copied().filter(|t| t.q == Rel2::R).collect(),
            b: self.b,
        }
    }
}

fn cap1(c: u32) -> u32 {
    if c == 0 { 0 } else { 1 }
}

fn lost_a(g: &D8) -> u32 {
    if g.b == 0 {
        2 - cap1(count(LOOP, &g.a))
    } else if count(ARB, &g.a) == 0 {
        1
    } else {
        0
    }
}

fn cost_a(g: &D8) -> u32 {
    g.size() + 2 * lost_a(g)
}

fn s_total(g: &D8) -> u32 {
    g.a.iter().filter(|t| t.q == Rel2::S).count() as u32
}

fn atoms2(n: u32) -> Vec<Atom2> {
    let mut v = Vec::new();
    for q in [Rel2::R, Rel2::S] {
        for x in 0..n {
            for y in 0..n {
                v.push(Atom2 { q, x, y });
            }
        }
    }
    v
}

fn states8() -> Vec<D8> {
    let mut out = Vec::new();
    for n in 1..=CAP_N {
        for b in [0, 1] {
            if b < n {
                for a in lists(&atoms2(n), CAP_LEN) {
                    out.push(D8 { n, a, b });
                }
            }
        }
    }
    out
}

fn given_a() -> D8 {
    D8 {
        n: 2,
        a: vec![ARB],
        b: 1,
    }
}

fn in8(g: &D8) -> bool {
    g.n >= 1
        && g.n <= CAP_N
        && g.a.len() <= CAP_LEN
        && (g.b == 0 || g.b == 1)
        && g.b < g.n
        && g.a.iter().all(|t| t.x < g.n && t.y < g.n)
}

#[derive(Clone, Copy)]
enum Mode {
    Full,
    ROnly,
}

fn steps8(g: &D8, mode: Mode) -> Vec<D8> {
    let mut out = vec![g.add_term()];
    for atom in atoms2(g.n) {
        let allow = match mode {
            Mode::Full => true,
            Mode::ROnly => atom.q == Rel2::R,
        };
        if allow {
            out.push(g.add(atom));
        }
    }
    let mut seen = BTreeSet::new();
    for atom in &g.a {
        if seen.insert(*atom) {
            out.push(g.remove(*atom));
        }
    }
    for v in 1..g.n {
        out.push(g.identify(v));
    }
    out
}

fn reach8(start: &D8, mode: Mode) -> BTreeSet<D8> {
    let mut seen = BTreeSet::new();
    let mut q = VecDeque::new();
    seen.insert(start.clone());
    q.push_back(start.clone());
    while let Some(g) = q.pop_front() {
        for h in steps8(&g, mode) {
            if in8(&h) && seen.insert(h.clone()) {
                q.push_back(h);
            }
        }
    }
    seen
}

fn dist8(start: &D8) -> std::collections::BTreeMap<D8, u32> {
    let mut dist = std::collections::BTreeMap::new();
    let mut q = VecDeque::new();
    dist.insert(start.clone(), 0);
    q.push_back(start.clone());
    while let Some(g) = q.pop_front() {
        let d = dist[&g];
        for h in steps8(&g, Mode::Full) {
            if in8(&h) && !dist.contains_key(&h) {
                dist.insert(h.clone(), d + 1);
                q.push_back(h);
            }
        }
    }
    dist
}

fn names_allow(g: &D8, h: &D8) -> bool {
    g.b != 0 || h.b == 0
}

fn repo_root() -> PathBuf {
    if let Ok(p) = std::env::var("OMEGA_CODEX_ROOT") {
        return PathBuf::from(p);
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(5)
        .expect("repo root above code/rust/src/checks/checks_g10")
        .to_path_buf()
}

#[test]
fn module_names_the_seventh_and_eighth_sources() {
    let path = repo_root().join("fm/lean/WitnessedDifference/H3SeedSeventhEighth.lean");
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let text = text.replace("\r\n", "\n");
    for needle in [
        "e38945d146faaa2c60dcae96cb6b6c6c5123bf38",
        "lean4/Seventh/State.lean",
        "lean4/Seventh/Step.lean",
        "lean4/Seventh/Cost.lean",
        "lean4/Seventh/Reach.lean",
        "lean4/Seventh/Compare.lean",
        "lean4/Seventh/Rename.lean",
        "lean4/Eighth/State.lean",
        "lean4/Eighth/Step.lean",
        "lean4/Eighth/Cost.lean",
        "lean4/Eighth/Reach.lean",
        "lean4/Eighth/Compare.lean",
        "lean4/Eighth/Rename.lean",
        "theorem fewest_changes7",
        "theorem reach7_iff",
        "theorem sixth_cost_fails7",
        "theorem costA_eq_r_part",
        "theorem reach8_iff_r",
        "theorem reach8_iff_names",
        "theorem fewest_changes8_lower",
        "theorem criterion_survives",
        "theorem StepOn.r_or_stutter",
        "theorem costA_rename8",
        "theorem merged_never_apart",
        "theorem state_home",
        "is not this seventh",
    ] {
        assert!(text.contains(needle), "missing {needle}");
    }
    assert!(!text.contains("sorry"), "sorry is not a proof");
    assert!(!text.contains("admit"), "admit is not a proof");
    assert!(!text.contains("import "), "the module is self-contained");
}

#[test]
fn seventh_fewest_changes_equals_size_inside_the_cap() {
    let empty = N7 { n: 0, a: vec![] };
    let steps = steps7(&empty);
    assert_eq!(steps.len(), 1);
    assert_eq!(steps[0], N7 { n: 1, a: vec![] });
    let dist = dist7(&empty);
    for g in states7() {
        assert_eq!(dist[&g], g.size(), "{g:?}");
    }
    let one = N7 { n: 1, a: vec![] };
    assert_eq!(dist[&one], 1);
    let sixth_potential = 1 + 2 * (2 - std::cmp::min(0, 1));
    assert_eq!(sixth_potential, 5);
    assert_ne!(1, sixth_potential);
    assert!(!reach7(&one).contains(&empty));
    for g in states7() {
        for h in steps7(&g) {
            let left = g.size();
            let right = h.size();
            assert_eq!(left.abs_diff(right), 1);
        }
    }
}

#[test]
fn eighth_cost_and_reach_factor_through_the_r_part_inside_the_cap() {
    assert_eq!(glue(2, 0, 1, 1), 0);
    assert_eq!(glue(3, 0, 2, 1), 1);
    let given = given_a();
    assert!(states8().contains(&given));
    assert_eq!(cost_a(&given), 3);
    assert_eq!(lost_a(&given), 0);
    for g in states8() {
        let part = g.r_part();
        assert_eq!(cost_a(&g), cost_a(&part) + s_total(&g), "{g:?}");
        assert_eq!(s_total(&part), 0);
        assert_eq!(part.b, g.b);
        for h in steps8(&g, Mode::Full) {
            assert!(cost_a(&h) <= cost_a(&g) + 1);
            if g.b == 0 {
                assert_eq!(h.b, 0);
            }
            let s_add = h.a.len() == g.a.len() + 1
                && matches!(h.a.first(), Some(t) if t.q == Rel2::S);
            if s_add {
                assert_eq!(h.r_part().a, g.r_part().a);
                assert_eq!(h.n, g.n);
                assert_eq!(h.b, g.b);
            }
        }
    }
    let dist = dist8(&given);
    for (h, k) in &dist {
        assert!(cost_a(h) <= *k + 3);
    }
    let states = states8();
    for g in &states {
        let full = reach8(g, Mode::Full);
        let r_only = reach8(&g.r_part(), Mode::ROnly);
        for h in &states {
            let names = names_allow(g, h);
            assert_eq!(full.contains(h), names, "full {g:?} -> {h:?}");
            assert_eq!(
                r_only.contains(&h.r_part()),
                names,
                "r-part {g:?} -> {h:?}"
            );
        }
    }
    let merged = D8 {
        n: 2,
        a: vec![],
        b: 0,
    };
    let apart = D8 {
        n: 2,
        a: vec![ARB],
        b: 1,
    };
    assert!(!reach8(&merged, Mode::Full).contains(&apart));
    let with_s = given.add(Atom2 {
        q: Rel2::S,
        x: 0,
        y: 1,
    });
    assert!(reach8(&given, Mode::Full).contains(&with_s));
    assert!(!reach8(&given, Mode::ROnly).contains(&with_s));
}
