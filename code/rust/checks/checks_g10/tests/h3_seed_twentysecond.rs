//! Finite witnesses for the twenty-second gap: merge, undo, record, seventh read-back.
//!
//! The grid-sum cost already witnessed by DER-88 is not rechecked here.
//! These tests are a bounded comparison, not the Lean proofs.

use std::path::PathBuf;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rel {
    R,
    S,
}

impl Rel {
    fn other(self) -> Self {
        match self {
            Rel::R => Rel::S,
            Rel::S => Rel::R,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Atom {
    q: Rel,
    x: u32,
    y: u32,
}

fn partner(a: Atom) -> Atom {
    Atom { q: a.q.other(), x: a.x, y: a.y }
}

fn del(a: Atom, xs: &[Atom]) -> Vec<Atom> {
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

fn split(xs: &[Atom]) -> (Vec<Atom>, Vec<Atom>) {
    if xs.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let (plain_tail, together_tail) = split(&xs[1..]);
    let a = xs[0];
    if plain_tail.iter().any(|b| *b == partner(a)) {
        let p = del(partner(a), &plain_tail);
        let mut t = vec![a, partner(a)];
        t.extend(together_tail);
        (p, t)
    } else {
        let mut p = vec![a];
        p.extend(plain_tail);
        (p, together_tail)
    }
}

fn plain(xs: &[Atom]) -> Vec<Atom> {
    split(xs).0
}

fn together(xs: &[Atom]) -> Vec<Atom> {
    split(xs).1
}

fn count(a: Atom, xs: &[Atom]) -> usize {
    xs.iter().filter(|b| **b == a).count()
}

fn plain_perm(xs: &[Atom], ys: &[Atom]) -> bool {
    if xs.len() != ys.len() {
        return false;
    }
    let mut seen = xs.to_vec();
    for a in ys {
        if !seen.contains(a) {
            seen.push(*a);
        }
    }
    seen.into_iter().all(|a| count(a, xs) == count(a, ys))
}

#[derive(Clone, Debug)]
struct St {
    n: u32,
    a: Vec<Atom>,
}

fn size(g: &St) -> usize {
    g.n as usize + g.a.len()
}

fn phi(g: &St) -> usize {
    g.n as usize + plain(&g.a).len()
}

fn add(g: &St, atom: Atom) -> St {
    let mut a = vec![atom];
    a.extend(g.a.iter().copied());
    St { n: g.n, a }
}

fn same(g: &St, h: &St) -> bool {
    g.n == h.n && plain_perm(&plain(&g.a), &plain(&h.a))
}

fn r_atom(p: (u32, u32)) -> Atom {
    Atom { q: Rel::R, x: p.0, y: p.1 }
}

fn r_parts(xs: &[Atom]) -> Option<Vec<(u32, u32)>> {
    let mut out = Vec::with_capacity(xs.len());
    for a in xs {
        if a.q != Rel::R {
            return None;
        }
        out.push((a.x, a.y));
    }
    Some(out)
}

fn glue(n: u32, u: u32, v: u32, w: u32) -> u32 {
    let moved = if w == v { u } else { w };
    if moved == n - 1 { v } else { moved }
}

fn spread(c: usize) -> Vec<Atom> {
    let mut v = Vec::with_capacity(2 * c);
    for _ in 0..c {
        v.push(Atom { q: Rel::R, x: 0, y: 1 });
        v.push(Atom { q: Rel::S, x: 1, y: 0 });
    }
    v
}

fn loops(c: usize) -> Vec<Atom> {
    let mut v = Vec::with_capacity(2 * c);
    for _ in 0..c {
        v.push(Atom { q: Rel::R, x: 0, y: 0 });
        v.push(Atom { q: Rel::S, x: 0, y: 0 });
    }
    v
}

fn atoms_below(n: u32) -> Vec<Atom> {
    let mut v = Vec::new();
    for q in [Rel::R, Rel::S] {
        for x in 0..n {
            for y in 0..n {
                v.push(Atom { q, x, y });
            }
        }
    }
    v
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
fn module_names_the_four_absent_paths() {
    let path = repo_root().join("fm/lean/WitnessedDifference/H3SeedTwentysecond.lean");
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let text = text.replace("\r\n", "\n");
    for needle in [
        "lean4_core/Twentysecond/Merge.lean",
        "lean4_core/Twentysecond/Undo.lean",
        "lean4_core/Twentysecond/Record.lean",
        "lean4_core/Twentysecond/Seventh.lean",
        "theorem merge_loses",
        "theorem two_additions_return_iff",
        "theorem readBack_none_phi",
        "theorem identify_takes",
        "theorem ofR_same_iff",
        "theorem carried_additions_merge",
    ] {
        assert!(text.contains(needle), "missing {needle}");
    }
    assert!(!text.contains("sorry"), "sorry is not a proof");
    assert!(!text.contains("admit"), "admit is not a proof");
    assert!(
        !text.contains("phi_eq_excess"),
        "the grid-sum identity is not this gap"
    );
}

#[test]
fn merge_loses_one_term_against_both_relations() {
    let r = Atom { q: Rel::R, x: 0, y: 0 };
    let s = Atom { q: Rel::S, x: 0, y: 0 };
    let one = St { n: 1, a: vec![] };
    let both = St { n: 1, a: vec![r, s] };
    assert!(same(&one, &both));
    assert_ne!(one.a.len(), both.a.len());
    assert_eq!(size(&one), 1);
    assert_eq!(size(&both), 3);
    assert_eq!(count(r, &one.a), 0);
    assert_eq!(count(r, &both.a), 1);
    assert_eq!(count(s, &one.a), 0);
    assert_eq!(count(s, &both.a), 1);
    assert!(together(&one.a).is_empty());
    assert_eq!(together(&both.a), vec![r, s]);
    assert!(plain(&both.a).is_empty());
}

#[test]
fn two_additions_return_exactly_on_a_partner_pair() {
    let r = Atom { q: Rel::R, x: 0, y: 0 };
    let s = partner(r);
    let samples = [
        St { n: 2, a: vec![] },
        St { n: 2, a: vec![r] },
        St { n: 2, a: vec![r, s] },
        St { n: 2, a: vec![Atom { q: Rel::R, x: 0, y: 1 }] },
        St {
            n: 2,
            a: vec![Atom { q: Rel::R, x: 0, y: 1 }, Atom { q: Rel::S, x: 1, y: 0 }],
        },
        St { n: 1, a: vec![] },
    ];
    let grid = atoms_below(2);
    for g in &samples {
        for a in &grid {
            for b in &grid {
                if a.x >= g.n || a.y >= g.n || b.x >= g.n || b.y >= g.n {
                    continue;
                }
                let end = add(&add(g, *a), *b);
                let returned = same(g, &end);
                assert_eq!(returned, *b == partner(*a));
                if *b == partner(*a) {
                    assert_eq!(size(&end), size(g) + 2);
                }
            }
        }
    }
    let one = St { n: 1, a: vec![] };
    let undone = add(&add(&one, r), s);
    assert!(same(&one, &undone));
    assert_eq!(size(&undone), size(&one) + 2);
}

#[test]
fn record_moves_and_one_identification_takes_any_even_drop() {
    let r = Atom { q: Rel::R, x: 0, y: 0 };
    let s = partner(r);
    let one = St { n: 1, a: vec![] };
    let after_r = add(&one, r);
    assert!(plain(&one.a).iter().all(|b| *b != partner(r)));
    assert_eq!(plain(&after_r.a).len(), plain(&one.a).len() + 1);
    let after_s = add(&after_r, s);
    assert!(plain(&after_r.a).contains(&partner(s)));
    assert_eq!(plain(&after_s.a).len() + 1, plain(&after_r.a).len());
    assert_eq!(after_r.a.len(), one.a.len() + 1);

    let only_r = St { n: 1, a: vec![r] };
    let removed = St { n: 1, a: del(r, &only_r.a) };
    assert!(plain(&only_r.a).contains(&r));
    assert_eq!(plain(&removed.a).len() + 1, plain(&only_r.a).len());
    let both = St { n: 1, a: vec![r, s] };
    let removed_r = St { n: 1, a: del(r, &both.a) };
    assert!(!plain(&both.a).contains(&r));
    assert_eq!(plain(&removed_r.a).len(), plain(&both.a).len() + 1);

    let grown = St { n: one.n + 1, a: one.a.clone() };
    assert_eq!(grown.n, 2);
    assert_eq!(plain(&grown.a).len(), plain(&one.a).len());

    for c in 0..6 {
        let listed = spread(c);
        assert_eq!(listed.len(), 2 * c);
        assert!(listed.iter().all(|a| {
            *a == Atom { q: Rel::R, x: 0, y: 1 } || *a == Atom { q: Rel::S, x: 1, y: 0 }
        }));
        assert_eq!(plain(&listed).len(), 2 * c);
        let image: Vec<Atom> = listed
            .iter()
            .map(|a| Atom {
                q: a.q,
                x: glue(2, 0, 1, a.x),
                y: glue(2, 0, 1, a.y),
            })
            .collect();
        assert_eq!(image, loops(c));
        assert!(plain(&image).is_empty());
        assert_eq!(together(&image), image);
        let before = 2 + plain(&listed).len();
        let after_terms = 1;
        let after_assert = plain(&image).len();
        assert_eq!(before, after_terms + after_assert + 2 * c + 1);
        assert_eq!(plain(&listed).len(), after_assert + 2 * c);
    }
}

#[test]
fn seventh_readback_is_one_to_one_and_none_costs_two() {
    let pairs = [(0, 0), (0, 1), (1, 0)];
    let embedded: Vec<Atom> = pairs.into_iter().map(r_atom).collect();
    assert_eq!(plain(&embedded), embedded);
    assert_eq!(r_parts(&plain(&embedded)), Some(pairs.to_vec()));
    assert_eq!(1 + plain(&embedded).len(), 1 + pairs.len());

    let swapped = vec![pairs[1], pairs[0], pairs[2]];
    let swapped_atoms: Vec<Atom> = swapped.into_iter().map(r_atom).collect();
    assert!(plain_perm(&plain(&embedded), &plain(&swapped_atoms)));
    let extra = {
        let mut v = embedded.clone();
        v.push(Atom { q: Rel::S, x: 0, y: 0 });
        v
    };
    assert!(!plain_perm(&plain(&embedded), &plain(&extra)));

    let asa = St { n: 1, a: vec![Atom { q: Rel::S, x: 0, y: 0 }] };
    assert!(r_parts(&plain(&asa.a)).is_none());
    assert_eq!(phi(&asa), 2);

    // Task: a well-formed state whose plain part is not a seventh state.
    // Comparison class: states with n ≤ 2 and at most three assertions on terms below n.
    // Cost measure: phi = n + plain length, the fewest-change cost on this carrier.
    // Bound checked on that class: phi ≥ 2, and phi = 2 only for plain part `asa` at n = 1.
    for n in 0..3 {
        let alphabet = atoms_below(n);
        let mut acc = Vec::new();
        walk_lists(&alphabet, 3, &mut acc, &mut |list| {
            let g = St { n, a: list.to_vec() };
            if r_parts(&plain(&g.a)).is_none() {
                assert!(phi(&g) >= 2, "n={n} list={list:?}");
                if phi(&g) == 2 {
                    assert_eq!(n, 1);
                    assert_eq!(plain(&g.a), vec![Atom { q: Rel::S, x: 0, y: 0 }]);
                }
            }
        });
    }
}

fn walk_lists(alphabet: &[Atom], max_len: usize, acc: &mut Vec<Atom>, visit: &mut impl FnMut(&[Atom])) {
    visit(acc);
    if acc.len() == max_len {
        return;
    }
    for a in alphabet {
        acc.push(*a);
        walk_lists(alphabet, max_len, acc, visit);
        acc.pop();
    }
}
