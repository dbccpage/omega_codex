//! Finite computation: characters of the two-point exchange and relative labels.
//!
//! Independent of the Lean module: the carriers are rebuilt here and every map is enumerated;
//! nothing is read from Lean.
//!
//! What is computed (exhaustive over the stated finite sets).
//!  1. Characters. The group C2 = {e, r} with r*r = e, the polarities {+1, -1} with integer
//!     multiplication. All 4 maps C2 -> {+1, -1}. Those with f(e) = +1 and f(g*h) = f(g) f(h):
//!     expected exactly the trivial map and the sign map. Also counted: maps with f(e) = +1
//!     alone; there are 2 as well, the same two.
//!  2. Conditional sign. Among the characters, those with f(r) != +1: expected exactly the
//!     sign. Nontriviality against injectivity: expected to agree on every character.
//!  3. Label separation. For each character and each basepoint b, the value of x relative to b
//!     is f(displacement(b, x)), displacement = r iff b != x. Nontriviality against "the value
//!     at not b differs from the value at b": expected to agree on all 2 x 2 cases.
//!  4. Relative labels. All 4 maps Bool -> {+1, -1} with label(not x) = -label(x): expected
//!     exactly 2, related by global negation; with label(false) = +1: exactly 1. The sign read
//!     from either basepoint is a label, +1 at its own basepoint, and the two differ by global
//!     negation.
//!
//! Controls. Without the negation clause the two maps with label(not x) = label(x) are the
//! constant ones. On three points no fixed-point-free involution exists (0 of 6 permutations).
//! The tests break the group law, the polarity product, the label rule, the displacement and
//! the codomain one at a time and require the run to fail.
//!
//! Label: FINITE_COMPUTATION. A finite check on the declared carriers, not a proof of anything
//! beyond them.

use crate::pyjson::J;
use std::collections::BTreeMap;

pub const LABEL: &str = "FINITE_COMPUTATION";
/// C2 elements: 0 is e, 1 is r.
pub const E: usize = 0;
pub const R: usize = 1;
pub const POL: [i64; 2] = [1, -1];

/// A map from a two-element domain, by index (C2: e, r; Bool: false, true).
pub type Map2 = [i64; 2];

pub fn c2_mul(g: usize, h: usize) -> usize {
    if g == h {
        E
    } else {
        R
    }
}

pub fn pol_mul(a: i64, b: i64) -> i64 {
    a * b
}

pub fn displacement(base: bool, x: bool) -> usize {
    if base != x {
        R
    } else {
        E
    }
}

pub fn is_relative_label(label: &Map2) -> bool {
    [false, true].iter().all(|x| label[!*x as usize] == -label[*x as usize])
}

/// The parts of the computation the tests replace one at a time.
pub struct Hooks<'a> {
    pub c2_mul: &'a dyn Fn(usize, usize) -> usize,
    pub pol_mul: &'a dyn Fn(i64, i64) -> i64,
    pub displacement: &'a dyn Fn(bool, bool) -> usize,
    pub is_relative_label: &'a dyn Fn(&Map2) -> bool,
    pub pol: &'a [i64],
}

impl Hooks<'static> {
    pub fn standard() -> Hooks<'static> {
        Hooks {
            c2_mul: &c2_mul,
            pol_mul: &pol_mul,
            displacement: &displacement,
            is_relative_label: &is_relative_label,
            pol: &POL,
        }
    }
}

/// All maps from a two-element domain into `codomain`; the first argument varies slowest.
pub fn maps(codomain: &[i64]) -> Vec<Map2> {
    codomain.iter().flat_map(|a| codomain.iter().map(move |b| [*a, *b])).collect()
}

pub fn is_character(f: &Map2, hooks: &Hooks) -> bool {
    f[E] == 1
        && [E, R].iter().all(|g| [E, R].iter().all(|h| f[(hooks.c2_mul)(*g, *h)] == (hooks.pol_mul)(f[*g], f[*h])))
}

fn sorted(v: &[Map2]) -> Vec<Map2> {
    let mut s = v.to_vec();
    s.sort();
    s
}

pub fn run_checks(hooks: &Hooks) -> J {
    let bools = [false, true];
    let all_maps = maps(hooks.pol);
    let chars: Vec<Map2> = all_maps.iter().copied().filter(|f| is_character(f, hooks)).collect();
    let unit_only: Vec<Map2> = all_maps.iter().copied().filter(|f| f[E] == 1).collect();
    let trivial: Map2 = [1, 1];
    let sign: Map2 = [1, -1];
    let nontrivial: Vec<Map2> = chars.iter().copied().filter(|f| f[R] != 1).collect();
    let nontriv_iff_injective = chars.iter().all(|f| (f[R] != 1) == (f[R] != f[E]));
    let separation_agrees = chars.iter().all(|f| {
        bools.iter().all(|b| (f[R] != 1) == (f[(hooks.displacement)(*b, !*b)] != f[(hooks.displacement)(*b, *b)]))
    });
    let labels: Vec<Map2> = maps(hooks.pol).into_iter().filter(|l| (hooks.is_relative_label)(l)).collect();
    let based: Vec<Map2> = labels.iter().copied().filter(|l| l[0] == 1).collect();
    let sign_from = |b: bool| -> Map2 { [sign[(hooks.displacement)(b, false)], sign[(hooks.displacement)(b, true)]] };
    let flip = (0..2).all(|x| sign_from(false)[x] == -sign_from(true)[x]);
    let no_neg: Vec<Map2> = maps(hooks.pol).into_iter().filter(|l| l[1] == l[0]).collect();
    let mut free_invols_on_three = 0;
    for p in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        if (0..3).all(|i| p[p[i]] == i) && (0..3).all(|i| p[i] != i) {
            free_invols_on_three += 1;
        }
    }

    let counts: BTreeMap<&str, i64> = [
        ("maps", all_maps.len() as i64),
        ("characters", chars.len() as i64),
        ("unit_law_only", unit_only.len() as i64),
        ("nontrivial_characters", nontrivial.len() as i64),
        ("relative_labels", labels.len() as i64),
        ("relative_labels_after_basepoint", based.len() as i64),
        ("labels_without_negation", no_neg.len() as i64),
        ("free_involutions_on_three", free_invols_on_three),
    ]
    .into_iter()
    .collect();
    let expected: BTreeMap<&str, i64> = [
        ("maps", 4),
        ("characters", 2),
        ("unit_law_only", 2),
        ("nontrivial_characters", 1),
        ("relative_labels", 2),
        ("relative_labels_after_basepoint", 1),
        ("labels_without_negation", 2),
        ("free_involutions_on_three", 0),
    ]
    .into_iter()
    .collect();
    let checks: BTreeMap<&str, bool> = [
        ("characters_are_trivial_and_sign", sorted(&chars) == sorted(&[trivial, sign])),
        ("unit_law_gives_the_same_two", sorted(&unit_only) == sorted(&chars)),
        ("nontrivial_is_the_sign", nontrivial == vec![sign]),
        ("nontrivial_iff_injective", nontriv_iff_injective),
        ("nontrivial_iff_labels_separate", separation_agrees),
        ("labels_related_by_negation", labels.len() == 2 && (0..2).all(|x| labels[0][x] == -labels[1][x])),
        ("sign_labels_from_both_basepoints", bools.iter().all(|b| (hooks.is_relative_label)(&sign_from(*b)))),
        ("sign_positive_at_its_basepoint", bools.iter().all(|b| sign_from(*b)[*b as usize] == 1)),
        ("basepoint_flip_is_global_negation", flip),
        ("labels_without_negation_are_constant", no_neg.iter().all(|l| l[0] == l[1])),
    ]
    .into_iter()
    .collect();

    let mut mismatches: Vec<J> = counts
        .iter()
        .filter(|(k, v)| expected[*k] != **v)
        .map(|(k, v)| crate::jobj! { "count" => *k, "expected" => expected[k], "got" => *v })
        .collect();
    mismatches.extend(checks.iter().filter(|(_, v)| !**v).map(|(k, v)| crate::jobj! { "check" => *k, "got" => *v }));
    let mut res = crate::jobj! { "ok" => mismatches.is_empty(), "label" => LABEL, "mismatches" => J::Arr(mismatches) };
    for (k, v) in counts {
        res.set(k, v);
    }
    for (k, v) in checks {
        res.set(k, v);
    }
    res
}

/// Print the report and the verdict; return the exit code.
pub fn main() -> i32 {
    let res = run_checks(&Hooks::standard());
    println!("{}", res.dumps(None, true));
    let ok = res["ok"] == J::Bool(true);
    println!("{}", if ok { "PASS" } else { "FAIL" });
    if ok {
        0
    } else {
        1
    }
}
