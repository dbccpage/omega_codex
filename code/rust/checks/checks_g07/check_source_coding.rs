//! Finite computation: Kraft sums of prefix-free binary codes, the canonical code, and the
//! integer source coding bound of DER-501 and DER-502. Port of `scripts/check_source_coding.py`,
//! ported from scripts/check_source_coding.py at c4247148381623c7006717dd558b4b81ae74f9e1,
//! with one added section (7, the empty word, review item 77-A).
//!
//! DAG ids: DER-501, DER-502. Lean: lean4/Computation/SourceCoding.lean. This is a finite
//! check, not a proof: nothing here reads the Lean file or its receipt; the definitions are
//! restated on finite data and enumerated. The Lean statements whose finite shadows are
//! enumerated: `PrefixFree`, `kraft`, `prefixFree_nil_mem`, `kraft_converse`, `kraft_iff`,
//! `canon_spec`, `kraftCode`, `prefix_decode_unique` (with its hypothesis `hnil : [] ∉ C`),
//! `gibbs`, `shannon_bound`, `source_coding_bound`, `shLen_spec`, `shLen_upper`,
//! `shannon_lengths_kraft`, `shannon_lengths_cost`, `shannon_code_exists`, and the fixtures
//! `fixture_code_prefix_free`, `fixture_dyadic_equality`, `fixture_dyadic_shannon`,
//! `fixture_three_one`, `fixture_kraft_needed`, `fixture_uniform_eight`, `fixture_zero_count`.
//!
//! What is computed (integers, tuples and exact fractions; no floating point, no logarithm).
//! A word is a tuple of 0 and 1. A code is a list of words; it is prefix-free when no word is
//! a prefix of a word at another position (so a word may not occur twice).
//!     kraft(L, ls) = sum of 2^(L - l) over the lengths l in ls, each l at most L;
//!     feasible     = kraft(L, ls) <= 2^L;
//!     cost         = sum n_i * l_i for counts n_i and lengths l_i, in bits;
//!     floor        = n^n <= 2^cost * prod n_i^n_i, with n = sum n_i;
//!     shLen(N, m)  = the least l with N <= m * 2^l.
//!  1. Kraft. For L = 0..3, every set of words of length at most L (2, 8, 128, 32768 sets):
//!     the prefix-free ones are counted (2, 5, 26, 677 expected from a(L) = a(L-1)^2 + 1) and
//!     each has kraft <= 2^L. A prefix-free code that holds the empty word is that word alone.
//!     A word listed twice is refused.
//!  2. Converse. For L = 0..3 the multisets of lengths of the prefix-free codes of step 1 are
//!     exactly the multisets of at most 2^L + 1 lengths in 0..L that are feasible. For
//!     L = 0..4 and every such feasible multiset, in three orders with labels attached, the
//!     canonical code is prefix-free and keeps each label with its length. Feasibility is
//!     compared with the exact fraction sum of 2^(-l) <= 1.
//!  3. Decoding. For every prefix-free code of step 1 without the empty word and every two
//!     sequences of at most 3 codewords: equal concatenations come from equal sequences. The
//!     code 0, 01, 10, which is not prefix-free, has two sequences with one concatenation.
//!  4. Floor. For every count vector of 1..4 letters with counts 1..4 and every length vector
//!     with entries 0..3: if feasible, the floor holds, with equality exactly when
//!     n_i * 2^l_i = n for every i; if not feasible, the floor is evaluated and the outcomes
//!     are counted. Also for every prefix-free code of step 1 with 1..4 words and counts 1..3.
//!  5. Shannon lengths. For 1 <= m <= N <= 64: shLen is the least such l, agrees with a search
//!     with fuel N and with the bit length of ceil(N / m) - 1, and m * 2^shLen < 2 N. For
//!     every count vector of 1..5 letters with counts 1..5: the lengths shLen(n, n_i) are
//!     feasible, their canonical code is prefix-free, the floor holds and
//!     2^cost * prod n_i^n_i < 2^n * n^n strictly.
//!  6. Fixtures, exact numbers (see [`run_with`]): 4^4 = 2^6 * 4; (3,1): 256 <= 864 < 4096 and
//!     the code 0, 1 costs 4; (1,1,2): kraft 5 at L = 2 and 256 > 128; 8^8 = 2^24; a zero
//!     count's search returns its fuel, 4.
//!  7. The empty word (review item 77-A), a documented convention. PrefixFree admits the
//!     singleton code [[]]; its Kraft sum at L = 0 is 1 = 2^0 and the single-shot bound with
//!     one symbol (n = 1, l = 0) holds with equality, 1 <= 2^0 * 1. Stream decoding is
//!     ambiguous: one and two occurrences of the empty codeword both concatenate to the empty
//!     bit string. So unique parsing of sequences of any length needs [] not in C, which is
//!     the hypothesis `hnil` of `prefix_decode_unique`. Checked: an ambiguity is found for
//!     every enumerated prefix-free code holding the empty word (one per level, 4 in all), and
//!     none for the prefix-free codes without it, sequences of at most 3 codewords.
//!
//! One minimum is reported (step 4 with step 5). Task: lossless prefix coding of a count
//! vector. Comparison class: the feasible length vectors with entries 0..3, for count vectors
//! of 1..4 letters with counts 1..4. Cost measure: total length sum n_i * l_i in bits; the
//! codebook and running cost are not counted. Reported: on how many of these count vectors
//! the Shannon lengths cost more than the least cost in the class. No least cost is claimed
//! outside the class.
//!
//! Negative cases, each must be refused: "some prefix-free code has kraft above 2^L"; "some
//! length multiset that is not feasible is the lengths of a prefix-free code"; "the floor
//! holds for every length vector, feasible or not"; "Shannon lengths always have the least
//! cost"; "the upper bound is not strict on some count vector"; "0, 01, 10 decodes uniquely";
//! "a word may be listed twice in a prefix-free code"; and (added with section 7) "the code
//! [[]] decodes streams uniquely".
//!
//! Enumeration bounds: code levels L = 0..3; canonical-code levels 0..4; decoded sequences of
//! at most 3 codewords; floor over 1..4 letters, counts 1..4, lengths 0..3; code floor counts
//! 1..3; Shannon table N <= 64; Shannon sources 1..5 letters with counts 1..5.
//!
//! Not covered here: codes that are uniquely decodable and not prefix-free (McMillan); the
//! exact minimum for general sources (Huffman); any limit, block coding or real-valued
//! entropy; alphabets of more than two marks. A pass shows only the counts printed, at these
//! bounds.

use crate::pyjson::{obj, Style, J};
use num_bigint::{BigInt, BigUint};
use num_rational::Ratio;
use num_traits::One;
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub const CODE_LEVELS: [usize; 4] = [0, 1, 2, 3];
pub const CANON_LEVELS: [usize; 5] = [0, 1, 2, 3, 4];
pub const DECODE_SEQUENCE: usize = 3;
pub const FLOOR_LETTERS: [usize; 4] = [1, 2, 3, 4];
pub const FLOOR_COUNTS: [u64; 4] = [1, 2, 3, 4];
pub const FLOOR_LENGTHS: [usize; 4] = [0, 1, 2, 3];
pub const CODE_COUNTS: [u64; 3] = [1, 2, 3];
pub const SHANNON_TABLE: u64 = 64;
pub const SHANNON_LETTERS: [usize; 5] = [1, 2, 3, 4, 5];
pub const SHANNON_COUNTS: [u64; 5] = [1, 2, 3, 4, 5];

pub type Word = Vec<u8>;

/// `itertools.product(values, repeat=n)`, last position fastest.
pub fn product<T: Clone>(values: &[T], n: usize) -> Vec<Vec<T>> {
    let mut out: Vec<Vec<T>> = vec![Vec::new()];
    for _ in 0..n {
        out = out
            .into_iter()
            .flat_map(|p| {
                values.iter().map(move |v| {
                    let mut q = p.clone();
                    q.push(v.clone());
                    q
                })
            })
            .collect();
    }
    out
}

/// Every word of length 0..=max_length, shorter first, each length in lexicographic order.
pub fn words(max_length: usize) -> Vec<Word> {
    (0..=max_length).flat_map(|n| product(&[0u8, 1], n)).collect()
}

pub fn is_prefix(a: &[u8], b: &[u8]) -> bool {
    a.len() <= b.len() && b[..a.len()] == *a
}

/// No word is a prefix of a word at another position.
pub fn is_prefix_free(code: &[Word]) -> bool {
    !(0..code.len()).any(|i| (0..code.len()).any(|j| i != j && is_prefix(&code[i], &code[j])))
}

pub fn kraft(level: usize, lengths: &[usize]) -> u64 {
    lengths.iter().map(|l| 1u64 << (level - l)).sum()
}

pub fn kraft_feasible(level: usize, lengths: &[usize]) -> bool {
    lengths.iter().all(|l| *l <= level) && kraft(level, lengths) <= 1u64 << level
}

/// sum of 2^(-l) <= 1 as an exact fraction.
pub fn kraft_fraction_feasible(lengths: &[usize]) -> bool {
    let sum: Ratio<i64> = lengths.iter().map(|l| Ratio::new(1, 1i64 << l)).fold(Ratio::from_integer(0), |a, b| a + b);
    sum <= Ratio::from_integer(1)
}

/// Sort by length (stable), give each the next free block of 2^(level - length) words of
/// length `level`, written as `length` bits (big-endian).
pub fn canonical_code<L: Clone>(level: usize, labelled: &[(L, usize)]) -> Vec<(L, Word)> {
    let mut sorted = labelled.to_vec();
    sorted.sort_by_key(|p| p.1);
    let mut out = Vec::new();
    let mut start: u64 = 0;
    for (label, l) in sorted {
        let value = start >> (level - l);
        out.push((label, (0..l).map(|bit| ((value >> (l - 1 - bit)) & 1) as u8).collect()));
        start += 1u64 << (level - l);
    }
    out
}

/// The least l with total <= m * 2^l; m positive.
pub fn shannon_length(total: u64, m: u64) -> u64 {
    let mut l = 0;
    while total > m << l {
        l += 1;
    }
    l
}

/// The search as a recursion with fuel `total`; returns the fuel when nothing is met.
pub fn shannon_search_with_fuel(total: u64, m: u64) -> u64 {
    let (mut fuel, mut l) = (total, 0u64);
    while fuel > 0 {
        if total <= m << l {
            return l;
        }
        fuel -= 1;
        l += 1;
    }
    l
}

pub fn cost(counts: &[u64], lengths: &[usize]) -> u64 {
    counts.iter().zip(lengths).map(|(n, l)| n * *l as u64).sum()
}

pub fn self_product(counts: &[u64]) -> BigUint {
    counts.iter().map(|n| BigUint::from(*n).pow(*n as u32)).fold(BigUint::one(), |a, b| a * b)
}

/// (n^n, 2^cost * prod n_i^n_i), exact.
pub fn floor_sides(counts: &[u64], lengths: &[usize]) -> (BigUint, BigUint) {
    let n: u64 = counts.iter().sum();
    (BigUint::from(n).pow(n as u32), (BigUint::one() << cost(counts, lengths)) * self_product(counts))
}

/// Every set of words of length at most `level`, kept when the predicate accepts it.
pub fn prefix_free_codes(level: usize, prefix_free: fn(&[Word]) -> bool) -> Vec<Vec<Word>> {
    let ws = words(level);
    let mut out = Vec::new();
    for mask in 0u64..(1u64 << ws.len()) {
        let code: Vec<Word> = ws.iter().enumerate().filter(|(bit, _)| (mask >> bit) & 1 == 1).map(|(_, w)| w.clone()).collect();
        if prefix_free(&code) {
            out.push(code);
        }
    }
    out
}

/// `itertools.combinations_with_replacement(values, size)` for size = 0..=max_size.
pub fn multisets(values: &[usize], max_size: usize) -> Vec<Vec<usize>> {
    fn go(values: &[usize], from: usize, size: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == size {
            out.push(cur.clone());
            return;
        }
        for i in from..values.len() {
            cur.push(values[i]);
            go(values, i, size, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    for size in 0..=max_size {
        go(values, 0, size, &mut Vec::new(), &mut out);
    }
    out
}

fn flatten(seq: &[Word]) -> Word {
    seq.iter().flatten().copied().collect()
}

/// Two different non-empty sequences of at most `max_seq` codewords with one concatenation,
/// the first met in the order of `itertools.product` by size (sizes 1, 2, ...); `None` when
/// there is none. (With the empty word the empty sequence collides too; the non-empty pair
/// is the one reported, so that [[]] shows one against two occurrences.)
pub fn stream_collision(code: &[Word], max_seq: usize) -> Option<(Vec<Word>, Vec<Word>)> {
    let mut seen: HashMap<Word, Vec<Word>> = HashMap::new();
    for size in 1..=max_seq {
        for seq in product(code, size) {
            let flat = flatten(&seq);
            match seen.get(&flat) {
                Some(prev) if *prev != seq => return Some((prev.clone(), seq)),
                Some(_) => {}
                None => {
                    seen.insert(flat, seq);
                }
            }
        }
    }
    None
}

/// The predicates `run` uses; replace one to test that the check notices.
#[derive(Clone, Copy)]
pub struct Hooks {
    pub prefix_free: fn(&[Word]) -> bool,
    pub feasible: fn(usize, &[usize]) -> bool,
    pub sh_len: fn(u64, u64) -> u64,
}

impl Default for Hooks {
    fn default() -> Hooks {
        Hooks { prefix_free: is_prefix_free, feasible: kraft_feasible, sh_len: shannon_length }
    }
}

pub fn run() -> J {
    run_with(&Hooks::default())
}

fn big(n: &BigUint) -> J {
    J::from(BigInt::from(n.clone()))
}

fn sides(p: (BigUint, BigUint)) -> J {
    J::Arr(vec![big(&p.0), big(&p.1)])
}

fn word_j(w: &Word) -> J {
    J::Arr(w.iter().map(|b| J::from(*b)).collect())
}

fn ints<T: Copy + Into<J>>(v: &[T]) -> J {
    J::Arr(v.iter().map(|x| (*x).into()).collect())
}

pub fn run_with(h: &Hooks) -> J {
    let (prefix_free, feasible, sh_len) = (h.prefix_free, h.feasible, h.sh_len);
    let mut work_units: u64 = 0;
    let mut failures: BTreeMap<String, u64> = BTreeMap::new();
    let mut fail = |name: &str| *failures.entry(name.to_string()).or_insert(0) += 1;

    // 1. Kraft on every prefix-free code.
    let mut codes: BTreeMap<usize, Vec<Vec<Word>>> = BTreeMap::new();
    let mut code_counts = Vec::new();
    let mut kraft_equal = Vec::new();
    let mut above = 0u64;
    let mut expected = 1usize;
    for level in CODE_LEVELS {
        expected = expected * expected + 1;
        let found = prefix_free_codes(level, prefix_free);
        work_units += 1u64 << words(level).len();
        code_counts.push((level.to_string(), J::from(found.len())));
        if found.len() != expected {
            fail("prefix_free_code_count");
        }
        let mut equal = 0u64;
        for code in &found {
            let lengths: Vec<usize> = code.iter().map(Vec::len).collect();
            let k = kraft(level, &lengths);
            above += u64::from(k > 1u64 << level);
            equal += u64::from(k == 1u64 << level);
            if code.contains(&Word::new()) && *code != vec![Word::new()] {
                fail("empty_word_stands_alone");
            }
        }
        kraft_equal.push((level.to_string(), J::from(equal)));
        codes.insert(level, found);
    }
    if above > 0 {
        fail("kraft");
    }
    let all_words = words(*CODE_LEVELS.last().unwrap());
    let duplicates_refused = all_words.iter().filter(|w| !prefix_free(&[(*w).clone(), (*w).clone()])).count();
    if duplicates_refused != all_words.len() {
        fail("word_listed_twice");
    }

    // 2. Converse.
    let (mut infeasible_with_code, mut feasible_without_code) = (0usize, 0usize);
    let mut feasible_by_level = Vec::new();
    let (mut canon_cases, mut canon_failures, mut fraction_disagreements) = (0u64, 0u64, 0u64);
    for level in CANON_LEVELS {
        let mut feasible_sets: BTreeSet<Vec<usize>> = BTreeSet::new();
        let values: Vec<usize> = (0..=level).collect();
        for ls in multisets(&values, (1usize << level) + 1) {
            work_units += 1;
            let ok = feasible(level, &ls);
            if ok != kraft_fraction_feasible(&ls) {
                fraction_disagreements += 1;
            }
            if !ok {
                continue;
            }
            let reversed: Vec<usize> = ls.iter().rev().copied().collect();
            let rotated: Vec<usize> = if ls.is_empty() { Vec::new() } else { [&ls[1..], &ls[..1]].concat() };
            for order in [ls.clone(), reversed, rotated] {
                let labelled: Vec<(usize, usize)> = order.iter().copied().enumerate().collect();
                canon_cases += 1;
                let built = canonical_code(level, &labelled);
                let built_words: Vec<Word> = built.iter().map(|(_, w)| w.clone()).collect();
                let mut kept: Vec<(usize, usize)> = built.iter().map(|(x, w)| (*x, w.len())).collect();
                kept.sort_unstable();
                let mut want = labelled.clone();
                want.sort_unstable();
                if !is_prefix_free(&built_words) || kept != want {
                    canon_failures += 1;
                }
            }
            feasible_sets.insert(ls);
        }
        feasible_by_level.push((level.to_string(), J::from(feasible_sets.len())));
        if let Some(cs) = codes.get(&level) {
            let achieved: BTreeSet<Vec<usize>> = cs
                .iter()
                .map(|code| {
                    let mut l: Vec<usize> = code.iter().map(Vec::len).collect();
                    l.sort_unstable();
                    l
                })
                .collect();
            infeasible_with_code += achieved.difference(&feasible_sets).count();
            feasible_without_code += feasible_sets.difference(&achieved).count();
        }
    }
    if infeasible_with_code > 0 || feasible_without_code > 0 {
        fail("kraft_both_directions");
    }
    if canon_failures > 0 {
        fail("canonical_code");
    }
    if fraction_disagreements > 0 {
        fail("feasible_differs_from_fraction_form");
    }

    // 3. Decoding.
    let (mut decode_codes, mut decode_collisions) = (0u64, 0u64);
    for level in CODE_LEVELS {
        for code in &codes[&level] {
            if code.contains(&Word::new()) || code.is_empty() {
                continue;
            }
            decode_codes += 1;
            let mut seen: HashMap<Word, Vec<Word>> = HashMap::new();
            for size in 0..=DECODE_SEQUENCE {
                for seq in product(code, size) {
                    let flat = flatten(&seq);
                    if *seen.entry(flat).or_insert_with(|| seq.clone()) != seq {
                        decode_collisions += 1;
                    }
                }
            }
        }
    }
    if decode_collisions > 0 {
        fail("decoding");
    }
    let bad_code: Vec<Word> = vec![vec![0], vec![0, 1], vec![1, 0]];
    let bad_collision: [Vec<Word>; 2] = [vec![vec![0], vec![1, 0]], vec![vec![0, 1], vec![0]]];
    let bad_collides = bad_collision.iter().all(|seq| seq.iter().all(|w| bad_code.contains(w)))
        && bad_collision.iter().map(|s| flatten(s)).collect::<BTreeSet<_>>().len() == 1;

    // 4. Floor.
    let level = *FLOOR_LENGTHS.last().unwrap();
    let (mut floor_cases, mut floor_failures, mut equalities, mut equality_rule_failures) = (0u64, 0u64, 0u64, 0u64);
    let (mut infeasible_floor_fails, mut infeasible_floor_holds) = (0u64, 0u64);
    let mut least_cost: BTreeMap<Vec<u64>, u64> = BTreeMap::new();
    for k in FLOOR_LETTERS {
        for counts in product(&FLOOR_COUNTS, k) {
            let n: u64 = counts.iter().sum();
            for lengths in product(&FLOOR_LENGTHS, k) {
                work_units += 1;
                let (left, right) = floor_sides(&counts, &lengths);
                if feasible(level, &lengths) {
                    floor_cases += 1;
                    floor_failures += u64::from(left > right);
                    equalities += u64::from(left == right);
                    let matched = counts.iter().zip(&lengths).all(|(m, l)| m << l == n);
                    equality_rule_failures += u64::from((left == right) != matched);
                    let c = cost(&counts, &lengths);
                    let entry = least_cost.entry(counts.clone()).or_insert(c);
                    if c < *entry {
                        *entry = c;
                    }
                } else if left > right {
                    infeasible_floor_fails += 1;
                } else {
                    infeasible_floor_holds += 1;
                }
            }
        }
    }
    let (mut code_floor_cases, mut code_floor_failures) = (0u64, 0u64);
    for lvl in CODE_LEVELS {
        for code in &codes[&lvl] {
            if !(1..=4).contains(&code.len()) {
                continue;
            }
            let lengths: Vec<usize> = code.iter().map(Vec::len).collect();
            for counts in product(&CODE_COUNTS, code.len()) {
                code_floor_cases += 1;
                let (left, right) = floor_sides(&counts, &lengths);
                code_floor_failures += u64::from(left > right);
            }
        }
    }
    if floor_failures > 0 || code_floor_failures > 0 {
        fail("floor");
    }
    if equality_rule_failures > 0 {
        fail("floor_equality_rule");
    }

    // 5. Shannon lengths.
    let (mut table_cases, mut table_failures) = (0u64, 0u64);
    for total in 1..=SHANNON_TABLE {
        for m in 1..=total {
            table_cases += 1;
            let l = sh_len(total, m);
            let ceil_minus_one = (total + m - 1) / m - 1;
            let bit_length = u64::from(64 - ceil_minus_one.leading_zeros());
            let good = l < 64
                && total <= m << l
                && (0..l).all(|j| m << j < total)
                && l == shannon_search_with_fuel(total, m)
                && l == bit_length
                && m << l < 2 * total;
            table_failures += u64::from(!good);
        }
    }
    if table_failures > 0 {
        fail("shannon_length_table");
    }
    let (mut sources, mut shannon_infeasible, mut shannon_floor_fail, mut shannon_upper_fail) = (0u64, 0u64, 0u64, 0u64);
    let mut shannon_code_fail = 0u64;
    for k in SHANNON_LETTERS {
        for counts in product(&SHANNON_COUNTS, k) {
            sources += 1;
            work_units += 1;
            let n: u64 = counts.iter().sum();
            let lengths: Vec<usize> = counts.iter().map(|m| sh_len(n, *m) as usize).collect();
            let top = *lengths.iter().max().unwrap();
            if !feasible(top, &lengths) {
                shannon_infeasible += 1;
                continue;
            }
            let labelled: Vec<(u64, usize)> = counts.iter().copied().zip(lengths.iter().copied()).collect();
            let built = canonical_code(top, &labelled);
            let built_words: Vec<Word> = built.iter().map(|(_, w)| w.clone()).collect();
            let mut kept: Vec<(u64, usize)> = built.iter().map(|(m, w)| (*m, w.len())).collect();
            kept.sort_unstable();
            let mut want = labelled.clone();
            want.sort_unstable();
            if !is_prefix_free(&built_words) || kept != want {
                shannon_code_fail += 1;
            }
            let (left, right) = floor_sides(&counts, &lengths);
            shannon_floor_fail += u64::from(left > right);
            shannon_upper_fail += u64::from(right >= (BigUint::one() << n) * &left);
        }
    }
    if shannon_infeasible > 0 || shannon_floor_fail > 0 || shannon_upper_fail > 0 || shannon_code_fail > 0 {
        fail("shannon_lengths");
    }
    let (mut above_least, mut below_least) = (0u64, 0u64);
    for (counts, least) in &least_cost {
        let n: u64 = counts.iter().sum();
        let lengths: Vec<usize> = counts.iter().map(|m| sh_len(n, *m) as usize).collect();
        let c = cost(counts, &lengths);
        above_least += u64::from(c > *least);
        below_least += u64::from(c < *least);
    }
    if below_least > 0 {
        fail("shannon_cost_below_class_minimum");
    }

    // 6. Fixtures.
    let shl = |total: u64, ms: &[u64]| -> Vec<usize> { ms.iter().map(|m| sh_len(total, *m) as usize).collect() };
    let dyadic = shl(4, &[2, 1, 1]);
    let three_one = shl(4, &[3, 1]);
    let eight = shl(8, &[1; 8]);
    let dyadic_labelled: Vec<(u64, usize)> = [2u64, 1, 1].iter().copied().zip(dyadic.iter().copied()).collect();
    let dyadic_code = canonical_code(*dyadic.iter().max().unwrap(), &dyadic_labelled);
    let zero_search = shannon_search_with_fuel(4, 0);
    let fixtures: Vec<(&str, J)> = vec![
        ("code_0_10_11_prefix_free", J::from(prefix_free(&[vec![0u8], vec![1, 0], vec![1, 1]]))),
        ("code_0_10_11_kraft_at_2", J::from(kraft(2, &[1, 2, 2]))),
        ("dyadic_sides", sides(floor_sides(&[2, 1, 1], &[1, 2, 2]))),
        ("dyadic_cost", J::from(cost(&[2, 1, 1], &[1, 2, 2]))),
        ("dyadic_self_product", big(&self_product(&[2, 1, 1]))),
        ("dyadic_shannon_lengths", ints(&dyadic)),
        ("dyadic_canonical_code", J::Arr(dyadic_code.iter().map(|(m, w)| J::Arr(vec![J::from(*m), word_j(w)])).collect())),
        ("three_one_shannon_lengths", ints(&three_one)),
        ("three_one_cost", J::from(cost(&[3, 1], &three_one))),
        ("three_one_sides", sides(floor_sides(&[3, 1], &three_one))),
        ("three_one_upper", J::from((1u64 << 4) * 4u64.pow(4))),
        ("three_one_code_0_1_cost", J::from(cost(&[3, 1], &[1, 1]))),
        ("three_one_code_0_1_sides", sides(floor_sides(&[3, 1], &[1, 1]))),
        ("lengths_1_1_2_kraft_at_2", J::from(kraft(2, &[1, 1, 2]))),
        ("lengths_1_1_2_feasible", J::from(feasible(2, &[1, 1, 2]))),
        ("code_0_1_10_prefix_free", J::from(prefix_free(&[vec![0u8], vec![1], vec![1, 0]]))),
        ("lengths_1_1_2_sides", sides(floor_sides(&[2, 1, 1], &[1, 1, 2]))),
        ("uniform_eight_lengths", ints(&eight)),
        ("uniform_eight_sides", sides(floor_sides(&[1; 8], &eight))),
        ("zero_count_search", J::from(zero_search)),
        ("zero_count_met", J::from(4 <= 0u64 << zero_search)),
    ];
    let expected_fixtures: Vec<(&str, J)> = vec![
        ("code_0_10_11_prefix_free", J::from(true)),
        ("code_0_10_11_kraft_at_2", J::from(4)),
        ("dyadic_sides", ints(&[256u64, 256])),
        ("dyadic_cost", J::from(6)),
        ("dyadic_self_product", J::from(4)),
        ("dyadic_shannon_lengths", ints(&[1u64, 2, 2])),
        (
            "dyadic_canonical_code",
            J::Arr(vec![
                J::Arr(vec![J::from(2), ints(&[0u8])]),
                J::Arr(vec![J::from(1), ints(&[1u8, 0])]),
                J::Arr(vec![J::from(1), ints(&[1u8, 1])]),
            ]),
        ),
        ("three_one_shannon_lengths", ints(&[1u64, 2])),
        ("three_one_cost", J::from(5)),
        ("three_one_sides", ints(&[256u64, 864])),
        ("three_one_upper", J::from(4096)),
        ("three_one_code_0_1_cost", J::from(4)),
        ("three_one_code_0_1_sides", ints(&[256u64, 432])),
        ("lengths_1_1_2_kraft_at_2", J::from(5)),
        ("lengths_1_1_2_feasible", J::from(false)),
        ("code_0_1_10_prefix_free", J::from(false)),
        ("lengths_1_1_2_sides", ints(&[256u64, 128])),
        ("uniform_eight_lengths", ints(&[3u64; 8])),
        ("uniform_eight_sides", ints(&[1u64 << 24, 1u64 << 24])),
        ("zero_count_search", J::from(4)),
        ("zero_count_met", J::from(false)),
    ];
    for ((name, value), (_, want)) in fixtures.iter().zip(&expected_fixtures) {
        if value != want {
            fail(&format!("fixture_{name}"));
        }
    }

    // 7. The empty word (review item 77-A): a documented convention.
    let empty_code: Vec<Word> = vec![Word::new()];
    let empty_prefix_free = prefix_free(&empty_code);
    let empty_kraft = kraft(0, &[0]);
    let (empty_left, empty_right) = floor_sides(&[1], &[0]);
    let one_two = (vec![Word::new()], vec![Word::new(), Word::new()]);
    let one_and_two_concatenate_alike = flatten(&one_two.0) == flatten(&one_two.1) && one_two.0 != one_two.1;
    let empty_collision = stream_collision(&empty_code, DECODE_SEQUENCE);
    let empty_ambiguous = empty_collision.is_some();
    let (mut empty_word_codes, mut empty_word_codes_ambiguous) = (0u64, 0u64);
    let mut without_empty_ambiguous = 0u64;
    for level in CODE_LEVELS {
        for code in &codes[&level] {
            if code.contains(&Word::new()) {
                empty_word_codes += 1;
                empty_word_codes_ambiguous += u64::from(stream_collision(code, DECODE_SEQUENCE).is_some());
            } else if !code.is_empty() {
                without_empty_ambiguous += u64::from(stream_collision(code, DECODE_SEQUENCE).is_some());
            }
        }
    }
    let boundary_ok = empty_prefix_free
        && empty_kraft == 1
        && empty_left == BigUint::one()
        && empty_right == BigUint::one()
        && one_and_two_concatenate_alike
        && empty_ambiguous
        && empty_word_codes == CODE_LEVELS.len() as u64
        && empty_word_codes_ambiguous == empty_word_codes
        && without_empty_ambiguous == 0;
    if !boundary_ok {
        fail("empty_word_boundary");
    }
    let collision_j = match &empty_collision {
        Some((a, b)) => J::Arr(vec![
            J::Arr(a.iter().map(word_j).collect()),
            J::Arr(b.iter().map(word_j).collect()),
        ]),
        None => J::Null,
    };
    let empty_word_boundary = obj(vec![
        (
            "convention",
            J::from(
                "PrefixFree admits the singleton code [[]]; Kraft and the single-shot bound hold for it, \
                 but stream decoding is ambiguous, so unique parsing of sequences of any length needs [] not in C \
                 (prefix_decode_unique carries hnil : [] \u{2209} C)",
            ),
        ),
        ("review_item", J::from("77-A")),
        ("empty_code_prefix_free", J::from(empty_prefix_free)),
        ("empty_code_kraft_at_0", J::from(empty_kraft)),
        ("empty_code_kraft_bound_at_0", J::from(1u64)),
        ("single_symbol_sides", J::Arr(vec![big(&empty_left), big(&empty_right)])),
        ("single_symbol_equality", J::from(empty_left == empty_right)),
        ("one_and_two_empty_codewords_concatenate_alike", J::from(one_and_two_concatenate_alike)),
        ("empty_code_first_collision", collision_j),
        ("enumerated_codes_with_the_empty_word", J::from(empty_word_codes)),
        ("enumerated_codes_with_the_empty_word_ambiguous", J::from(empty_word_codes_ambiguous)),
        ("codes_without_the_empty_word_ambiguous", J::from(without_empty_ambiguous)),
        ("sequence_bound", J::from(DECODE_SEQUENCE)),
    ]);

    let refused = |b: bool| J::from(if b { "REFUSED" } else { "NOT REFUSED" });
    let negatives = vec![
        ("a_prefix_free_code_has_kraft_above_bound", refused(above == 0)),
        ("an_infeasible_multiset_is_the_lengths_of_a_prefix_free_code", refused(infeasible_with_code == 0)),
        ("the_floor_holds_for_every_length_vector", refused(infeasible_floor_fails > 0)),
        ("shannon_lengths_always_have_the_least_cost", refused(above_least > 0)),
        ("the_upper_bound_is_not_strict_somewhere", refused(shannon_upper_fail == 0)),
        ("code_0_01_10_decodes_uniquely", refused(bad_collides)),
        ("a_word_may_be_listed_twice", refused(duplicates_refused == all_words.len())),
        ("the_empty_word_code_decodes_streams_uniquely", refused(empty_ambiguous)),
    ];
    let all_refused = negatives.iter().all(|(_, v)| *v == J::from("REFUSED"));
    let ok = failures.is_empty() && all_refused;
    obj(vec![
        ("work_units", J::from(work_units)),
        ("prefix_free_codes_by_level", obj(code_counts)),
        ("prefix_free_codes_with_kraft_above_bound", J::from(above)),
        ("prefix_free_codes_with_kraft_equal_to_bound", obj(kraft_equal)),
        ("words_refused_when_listed_twice", J::from(duplicates_refused)),
        ("feasible_length_multisets_by_level", obj(feasible_by_level)),
        ("infeasible_multisets_that_are_code_lengths", J::from(infeasible_with_code)),
        ("feasible_multisets_that_are_no_code_lengths", J::from(feasible_without_code)),
        ("canonical_code_cases", J::from(canon_cases)),
        ("canonical_code_failures", J::from(canon_failures)),
        ("codes_decoded", J::from(decode_codes)),
        ("decoding_collisions", J::from(decode_collisions)),
        ("non_prefix_free_code_has_a_collision", J::from(bad_collides)),
        ("floor_cases_feasible", J::from(floor_cases)),
        ("floor_failures_feasible", J::from(floor_failures)),
        ("floor_equalities", J::from(equalities)),
        ("floor_fails_on_infeasible_lengths", J::from(infeasible_floor_fails)),
        ("floor_holds_on_infeasible_lengths", J::from(infeasible_floor_holds)),
        ("floor_cases_on_codes", J::from(code_floor_cases)),
        ("floor_failures_on_codes", J::from(code_floor_failures)),
        ("shannon_table_cases", J::from(table_cases)),
        ("shannon_table_failures", J::from(table_failures)),
        ("shannon_sources", J::from(sources)),
        ("shannon_lengths_infeasible", J::from(shannon_infeasible)),
        ("shannon_floor_failures", J::from(shannon_floor_fail)),
        ("shannon_upper_bound_not_strict", J::from(shannon_upper_fail)),
        ("shannon_canonical_code_failures", J::from(shannon_code_fail)),
        ("sources_compared_with_least_cost", J::from(least_cost.len())),
        ("sources_where_shannon_cost_exceeds_least_cost", J::from(above_least)),
        ("fixtures", obj(fixtures)),
        ("empty_word_boundary", empty_word_boundary),
        ("negative_cases", obj(negatives)),
        ("failures", obj(failures.into_iter().map(|(k, v)| (k, J::from(v))).collect())),
        ("verdict", J::from(if ok { "PASS" } else { "FAIL" })),
    ])
}

/// `check_source_coding [--report PATH]`: prints the report (indent 2, sorted keys) and writes
/// it to PATH when given. Exit codes: 0 PASS, 1 FAIL or the report cannot be written, 2 usage
/// error.
pub fn main(args: &[String]) -> i32 {
    let report_path = match args {
        [] => None,
        [flag, path] if flag == "--report" => Some(path.clone()),
        [flag] if flag.starts_with("--report=") => Some(flag["--report=".len()..].to_string()),
        _ => {
            eprintln!("usage: check_source_coding [--report REPORT]");
            return 2;
        }
    };
    let report = run();
    let text = report.dumps(Style::SORTED_INDENT2);
    if let Some(path) = report_path {
        if let Err(e) = std::fs::write(&path, format!("{text}\n")) {
            eprintln!("check_source_coding: {path}: {e}");
            return 1;
        }
    }
    println!("{text}");
    i32::from(report.get("verdict") != Some(&J::from("PASS")))
}
