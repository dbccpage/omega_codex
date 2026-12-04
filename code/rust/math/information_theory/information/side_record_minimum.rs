//! DER-209. Side-record minimum: `b` side bits recover the profile iff every fibre holds
//! at most `2^b` profiles; code-count minimum.
//!
//! Lean module mirrored: `SideRecordMinimum` (`fm/lean/Math/InformationTheory/SideRecordMinimum.lean`): `undup`,
//! `fibreVals`, `mult`, `maxMult`, `SideRecovers`, `side_record_lower_bound`, `sideIndex`,
//! `tableDecoder`, `side_record_attained`, `side_record_iff`, `clog2`, `clog2_le_iff`,
//! `minSideBits`, `side_record_min`, `below_min_fails`, `codeCount`, `code_count_minimum`,
//! `cube_maxMult`, `cube_minSideBits`, `cube_two_bits`, `cube_one_bit_fails`,
//! `cube_sum_zero_bits`, `cube_fibre_not_total`, `constant_encoding_undercounts`,
//! `demo002_query_decoded`, `demo002_identity_not_decodable`,
//! `demo002_added_query_not_decodable`, `exhaustive_216`.
//!
//! Legacy source: new, no legacy Rust source. The Lean module is a core-only
//! reconstruction of CW@15df75f8c153e30a7f5902447fef7e310ed10b2d
//! `papers/002_institutions_that_can_know` (per the DAG entry); that tree is not among the
//! legacy Rust references and nothing is ported from it.
//!
//! Minimum (task, comparison class, cost measure). Task: recover the profile `s x` of
//! every listed `x` from the coarse report `C x` plus a side record. Comparison class:
//! side records `side x < 2^b` read by any decoder `d (C x) (side x)`. Cost measure: the
//! number `b` of side bits. The minimum is `clog2 (maxMult)`: the ceiling log of the
//! largest number of distinct profiles in one fibre of `C`.
//!
//! A mechanised mirror on finite instances, not a proof.

/// Lean `undup`: drop earlier duplicates, keeping the last occurrence of each value.
pub fn undup<T: PartialEq + Clone>(l: &[T]) -> Vec<T> {
    let mut out: Vec<T> = Vec::new();
    for a in l.iter().rev() {
        if !out.contains(a) {
            out.insert(0, a.clone());
        }
    }
    out
}

/// Lean `fibreVals X C s y`: the distinct profiles over the fibre `C = y`.
pub fn fibre_vals<A, B: PartialEq, G: PartialEq + Clone>(
    xs: &[A],
    c: &dyn Fn(&A) -> B,
    s: &dyn Fn(&A) -> G,
    y: &B,
) -> Vec<G> {
    let l: Vec<G> = xs.iter().filter(|x| c(x) == *y).map(s).collect();
    undup(&l)
}

/// Lean `maxMult X C s`: the largest fibre multiplicity over the listed points.
pub fn max_mult<A, B: PartialEq, G: PartialEq + Clone>(
    xs: &[A],
    c: &dyn Fn(&A) -> B,
    s: &dyn Fn(&A) -> G,
) -> usize {
    xs.iter().map(|x| fibre_vals(xs, c, s, &c(x)).len()).max().unwrap_or(0)
}

/// Lean `clog2 m`: the least `b` with `m <= 2^b`.
pub fn clog2(m: usize) -> u32 {
    let mut b = 0u32;
    while (1usize << b) < m {
        b += 1;
    }
    b
}

/// Lean `minSideBits X C s = clog2 (maxMult X C s)`.
pub fn min_side_bits<A, B: PartialEq, G: PartialEq + Clone>(
    xs: &[A],
    c: &dyn Fn(&A) -> B,
    s: &dyn Fn(&A) -> G,
) -> u32 {
    clog2(max_mult(xs, c, s))
}

/// Lean `sideIndex X C s x`: position of `s x` among the distinct profiles of its fibre.
pub fn side_index<A, B: PartialEq, G: PartialEq + Clone>(
    xs: &[A],
    c: &dyn Fn(&A) -> B,
    s: &dyn Fn(&A) -> G,
    x: &A,
) -> usize {
    let v = fibre_vals(xs, c, s, &c(x));
    let sx = s(x);
    v.iter().position(|g| *g == sx).unwrap_or(0)
}

/// Lean `tableDecoder X C s y c`.
pub fn table_decoder<A, B: PartialEq, G: PartialEq + Clone>(
    xs: &[A],
    c: &dyn Fn(&A) -> B,
    s: &dyn Fn(&A) -> G,
    y: &B,
    code: usize,
) -> Option<G> {
    fibre_vals(xs, c, s, y).get(code).cloned()
}

/// Lean `SideRecovers X C s b side`, decided: the side values are below `2^b` and some
/// decoder exists, i.e. `(C x, side x)` determines `s x` on the list.
pub fn side_recovers<A, B: PartialEq, G: PartialEq>(
    xs: &[A],
    c: &dyn Fn(&A) -> B,
    s: &dyn Fn(&A) -> G,
    b: u32,
    side: &dyn Fn(&A) -> usize,
) -> bool {
    xs.iter().all(|x| side(x) < (1usize << b))
        && xs.iter().all(|x1| {
            xs.iter().all(|x2| !(c(x1) == c(x2) && side(x1) == side(x2)) || s(x1) == s(x2))
        })
}

/// Exhaustive decision of `exists side, SideRecovers X C s b side` over every assignment
/// of side values below `2^b` to the listed points (small lists only).
pub fn exists_side_brute<A, B: PartialEq, G: PartialEq>(
    xs: &[A],
    c: &dyn Fn(&A) -> B,
    s: &dyn Fn(&A) -> G,
    b: u32,
) -> bool {
    let k = 1usize << b;
    let total = k.checked_pow(xs.len() as u32).expect("search space too large");
    (0..total).any(|code| {
        let sides: Vec<usize> = (0..xs.len())
            .scan(code, |cur, _| {
                let d = *cur % k;
                *cur /= k;
                Some(d)
            })
            .collect();
        (0..xs.len()).all(|i| {
            (0..xs.len())
                .all(|j| !(c(&xs[i]) == c(&xs[j]) && sides[i] == sides[j]) || s(&xs[i]) == s(&xs[j]))
        })
    })
}

/// Lean `codeCount X f`: the number of distinct values of `f` on the list.
pub fn code_count<A, D: PartialEq + Clone>(xs: &[A], f: &dyn Fn(&A) -> D) -> usize {
    let l: Vec<D> = xs.iter().map(f).collect();
    undup(&l).len()
}

/// Does a decoder `dec` with `dec (e x) = q x` on the list exist (fibre-constancy of `q`
/// along `e`).
pub fn decodable<A, Z: PartialEq, G: PartialEq>(
    xs: &[A],
    e: &dyn Fn(&A) -> Z,
    q: &dyn Fn(&A) -> G,
) -> bool {
    xs.iter().all(|x1| xs.iter().all(|x2| e(x1) != e(x2) || q(x1) == q(x2)))
}

/// Lean `cube`: the eight Bool triples.
pub fn cube() -> Vec<Vec<bool>> {
    (0..8u8).map(|v| (0..3).map(|i| (v >> (2 - i)) & 1 == 1).collect()).collect()
}

/// Lean `ones`: the number of `true` entries.
pub fn ones(l: &Vec<bool>) -> usize {
    l.iter().filter(|b| **b).count()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ident(l: &Vec<bool>) -> Vec<bool> {
        l.clone()
    }

    #[test]
    fn undup_keeps_last() {
        assert_eq!(undup(&[1, 2, 1, 3, 2]), vec![1, 3, 2]);
        // cover_needs_ND: [0, 0] has length 2 although one code covers it.
        assert_eq!(undup(&[0, 0]).len(), 1);
    }

    #[test]
    fn clog2_le_iff() {
        for m in 0..200usize {
            for b in 0..9u32 {
                assert_eq!(clog2(m) <= b, m <= (1 << b));
            }
        }
    }

    #[test]
    fn cube_fixtures() {
        let x = cube();
        // cube_maxMult, cube_minSideBits.
        assert_eq!(max_mult(&x, &ones, &ident), 3);
        assert_eq!(min_side_bits(&x, &ones, &ident), 2);
        // cube_two_bits via the attaining side record (side_record_attained).
        let side = |p: &Vec<bool>| side_index(&x, &ones, &ident, p);
        assert!(side_recovers(&x, &ones, &ident, 2, &side));
        for p in &x {
            assert_eq!(table_decoder(&x, &ones, &ident, &ones(p), side(p)), Some(p.clone()));
        }
        // cube_one_bit_fails (below_min_fails): no assignment of one side bit recovers.
        assert!(!exists_side_brute(&x, &ones, &ident, 1));
        assert!(exists_side_brute(&x, &ones, &ident, 2));
        // cube_sum_zero_bits: the profile `ones` itself needs no side bits.
        assert!(side_recovers(&x, &ones, &ones, 0, &|_| 0));
        assert_eq!(min_side_bits(&x, &ones, &ones), 0);
        // cube_fibre_not_total: 8 profiles in all, 8 > 2^2, yet 2 side bits recover.
        assert_eq!(code_count(&x, &ident), 8);
        // cube_unbounded_side_recovers: some index is not below 2^1.
        assert!(x.iter().any(|p| side(p) >= 2));
    }

    #[test]
    fn side_record_iff_small() {
        // side_record_iff / side_record_min on every C : 3 -> 2 and s : 3 -> 3
        // (the 216 cases of exhaustive_216), against exhaustive search over side records.
        let pts = [0usize, 1, 2];
        let mut cases = 0;
        for cc in 0..8usize {
            for qq in 0..27usize {
                let c = |i: &usize| (cc >> *i) & 1;
                let q = |i: &usize| (qq / 3usize.pow(*i as u32)) % 3;
                let min = min_side_bits(&pts, &c, &q);
                let brute = (0..=2u32).find(|b| exists_side_brute(&pts, &c, &q, *b)).unwrap();
                assert_eq!(min, brute);
                for b in 0..=2u32 {
                    assert_eq!(exists_side_brute(&pts, &c, &q, b), max_mult(&pts, &c, &q) <= 1 << b);
                }
                cases += 1;
            }
        }
        assert_eq!(cases, 216);
    }

    #[test]
    fn code_count_fixtures() {
        let x = cube();
        // constant_encoding_undercounts.
        assert_eq!(code_count(&x, &|_| ()), 1);
        assert_eq!(code_count(&x, &ones), 4);
        assert!(!decodable(&x, &|_| (), &ones));
        // demo002 fixtures.
        let pts = [0usize, 1, 2];
        let demo_e = |x: &usize| if *x == 2 { 1usize } else { 0 };
        let demo_q = demo_e;
        let demo_a = |x: &usize| *x == 0;
        assert!(pts.iter().all(|p| demo_e(p) == demo_q(p)));
        assert_eq!(code_count(&pts, &demo_q), 2);
        assert_eq!(code_count(&pts, &demo_e), 2);
        assert!(!decodable(&pts, &demo_e, &|x: &usize| *x));
        assert!(!decodable(&pts, &demo_e, &demo_a));
    }

    #[test]
    fn code_count_minimum_small() {
        // code_count_minimum on every Q, e : 3 -> 3: a decodable encoding has at least
        // codeCount Q codes, and Q itself attains it.
        let pts = [0usize, 1, 2];
        for qq in 0..27usize {
            let q = |i: &usize| (qq / 3usize.pow(*i as u32)) % 3;
            assert!(decodable(&pts, &q, &q));
            for ee in 0..27usize {
                let e = |i: &usize| (ee / 3usize.pow(*i as u32)) % 3;
                if decodable(&pts, &e, &q) {
                    assert!(code_count(&pts, &q) <= code_count(&pts, &e));
                }
            }
        }
    }
}
