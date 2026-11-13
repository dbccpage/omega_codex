//! DER-219, DER-153. Report-only decoders on a finite history set: the minimax error is
//! half the maximal fibre width (attained by the midpoint); the greatest sound report-only
//! acceptor, the verdict ceiling and the k-pair error floor.
//!
//! Lean modules mirrored:
//! * `WitnessedDifference.DecoderMinimax` (DER-219): `lowOf`, `highOf`, `fibVals`,
//!   `fibreWidth`, `maxWidth`, `mid`, `worst`, `ReportOnlyOn`, `scaled_floor`,
//!   `decoder_floor`, `midpoint_worst`, `decoder_minimax`, `legacy_same_fixture`,
//!   `legacy_distinct_fixture`, `off_midpoint_worse`, `reportOnly_needed`,
//!   `history_set_needed`, `threshold_needs_nonempty`.
//! * `WitnessedDifference.FiberMinimaxAcceptor` (DER-153): `WholeFiber`, `Sound`,
//!   `sound_iff_le_wholeFiber`, `pointwise_correct_strictly_larger`, `ReportOnly`,
//!   `verdict_ceiling`, `Hit`, `hitCount`, `AllColliding`, `Disj`, `hitCount_eq_length`,
//!   `distinct_error_states`, `shared_state_countermodel`, `midpoint_floor_fixture`,
//!   `refinement_strictly_helps`, `addObs`, `spread`, `TraceCollision`,
//!   `trace_collision_not_downward`.
//!
//! Legacy source: new, no legacy Rust source ported. The Lean modules reconstruct
//! CW@15df75f8c153e30a7f5902447fef7e310ed10b2d (and, for DER-153,
//! `lean4/LggrVII.lean` at 0b026fac77076df047bcc77f2dfd6533d9e91f11). The legacy Rust
//! `theory_of_finite_quantum_mechanics/code/rust/src/wdp/observation_cost.rs`
//! (e45ed2e133920aa3790af8c5e072ee9829898490) solves a different minimax (an LP over
//! instruments with rational certificates) and is not the source of this kernel.
//!
//! Minimum, DER-219 (task, comparison class, cost measure). Task: estimate `f x` for
//! every history `x` in the listed set. Comparison class: decoders that see only the
//! report `p x` (`ev x = D (p x)`). Cost measure: worst error on the list, scaled by 2
//! to stay in the integers: `max |2 f x - ev x|`. The minimum is `maxWidth`, the largest
//! spread of `f` over one fibre of `p`, attained by `D = lo + hi`.
//!
//! Floor, DER-153 (task, comparison class, cost measure). Task: return `q x` on every
//! state. Comparison class: evaluators that factor through the report `p`. Cost
//! measure: the number of distinct states answered wrongly. With `k` pairwise disjoint
//! colliding pairs (`p` equal, `q` different) at least `k` states are wrong.
//!
//! A mechanised mirror on finite instances, not a proof.

/// Lean `fibVals p f hs a`.
pub fn fib_vals(p: &dyn Fn(usize) -> usize, f: &dyn Fn(usize) -> i64, hs: &[usize], a: usize) -> Vec<i64> {
    hs.iter().filter(|&&x| p(x) == a).map(|&x| f(x)).collect()
}

/// Lean `lo` and `hi`: least and greatest value on the fibre (0 on an empty fibre).
pub fn lo_hi(p: &dyn Fn(usize) -> usize, f: &dyn Fn(usize) -> i64, hs: &[usize], a: usize) -> (i64, i64) {
    let v = fib_vals(p, f, hs, a);
    (v.iter().copied().min().unwrap_or(0), v.iter().copied().max().unwrap_or(0))
}

/// Lean `maxWidth p f hs`: the largest fibre width over the listed histories.
pub fn max_width(p: &dyn Fn(usize) -> usize, f: &dyn Fn(usize) -> i64, hs: &[usize]) -> i64 {
    hs.iter()
        .map(|&x| {
            let (l, h) = lo_hi(p, f, hs, p(x));
            h - l
        })
        .max()
        .unwrap_or(0)
        .max(0)
}

/// Lean `mid p f hs a = lo + hi`: twice the midpoint of the fibre.
pub fn mid(p: &dyn Fn(usize) -> usize, f: &dyn Fn(usize) -> i64, hs: &[usize], a: usize) -> i64 {
    let (l, h) = lo_hi(p, f, hs, a);
    l + h
}

/// Lean `worst k f ev hs = max |k f x - ev x|` (0 on the empty list).
pub fn worst(k: i64, f: &dyn Fn(usize) -> i64, ev: &dyn Fn(usize) -> i64, hs: &[usize]) -> i64 {
    hs.iter().map(|&x| (k * f(x) - ev(x)).abs()).max().unwrap_or(0)
}

/// Lean `ReportOnlyOn p hs ev`.
pub fn report_only_on(p: &dyn Fn(usize) -> usize, hs: &[usize], ev: &dyn Fn(usize) -> i64) -> bool {
    hs.iter().all(|&x| hs.iter().all(|&y| p(x) != p(y) || ev(x) == ev(y)))
}

/// Lean `WholeFiber p Corr y` on the states `0..n`: every state reporting `y` is correct.
pub fn whole_fiber(n: usize, p: &dyn Fn(usize) -> usize, corr: &dyn Fn(usize) -> bool, y: usize) -> bool {
    (0..n).all(|x| p(x) != y || corr(x))
}

/// Lean `Sound p Corr S` on the states `0..n`.
pub fn sound(n: usize, p: &dyn Fn(usize) -> usize, corr: &dyn Fn(usize) -> bool, s: &dyn Fn(usize) -> bool) -> bool {
    (0..n).all(|x| !s(p(x)) || corr(x))
}

/// Lean `hitCount q ev ps`: the pairs with an error at one of their two states.
pub fn hit_count(q: &dyn Fn(usize) -> usize, ev: &dyn Fn(usize) -> usize, ps: &[(usize, usize)]) -> usize {
    ps.iter().filter(|&&(a, b)| ev(a) != q(a) || ev(b) != q(b)).count()
}

/// Lean `AllColliding p q ps`.
pub fn all_colliding(p: &dyn Fn(usize) -> usize, q: &dyn Fn(usize) -> usize, ps: &[(usize, usize)]) -> bool {
    ps.iter().all(|&(a, b)| p(a) == p(b) && q(a) != q(b))
}

/// Lean `ps.Pairwise Disj`.
pub fn pairwise_disjoint(ps: &[(usize, usize)]) -> bool {
    (0..ps.len()).all(|i| {
        (0..i).all(|j| {
            let (a, b) = (ps[i], ps[j]);
            a.0 != b.0 && a.0 != b.1 && a.1 != b.0 && a.1 != b.1
        })
    })
}

/// The number of states of `0..n` where `ev` differs from `q`.
pub fn error_states(n: usize, q: &dyn Fn(usize) -> usize, ev: &dyn Fn(usize) -> usize) -> usize {
    (0..n).filter(|&x| ev(x) != q(x)).count()
}

/// Lean `addObs`: widen the running `(min, max)` box by one observation.
pub fn add_obs(b: (i64, i64), t: i64) -> (i64, i64) {
    (b.0.min(t), b.1.max(t))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn leg_f(n: usize) -> i64 {
        if n == 0 { 112 } else { 143 }
    }
    fn same_p(_: usize) -> usize {
        0
    }
    fn distinct_p(n: usize) -> usize {
        n
    }

    #[test]
    fn legacy_fixtures() {
        // legacy_same_fixture, legacy_distinct_fixture, off_midpoint_worse.
        let hs = [0usize, 1];
        assert_eq!(max_width(&same_p, &leg_f, &hs), 31);
        assert_eq!(mid(&same_p, &leg_f, &hs, 0), 255);
        assert_eq!(worst(2, &leg_f, &|x| mid(&same_p, &leg_f, &hs, same_p(x)), &hs), 31);
        assert_eq!(max_width(&distinct_p, &leg_f, &hs), 0);
        assert_eq!(worst(2, &leg_f, &|x| mid(&distinct_p, &leg_f, &hs, distinct_p(x)), &hs), 0);
        assert_eq!(worst(2, &leg_f, &|_| 224, &hs), 62);
    }

    #[test]
    fn hypotheses_needed() {
        // reportOnly_needed, history_set_needed, threshold_needs_nonempty, maxWidth_nil.
        let hs = [0usize, 1];
        let cheat = |x: usize| 2 * leg_f(x);
        assert_eq!(worst(2, &leg_f, &cheat, &hs), 0);
        assert!(!report_only_on(&same_p, &hs, &cheat));
        let one = [0usize];
        assert_eq!(max_width(&same_p, &leg_f, &one), 0);
        assert_eq!((2 * leg_f(0) - mid(&same_p, &leg_f, &one, 0)).abs(), 0);
        assert_eq!((2 * leg_f(1) - mid(&same_p, &leg_f, &one, 0)).abs(), 62);
        assert_eq!(max_width(&same_p, &leg_f, &[]), 0);
        assert!(!(max_width(&same_p, &leg_f, &[]) <= -1));
    }

    #[test]
    fn decoder_minimax_exhaustive() {
        // decoder_minimax on every p : 4 -> 2 and f : 4 -> {0, 1, 2, 3}: the midpoint
        // decoder has worst error maxWidth (midpoint_worst), and no decoder D : 2 -> -1..=7
        // does better (decoder_floor at k = 2).
        let hs = [0usize, 1, 2, 3];
        for pc in 0..16usize {
            let p = |x: usize| (pc >> x) & 1;
            for fc in 0..256usize {
                let f = |x: usize| ((fc >> (2 * x)) & 3) as i64;
                let w = max_width(&p, &f, &hs);
                let m = |x: usize| mid(&p, &f, &hs, p(x));
                assert!(report_only_on(&p, &hs, &m));
                assert_eq!(worst(2, &f, &m, &hs), w);
                let best = (-1i64..=7)
                    .flat_map(|d0| (-1i64..=7).map(move |d1| (d0, d1)))
                    .map(|(d0, d1)| worst(2, &f, &|x| if p(x) == 0 { d0 } else { d1 }, &hs))
                    .min()
                    .unwrap();
                assert_eq!(best, w);
            }
        }
    }

    #[test]
    fn scaled_floor_grid() {
        // scaled_floor: k * maxWidth <= 2 * worst k for report-only evaluators, k in 0..=3.
        let hs = [0usize, 1, 2];
        let p = |x: usize| usize::from(x == 2);
        for fc in 0..27usize {
            let f = |x: usize| (fc / 3usize.pow(x as u32) % 3) as i64;
            for k in 0i64..=3 {
                for d0 in -2i64..=8 {
                    for d1 in -2i64..=8 {
                        let ev = |x: usize| if p(x) == 0 { d0 } else { d1 };
                        assert!(k * max_width(&p, &f, &hs) <= 2 * worst(k, &f, &ev, &hs));
                    }
                }
            }
        }
    }

    #[test]
    fn greatest_sound_acceptor() {
        // sound_iff_le_wholeFiber on every p : 4 -> 2, Corr : 4 -> Bool, S : 2 -> Bool;
        // pointwise_correct_strictly_larger (Bool states, one report, Corr b = b).
        for pc in 0..16usize {
            let p = |x: usize| (pc >> x) & 1;
            for cc in 0..16usize {
                let corr = |x: usize| (cc >> x) & 1 == 1;
                assert!(sound(4, &p, &corr, &|y| whole_fiber(4, &p, &corr, y)));
                for sc in 0..4usize {
                    let s = |y: usize| (sc >> y) & 1 == 1;
                    // Sound S iff S implies WholeFiber on the reports that occur
                    let below = (0..4).all(|x| !s(p(x)) || whole_fiber(4, &p, &corr, p(x)));
                    assert_eq!(sound(4, &p, &corr, &s), below);
                }
            }
        }
        let p1 = |_: usize| 0usize;
        let corr1 = |b: usize| b == 1;
        assert!(corr1(1));
        assert!(!whole_fiber(2, &p1, &corr1, 0));
        for sc in 0..2usize {
            let s = |y: usize| y == 0 && sc == 1;
            if sound(2, &p1, &corr1, &s) {
                assert!(!s(p1(1)));
            }
        }
    }

    #[test]
    fn k_pair_floor() {
        // hitCount_eq_length and distinct_error_states: states 0..6 with report x / 2 and
        // query x % 2, so (0,1), (2,3), (4,5) are disjoint colliding pairs. Every evaluator
        // factoring through the report (E : 3 -> 2) hits all 3 pairs and errs on >= 3 states.
        let p = |x: usize| x / 2;
        let q = |x: usize| x % 2;
        let ps = [(0usize, 1usize), (2, 3), (4, 5)];
        assert!(all_colliding(&p, &q, &ps) && pairwise_disjoint(&ps));
        for ec in 0..8usize {
            let ev = |x: usize| (ec >> p(x)) & 1;
            assert_eq!(hit_count(&q, &ev, &ps), ps.len());
            assert!(error_states(6, &q, &ev) >= ps.len());
        }
    }

    #[test]
    fn shared_state_countermodel() {
        // shared_state_countermodel: pairs (0,1), (1,2) collide and are both hit, they are
        // not disjoint, and only one state (1) is in error.
        let p = |_: usize| 0usize;
        let q = |n: usize| usize::from(n == 1);
        let ev = |_: usize| 0usize;
        let ps = [(0usize, 1usize), (1, 2)];
        assert!(all_colliding(&p, &q, &ps));
        assert_eq!(hit_count(&q, &ev, &ps), 2);
        assert!(!pairwise_disjoint(&ps));
        assert_eq!(error_states(3, &q, &ev), 1);
        // trace_collision_not_downward: the collision of [0, 1] is absent from [0].
        let collides = |t: &[usize]| t.iter().any(|&x| t.iter().any(|&y| p(x) == p(y) && q(x) != q(y)));
        assert!(collides(&[0, 1]) && !collides(&[0]));
    }

    #[test]
    fn midpoint_and_refinement_fixtures() {
        // midpoint_floor_fixture; refinement_strictly_helps; addObs_spread_mono.
        assert_eq!(((2 * 0 - (0 + 3)) as i64).abs(), 3);
        assert_eq!(((2 * 3 - (0 + 3)) as i64).abs(), 3);
        assert_eq!(((2 * 3 - 0) as i64).abs(), 6);
        let val = |b: bool| if b { 2i64 } else { 0 };
        for d in -10i64..=10 {
            assert!((2 * val(true) - d).abs().max((2 * val(false) - d).abs()) >= 2);
        }
        let mut b = (5i64, 5i64);
        for t in [3i64, 9, 4, -1] {
            let nb = add_obs(b, t);
            assert!(nb.1 - nb.0 >= b.1 - b.0 && nb.0 <= t && t <= nb.1);
            b = nb;
        }
        assert_eq!(b, (-1, 9));
    }
}
