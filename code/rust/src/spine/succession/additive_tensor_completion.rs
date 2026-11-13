//! DER-60 (WDP-ADDITIVE-TENSOR-COMPLETION-AND-GROTHENDIECK-FACTORIZATION) and
//! TFQ-0648 (PGW-WDP-SC01-ADDITIVE-TENSOR).
//!
//! Lean module mirrored on finite instances:
//! `lean4/WitnessedDifference/AdditiveTensorCompletion.lean` (`CommMonoid.interchange`,
//! `evalList_append`, `alternativeEq_*`, `alternative_add_*`, `alternativeLift_zero/unit/add`,
//! `signedEq_*`, `evalSigned_add_pair`, `evalSigned_neg_pair`, `signed_*` group laws,
//! `alternativeToSigned_zero/unit/add`, `signed_is_difference`, `signedLift_zero/unit/add/neg`,
//! `signedLift_positive_list`, `tensor_unit_unit`, `tensor_zero/add/neg_left/right`,
//! `extendBinary_unit_unit`, `extendBinary_add_left/right`, `tensorFactor_right_generator`,
//! `tensorFactor_factors`).
//!
//! Legacy source: new, no legacy source. (anomalon@cdbd787a
//! `omega_engine/crates_rs/omega_category_theory/src/grothendieck_construction.rs` is the
//! fibred-category construction of the same name, a different object; not used.)
//!
//! Carrier used here, and how it differs from the Lean: the Lean builds `Alternative X` and
//! `Signed X` as quotients of lists by agreement under every evaluation. For a finite
//! generator set `X = 0..k` this kernel uses the count-vector normal form: a list is
//! represented by how often each generator occurs, a signed pair by the difference of the
//! two count vectors. That the normal form decides the Lean relations is not a Lean theorem
//! of this module; the tests check the direction that is used (equal normal forms evaluate
//! equally in several finite commutative monoids and cyclic groups, on literal lists) and
//! exhibit the separating evaluation for the other direction. The uniqueness clauses
//! (`alternativeLift_unique`, `signedHom_eq_lift`, `grothendieck_extension`,
//! `tensorFactor_unique`) quantify over all homomorphisms and are not enumerated here.
//! A mirror, not a proof.

/// A finite commutative monoid given by its addition table on `0..n`, with `zero`.
#[derive(Clone, Debug)]
pub struct FinMonoid {
    pub zero: usize,
    pub add: Vec<Vec<usize>>,
}

impl FinMonoid {
    /// The cyclic group `Z/m` as a monoid.
    pub fn cyclic(m: usize) -> Self {
        FinMonoid { zero: 0, add: (0..m).map(|a| (0..m).map(|b| (a + b) % m).collect()).collect() }
    }

    /// `(0..n, max, 0)`: a commutative monoid that is not cancellative for `n > 1`.
    pub fn max(n: usize) -> Self {
        FinMonoid { zero: 0, add: (0..n).map(|a| (0..n).map(|b| a.max(b)).collect()).collect() }
    }

    /// Checks the four `CommMonoid` laws on the table.
    pub fn laws_hold(&self) -> bool {
        let n = self.add.len();
        (0..n).all(|x| self.add[self.zero][x] == x && self.add[x][self.zero] == x)
            && (0..n).all(|x| (0..n).all(|y| self.add[x][y] == self.add[y][x]))
            && (0..n).all(|x| {
                (0..n).all(|y| (0..n).all(|z| self.add[self.add[x][y]][z] == self.add[x][self.add[y][z]]))
            })
    }

    /// `evalList M f`, folding the literal list from the right as the Lean does.
    pub fn eval_list(&self, f: &[usize], xs: &[usize]) -> usize {
        xs.iter().rev().fold(self.zero, |acc, &x| self.add[f[x]][acc])
    }
}

/// Count-vector normal form of a list over generators `0..k` (the class in `Alternative X`).
pub fn alternative_mk(k: usize, xs: &[usize]) -> Vec<u64> {
    let mut c = vec![0u64; k];
    for &x in xs {
        c[x] += 1;
    }
    c
}

/// `alternativeAdd` on normal forms.
pub fn alternative_add(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(x, y)| x + y).collect()
}

/// An element of `Signed X` in normal form: one integer per generator.
pub type Signed = Vec<i64>;

/// `signedMk (pos, neg)` on literal lists.
pub fn signed_mk(k: usize, pos: &[usize], neg: &[usize]) -> Signed {
    let (p, n) = (alternative_mk(k, pos), alternative_mk(k, neg));
    p.iter().zip(&n).map(|(&a, &b)| a as i64 - b as i64).collect()
}

/// `signedUnit x`.
pub fn signed_unit(k: usize, x: usize) -> Signed {
    signed_mk(k, &[x], &[])
}

/// `signedAdd`.
pub fn signed_add(a: &[i64], b: &[i64]) -> Signed {
    a.iter().zip(b).map(|(x, y)| x + y).collect()
}

/// `signedNeg`.
pub fn signed_neg(a: &[i64]) -> Signed {
    a.iter().map(|x| -x).collect()
}

/// `alternativeToSigned`.
pub fn alternative_to_signed(a: &[u64]) -> Signed {
    a.iter().map(|&x| x as i64).collect()
}

/// `signedLift G f` for `G = Z/m`: the group homomorphism fixed by generator images `f`.
pub fn signed_lift_mod(m: i64, f: &[i64], a: &[i64]) -> i64 {
    a.iter().zip(f).fold(0, |acc, (&c, &v)| (acc + c * v).rem_euclid(m))
}

/// `tensor a b` in `Signed (X × Y)`, generator `(x, y)` at index `x * |Y| + y`.
pub fn tensor(a: &[i64], b: &[i64]) -> Signed {
    a.iter().flat_map(|&x| b.iter().map(move |&y| x * y)).collect()
}

/// `extendBinary operation a b`: push the tensor forward along `(x, y) ↦ operation x y`.
pub fn extend_binary(op: &dyn Fn(usize, usize) -> usize, kz: usize, a: &[i64], b: &[i64]) -> Signed {
    let mut out = vec![0i64; kz];
    for (x, &ax) in a.iter().enumerate() {
        for (y, &by) in b.iter().enumerate() {
            out[op(x, y)] += ax * by;
        }
    }
    out
}

/// A biadditive map into `Z/m` fixed by its values `w[x][y]` on pairs of generators.
pub fn biadditive_mod(m: i64, w: &[Vec<i64>], a: &[i64], b: &[i64]) -> i64 {
    let mut acc = 0i64;
    for (x, &ax) in a.iter().enumerate() {
        for (y, &by) in b.iter().enumerate() {
            acc = (acc + ax * by * w[x][y]).rem_euclid(m);
        }
    }
    acc
}

/// `tensorFactor B` applied to an element of `Signed (X × Y)`.
pub fn tensor_factor_mod(m: i64, w: &[Vec<i64>], t: &[i64]) -> i64 {
    let flat: Vec<i64> = w.iter().flatten().copied().collect();
    signed_lift_mod(m, &flat, t)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lists(k: usize, max_len: usize) -> Vec<Vec<usize>> {
        let mut out = vec![vec![]];
        let mut frontier = vec![vec![]];
        for _ in 0..max_len {
            let mut next = Vec::new();
            for l in &frontier {
                for x in 0..k {
                    let mut m: Vec<usize> = l.clone();
                    m.push(x);
                    next.push(m);
                }
            }
            out.extend(next.iter().cloned());
            frontier = next;
        }
        out
    }

    fn box2() -> Vec<Signed> {
        (-2..=2).flat_map(|a| (-2..=2).map(move |b| vec![a, b])).collect()
    }

    #[test]
    fn monoid_laws_interchange_and_eval_append() {
        for m in [FinMonoid::cyclic(1), FinMonoid::cyclic(4), FinMonoid::max(3)] {
            assert!(m.laws_hold());
            let n = m.add.len();
            for a in 0..n {
                for b in 0..n {
                    for c in 0..n {
                        for d in 0..n {
                            // CommMonoid.interchange
                            assert_eq!(m.add[m.add[a][b]][m.add[c][d]], m.add[m.add[a][c]][m.add[b][d]]);
                        }
                    }
                }
            }
            // evalList_append, over every generator assignment f : {0,1} -> M.
            let ls = lists(2, 3);
            for f0 in 0..n {
                for f1 in 0..n {
                    let f = [f0, f1];
                    for xs in &ls {
                        for ys in &ls {
                            let cat: Vec<usize> = xs.iter().chain(ys).copied().collect();
                            assert_eq!(m.eval_list(&f, &cat), m.add[m.eval_list(&f, xs)][m.eval_list(&f, ys)]);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn equal_counts_evaluate_equally_and_unequal_counts_are_separated() {
        let ls = lists(2, 4);
        let monoids = [FinMonoid::cyclic(5), FinMonoid::max(3), FinMonoid::cyclic(2)];
        for xs in &ls {
            for ys in &ls {
                let same = alternative_mk(2, xs) == alternative_mk(2, ys);
                if same {
                    for m in &monoids {
                        let n = m.add.len();
                        for f0 in 0..n {
                            for f1 in 0..n {
                                assert_eq!(m.eval_list(&[f0, f1], xs), m.eval_list(&[f0, f1], ys));
                            }
                        }
                    }
                } else {
                    // Lists of length <= 4 with different counts differ under some
                    // evaluation into Z/5 sending one generator to 1 and the other to 0.
                    let z5 = &monoids[0];
                    assert!(
                        z5.eval_list(&[1, 0], xs) != z5.eval_list(&[1, 0], ys)
                            || z5.eval_list(&[0, 1], xs) != z5.eval_list(&[0, 1], ys)
                    );
                }
            }
        }
    }

    #[test]
    fn alternative_and_signed_laws_on_literal_lists() {
        let ls = lists(2, 3);
        for xs in &ls {
            let a = alternative_mk(2, xs);
            // alternative_add_zero / alternative_zero_add
            assert_eq!(alternative_add(&a, &alternative_mk(2, &[])), a);
            assert_eq!(alternative_add(&alternative_mk(2, &[]), &a), a);
            for ys in &ls {
                let b = alternative_mk(2, ys);
                let cat: Vec<usize> = xs.iter().chain(ys).copied().collect();
                // alternativeAdd is append on representatives; comm
                assert_eq!(alternative_add(&a, &b), alternative_mk(2, &cat));
                assert_eq!(alternative_add(&a, &b), alternative_add(&b, &a));
                // alternativeToSigned_add
                assert_eq!(
                    alternative_to_signed(&alternative_add(&a, &b)),
                    signed_add(&alternative_to_signed(&a), &alternative_to_signed(&b))
                );
                // signed_is_difference: (xs, ys) = toSigned xs + neg (toSigned ys)
                assert_eq!(
                    signed_mk(2, xs, ys),
                    signed_add(&alternative_to_signed(&a), &signed_neg(&alternative_to_signed(&b)))
                );
                // evalSigned_neg_pair on representatives
                assert_eq!(signed_mk(2, ys, xs), signed_neg(&signed_mk(2, xs, ys)));
                // signedEq: cancelling a common list does not change the class
                let px: Vec<usize> = xs.iter().chain(ys).copied().collect();
                assert_eq!(signed_mk(2, &px, ys), signed_mk(2, xs, &[]));
            }
        }
        assert_eq!(alternative_to_signed(&alternative_mk(2, &[])), vec![0, 0]);
        assert_eq!(alternative_to_signed(&alternative_mk(2, &[1])), signed_unit(2, 1));
    }

    #[test]
    fn signed_group_laws_and_lift_is_a_homomorphism() {
        let zero = vec![0i64, 0];
        for a in box2() {
            assert_eq!(signed_add(&zero, &a), a);
            assert_eq!(signed_add(&a, &zero), a);
            assert_eq!(signed_neg(&signed_neg(&a)), a);
            assert_eq!(signed_add(&a, &signed_neg(&a)), zero);
            for b in box2() {
                assert_eq!(signed_add(&a, &b), signed_add(&b, &a));
                assert_eq!(signed_neg(&signed_add(&a, &b)), signed_add(&signed_neg(&a), &signed_neg(&b)));
                for m in [2i64, 3, 6] {
                    for f0 in 0..m {
                        for f1 in 0..m {
                            let f = [f0, f1];
                            // signedLift_add / signedLift_neg / signedLift_zero / signedLift_unit
                            assert_eq!(
                                signed_lift_mod(m, &f, &signed_add(&a, &b)),
                                (signed_lift_mod(m, &f, &a) + signed_lift_mod(m, &f, &b)).rem_euclid(m)
                            );
                            assert_eq!(
                                signed_lift_mod(m, &f, &signed_neg(&a)),
                                (-signed_lift_mod(m, &f, &a)).rem_euclid(m)
                            );
                            assert_eq!(signed_lift_mod(m, &f, &zero), 0);
                            assert_eq!(signed_lift_mod(m, &f, &signed_unit(2, 1)), f1);
                        }
                    }
                }
                for c in [vec![1i64, -2], vec![0, 2]] {
                    assert_eq!(signed_add(&signed_add(&a, &b), &c), signed_add(&a, &signed_add(&b, &c)));
                }
            }
        }
        // signedLift_positive_list: on (xs, []) the lift is the monoid evaluation.
        let z6 = FinMonoid::cyclic(6);
        for xs in lists(2, 3) {
            assert_eq!(signed_lift_mod(6, &[2, 5], &signed_mk(2, &xs, &[])) as usize, z6.eval_list(&[2, 5], &xs));
        }
    }

    #[test]
    fn tensor_and_extend_binary_are_biadditive() {
        let zero = vec![0i64, 0];
        // tensor_unit_unit: generator (1, 0) sits at index 1 * 2 + 0.
        assert_eq!(tensor(&signed_unit(2, 1), &signed_unit(2, 0)), vec![0, 0, 1, 0]);
        let op = |x: usize, y: usize| (x + 2 * y) % 3;
        // extendBinary_unit_unit
        assert_eq!(extend_binary(&op, 3, &signed_unit(2, 1), &signed_unit(2, 1)), vec![1, 0, 0]);
        for a in box2() {
            assert_eq!(tensor(&zero, &a), vec![0; 4]);
            assert_eq!(tensor(&a, &zero), vec![0; 4]);
            for b in box2() {
                assert_eq!(tensor(&signed_neg(&a), &b), signed_neg(&tensor(&a, &b)));
                assert_eq!(tensor(&a, &signed_neg(&b)), signed_neg(&tensor(&a, &b)));
                for c in [vec![1i64, 0], vec![-1, 2], vec![2, 2]] {
                    assert_eq!(tensor(&signed_add(&a, &c), &b), signed_add(&tensor(&a, &b), &tensor(&c, &b)));
                    assert_eq!(tensor(&a, &signed_add(&b, &c)), signed_add(&tensor(&a, &b), &tensor(&a, &c)));
                    assert_eq!(
                        extend_binary(&op, 3, &signed_add(&a, &c), &b),
                        signed_add(&extend_binary(&op, 3, &a, &b), &extend_binary(&op, 3, &c, &b))
                    );
                    assert_eq!(
                        extend_binary(&op, 3, &a, &signed_add(&b, &c)),
                        signed_add(&extend_binary(&op, 3, &a, &b), &extend_binary(&op, 3, &a, &c))
                    );
                }
            }
        }
    }

    #[test]
    fn tensor_factor_factors_every_generator_weighted_biadditive_map() {
        // tensorFactor_factors and tensorFactor_right_generator into Z/4, all 4^4 weights.
        for wm in 0..256i64 {
            let w = vec![vec![wm % 4, wm / 4 % 4], vec![wm / 16 % 4, wm / 64]];
            for a in box2() {
                for b in box2() {
                    assert_eq!(tensor_factor_mod(4, &w, &tensor(&a, &b)), biadditive_mod(4, &w, &a, &b));
                }
            }
        }
    }
}
