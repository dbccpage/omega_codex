// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l110__gluing_verifier.rs bytes=26755 sha256=b7f46f9ad0d0a47b7b131655b271357189cfae7836a553b1265185846ced2cc6
//! # L110 — Gluing Verifier / Sheaf Condition (M010)
//! status: Coal
//! invariance_level: Tier 9
//!
//! The sheaf condition has two parts:
//! 1. **Locality (separation):** If two sections agree on every open set, they are equal.
//! 2. **Gluing:** If local sections agree on overlaps, they glue to a global section.
//!
//! For the Tower: each tier is an "open set," each lambda is a "section."
//! The Tower is a sheaf if:
//! - Locality: two lambda compositions agreeing on every tier are equal.
//! - Gluing: lambda compositions agreeing on tier overlaps compose globally.
//!
//! ## Categorical Structure
//! - **Base space:** Tower tiers as open cover {U_0, U_1, ..., U_n}
//! - **Presheaf:** F(U_i) = {lambda values on tier i}
//! - **Sheaf condition:** sections agreeing on U_i ∩ U_j must glue
//! - **H¹ obstruction:** phantom equivalences = locality violations
//!
//! ## Tower composition:
//! - down → L079 (presheaf, sheafification)
//! - down → L028 (coboundary engine)
//! - side → L109 (section reconstructor)
//! - up   → L302 (coboundary norm judge)

use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// Tower sheaf data
// ---------------------------------------------------------------------------

/// A section on a tier: a set of lambda values.
#[derive(Debug, Clone)]
pub struct TierSection {
    /// Tier number.
    pub tier: usize,
    /// Lambda IDs in this tier.
    pub lambda_ids: Vec<usize>,
    /// Values of these lambdas (computed outputs).
    pub values: Vec<f64>,
}

/// Overlap data between two tiers.
#[derive(Debug, Clone)]
pub struct TierOverlap {
    /// First tier.
    pub tier_a: usize,
    /// Second tier.
    pub tier_b: usize,
    /// Lambda IDs that span both tiers (e.g., cross-tier morphisms).
    pub shared_lambda_ids: Vec<usize>,
    /// Values from tier_a's perspective (restriction of tier_a's section to overlap).
    pub values_a: Vec<f64>,
    /// Values from tier_b's perspective (restriction of tier_b's section to overlap).
    pub values_b: Vec<f64>,
}

/// Complete tower sheaf data.
#[derive(Debug, Clone)]
pub struct TowerSheafData {
    pub sections: Vec<TierSection>,
    pub overlaps: Vec<TierOverlap>,
}

// ---------------------------------------------------------------------------
// Verdicts
// ---------------------------------------------------------------------------

/// Result of gluing verification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GluingVerdict {
    /// All overlaps agree?
    pub all_agree: bool,
    /// Number of overlaps checked.
    pub overlaps_checked: usize,
    /// Number of overlaps that agree.
    pub overlaps_agreed: usize,
    /// Maximum disagreement across all overlaps.
    pub max_disagreement: f64,
    /// Tier pairs that disagree (tier_a, tier_b, disagreement).
    pub disagreements: Vec<(usize, usize, f64)>,
}

/// Full sheaf verification result.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SheafVerdict {
    /// Locality (separation) holds?
    pub locality_ok: bool,
    /// Gluing holds?
    pub gluing_ok: bool,
    /// Full sheaf condition (locality + gluing)?
    pub is_sheaf: bool,
    /// Gluing details.
    pub gluing: GluingVerdict,
    /// Locality defect (number of phantom equivalences detected).
    pub phantom_equivalences: usize,
}

// ---------------------------------------------------------------------------
// Verification
// ---------------------------------------------------------------------------

/// Verify the locality (separation) axiom.
///
/// Two sections that agree on every tier must be equal.
/// We check: if sections i and j have the same values on all their
/// overlapping lambdas, they must have the same values everywhere.
///
/// Returns the number of "phantom equivalences" — section pairs that
/// agree on overlaps but differ on non-overlapping points.
pub fn verify_locality(sections: &[TierSection], tolerance: f64) -> usize {
    // Generate all unique pairs (i, j) where i < j via iterator combinatorics
    // This is the categorical product S × S restricted to the upper triangle
    (0..sections.len())
        .flat_map(|i| ((i + 1)..sections.len()).map(move |j| (i, j)))
        .filter_map(|(i, j)| {
            let si = &sections[i];
            let sj = &sections[j];

            // Find shared lambda IDs (intersection morphism)
            let shared: Vec<usize> = si
                .lambda_ids
                .iter()
                .filter(|id| sj.lambda_ids.contains(id))
                .copied()
                .collect();

            // Empty intersection → no constraint (unit in the phantom monoid)
            if shared.is_empty() {
                return None;
            }

            // Check agreement on shared lambdas via fold over the intersection
            // This is a meet operation in the boolean lattice
            let agree_on_shared = shared.iter().all(|&lid| {
                let vi = si
                    .lambda_ids
                    .iter()
                    .position(|&x| x == lid)
                    .and_then(|idx| si.values.get(idx));
                let vj = sj
                    .lambda_ids
                    .iter()
                    .position(|&x| x == lid)
                    .and_then(|idx| sj.values.get(idx));
                match (vi, vj) {
                    (Some(&a), Some(&b)) => (a - b).abs() <= tolerance,
                    _ => true, // Missing values don't violate agreement
                }
            });

            // Phantom detection: same tier, agree on shared, but differ globally
            if agree_on_shared && si.tier == sj.tier {
                let same_everywhere = si.lambda_ids == sj.lambda_ids
                    && si
                        .values
                        .iter()
                        .zip(sj.values.iter())
                        .all(|(a, b)| (a - b).abs() <= tolerance);
                if !same_everywhere {
                    return Some(1usize); // Phantom detected (unit contribution)
                }
            }
            None
        })
        .sum() // Fold via addition monoid
}

/// Verify the gluing axiom.
///
/// For each tier overlap: values_a and values_b must agree (within tolerance).
pub fn verify_gluing(overlaps: &[TierOverlap], tolerance: f64) -> GluingVerdict {
    /// Accumulator for the gluing fold — a commutative monoid on (agreed, max, disagreements)
    #[derive(Clone)]
    struct GluingAcc {
        agreed: usize,
        max_disagreement: f64,
        disagreements: Vec<(usize, usize, f64)>,
    }

    impl GluingAcc {
        fn unit() -> Self {
            Self {
                agreed: 0,
                max_disagreement: 0.0,
                disagreements: Vec::new(),
            }
        }

        /// Binary operation: combine two accumulators (associative, commutative)
        fn combine(mut self, other: Self) -> Self {
            self.agreed += other.agreed;
            self.max_disagreement = self.max_disagreement.max(other.max_disagreement);
            self.disagreements.extend(other.disagreements);
            self
        }
    }

    // Map each overlap to a singleton accumulator, then fold via monoidal combine
    let acc = overlaps
        .iter()
        .map(|ov| {
            // Length mismatch → INFINITY disagreement (degenerate case)
            if ov.values_a.len() != ov.values_b.len() {
                return GluingAcc {
                    agreed: 0,
                    max_disagreement: f64::INFINITY,
                    disagreements: vec![(ov.tier_a, ov.tier_b, f64::INFINITY)],
                };
            }

            // Compute max pointwise disagreement via fold over the product
            let disagree: f64 = ov
                .values_a
                .iter()
                .zip(ov.values_b.iter())
                .map(|(a, b)| (a - b).abs())
                .fold(0.0f64, f64::max);

            if disagree <= tolerance {
                GluingAcc {
                    agreed: 1,
                    max_disagreement: disagree,
                    disagreements: vec![],
                }
            } else {
                GluingAcc {
                    agreed: 0,
                    max_disagreement: disagree,
                    disagreements: vec![(ov.tier_a, ov.tier_b, disagree)],
                }
            }
        })
        .fold(GluingAcc::unit(), GluingAcc::combine);

    GluingVerdict {
        all_agree: acc.agreed == overlaps.len(),
        overlaps_checked: overlaps.len(),
        overlaps_agreed: acc.agreed,
        max_disagreement: acc.max_disagreement,
        disagreements: acc.disagreements,
    }
}

/// Full sheaf verification: locality + gluing.
pub fn verify_sheaf(data: &TowerSheafData, tolerance: f64) -> SheafVerdict {
    let phantoms = verify_locality(&data.sections, tolerance);
    let gluing = verify_gluing(&data.overlaps, tolerance);

    let locality_ok = phantoms == 0;
    let gluing_ok = gluing.all_agree;

    SheafVerdict {
        locality_ok,
        gluing_ok,
        is_sheaf: locality_ok && gluing_ok,
        gluing,
        phantom_equivalences: phantoms,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // -----------------------------------------------------------------------
    // Helpers
    // -----------------------------------------------------------------------

    fn make_section(tier: usize, ids: Vec<usize>, values: Vec<f64>) -> TierSection {
        TierSection {
            tier,
            lambda_ids: ids,
            values,
        }
    }

    fn make_overlap(
        tier_a: usize,
        tier_b: usize,
        shared: Vec<usize>,
        va: Vec<f64>,
        vb: Vec<f64>,
    ) -> TierOverlap {
        TierOverlap {
            tier_a,
            tier_b,
            shared_lambda_ids: shared,
            values_a: va,
            values_b: vb,
        }
    }

    // -----------------------------------------------------------------------
    // Consistent tower (happy path)
    // -----------------------------------------------------------------------

    #[test]
    fn test_consistent_tower_is_sheaf() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1, 2], vec![1.0, 2.0, 3.0]),
                make_section(1, vec![2, 3, 4], vec![3.0, 4.0, 5.0]),
            ],
            overlaps: vec![make_overlap(0, 1, vec![2], vec![3.0], vec![3.0])],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.is_sheaf, "Consistent tower must be a sheaf");
        assert!(v.locality_ok);
        assert!(v.gluing_ok);
        assert_eq!(v.gluing.max_disagreement, 0.0);
    }

    // -----------------------------------------------------------------------
    // Gluing failures
    // -----------------------------------------------------------------------

    #[test]
    fn test_disagreeing_overlap_not_sheaf() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 50], vec![1.0, 3.0]),
                make_section(1, vec![50, 51], vec![4.0, 5.0]),
            ],
            overlaps: vec![make_overlap(0, 1, vec![50], vec![3.0], vec![4.0])],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(!v.gluing_ok, "Disagreeing overlap must fail gluing");
        assert!(!v.is_sheaf);
        assert_eq!(v.gluing.disagreements.len(), 1);
        assert_eq!(v.gluing.disagreements[0].0, 0);
        assert_eq!(v.gluing.disagreements[0].1, 1);
        assert!(
            (v.gluing.max_disagreement - 1.0).abs() < 1e-10,
            "Disagreement should be |3.0 - 4.0| = 1.0"
        );
    }

    #[test]
    fn test_mismatched_overlap_lengths_is_infinity() {
        // values_a has 2 entries, values_b has 1 → INFINITY disagreement.
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1], vec![1.0, 2.0]),
                make_section(1, vec![1, 2], vec![2.0, 3.0]),
            ],
            overlaps: vec![make_overlap(0, 1, vec![1], vec![2.0, 2.0], vec![2.0])],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(!v.is_sheaf);
        assert!(
            v.gluing.max_disagreement.is_infinite(),
            "Mismatched overlap lengths must produce INFINITY"
        );
    }

    // -----------------------------------------------------------------------
    // Tolerance boundary
    // -----------------------------------------------------------------------

    #[test]
    fn test_disagreement_exactly_at_tolerance_passes() {
        // Disagreement = 0.01, tolerance = 0.01 → passes (<=).
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0], vec![1.0]),
                make_section(1, vec![0], vec![1.01]),
            ],
            overlaps: vec![make_overlap(0, 1, vec![0], vec![1.0], vec![1.01])],
        };
        let v = verify_sheaf(&data, 0.01);
        assert!(v.gluing_ok, "Disagreement == tolerance should pass");
    }

    #[test]
    fn test_disagreement_just_above_tolerance_fails() {
        // Disagreement = 0.011, tolerance = 0.01 → fails.
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0], vec![1.0]),
                make_section(1, vec![0], vec![1.011]),
            ],
            overlaps: vec![make_overlap(0, 1, vec![0], vec![1.0], vec![1.011])],
        };
        let v = verify_sheaf(&data, 0.01);
        assert!(!v.gluing_ok, "Disagreement > tolerance must fail");
    }

    // -----------------------------------------------------------------------
    // Degenerate / empty inputs
    // -----------------------------------------------------------------------

    #[test]
    fn test_no_overlaps_is_sheaf() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1], vec![1.0, 2.0]),
                make_section(5, vec![50, 51], vec![5.0, 6.0]),
            ],
            overlaps: vec![],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.is_sheaf, "No overlaps → trivially a sheaf");
        assert_eq!(v.gluing.overlaps_checked, 0);
    }

    #[test]
    fn test_empty_sections_is_sheaf() {
        let data = TowerSheafData {
            sections: vec![],
            overlaps: vec![],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.is_sheaf, "Empty tower → trivially a sheaf");
        assert_eq!(v.phantom_equivalences, 0);
    }

    #[test]
    fn test_single_section_is_sheaf() {
        let data = TowerSheafData {
            sections: vec![make_section(0, vec![0, 1, 2], vec![1.0, 2.0, 3.0])],
            overlaps: vec![],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.is_sheaf, "Single section → trivially a sheaf");
    }

    // -----------------------------------------------------------------------
    // Multi-tier chains
    // -----------------------------------------------------------------------

    #[test]
    fn test_three_tier_chain() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1], vec![1.0, 2.0]),
                make_section(1, vec![1, 2], vec![2.0, 3.0]),
                make_section(2, vec![2, 3], vec![3.0, 4.0]),
            ],
            overlaps: vec![
                make_overlap(0, 1, vec![1], vec![2.0], vec![2.0]),
                make_overlap(1, 2, vec![2], vec![3.0], vec![3.0]),
            ],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.is_sheaf, "Consistent 3-tier chain is a sheaf");
        assert_eq!(v.gluing.overlaps_checked, 2);
        assert_eq!(v.gluing.overlaps_agreed, 2);
    }

    #[test]
    fn test_one_broken_link_in_chain() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1], vec![1.0, 2.0]),
                make_section(1, vec![1, 2], vec![2.0, 3.0]),
                make_section(2, vec![2, 3], vec![99.0, 4.0]),
            ],
            overlaps: vec![
                make_overlap(0, 1, vec![1], vec![2.0], vec![2.0]),
                make_overlap(1, 2, vec![2], vec![3.0], vec![99.0]),
            ],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(!v.is_sheaf);
        assert_eq!(v.gluing.overlaps_agreed, 1, "Only first overlap agrees");
        assert_eq!(v.gluing.disagreements.len(), 1);
        assert!(
            (v.gluing.max_disagreement - 96.0).abs() < 1e-10,
            "Max disagreement should be |3 - 99| = 96"
        );
    }

    // -----------------------------------------------------------------------
    // Multi-lambda overlap
    // -----------------------------------------------------------------------

    #[test]
    fn test_multi_lambda_overlap_all_agree() {
        // 3 shared lambdas, all agree.
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1, 2, 3], vec![1.0, 2.0, 3.0, 4.0]),
                make_section(1, vec![1, 2, 3, 5], vec![2.0, 3.0, 4.0, 6.0]),
            ],
            overlaps: vec![make_overlap(
                0,
                1,
                vec![1, 2, 3],
                vec![2.0, 3.0, 4.0],
                vec![2.0, 3.0, 4.0],
            )],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.is_sheaf);
    }

    #[test]
    fn test_multi_lambda_overlap_one_disagrees() {
        // 3 shared lambdas, middle one disagrees → max picks up that one.
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1, 2, 3], vec![1.0, 2.0, 3.0, 4.0]),
                make_section(1, vec![1, 2, 3, 5], vec![2.0, 7.0, 4.0, 6.0]),
            ],
            overlaps: vec![make_overlap(
                0,
                1,
                vec![1, 2, 3],
                vec![2.0, 3.0, 4.0],
                vec![2.0, 7.0, 4.0],
            )],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(!v.is_sheaf);
        assert!(
            (v.gluing.max_disagreement - 4.0).abs() < 1e-10,
            "Max disagreement should be |3 - 7| = 4"
        );
    }

    // -----------------------------------------------------------------------
    // Locality (phantom equivalences)
    // -----------------------------------------------------------------------

    #[test]
    fn test_phantom_equivalence_detected() {
        // Two sections on the SAME tier agree on shared lambdas but differ
        // on non-shared ones → phantom equivalence (locality violation).
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1, 2], vec![1.0, 2.0, 3.0]),
                make_section(0, vec![0, 1, 2], vec![1.0, 2.0, 99.0]),
            ],
            overlaps: vec![],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(!v.locality_ok, "Phantom equivalence breaks locality");
        assert!(!v.is_sheaf);
        assert_eq!(v.phantom_equivalences, 1);
    }

    #[test]
    fn test_same_tier_fully_equal_no_phantom() {
        // Two identical sections on the same tier → no phantom.
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1, 2], vec![1.0, 2.0, 3.0]),
                make_section(0, vec![0, 1, 2], vec![1.0, 2.0, 3.0]),
            ],
            overlaps: vec![],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.locality_ok, "Identical sections → no phantom");
        assert_eq!(v.phantom_equivalences, 0);
    }

    #[test]
    fn test_different_tiers_no_phantom() {
        // Sections on different tiers sharing lambdas with different values
        // are NOT phantom equivalences (locality only applies within same tier).
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1], vec![1.0, 2.0]),
                make_section(1, vec![0, 1], vec![1.0, 99.0]),
            ],
            overlaps: vec![],
        };
        let phantoms = verify_locality(&data.sections, 1e-10);
        assert_eq!(
            phantoms, 0,
            "Different tiers cannot produce phantom equivalences"
        );
    }

    // -----------------------------------------------------------------------
    // Monkey's Latch: Homotopy Perturbation (Chaos Invariant)
    // -----------------------------------------------------------------------

    #[test]
    fn test_homotopy_perturbation_gluing_verifier() {
        // Chaos invariant: randomly perturb tower configurations and verify
        // that the sheaf verdict is structurally consistent.
        //
        // Invariants:
        //   1. is_sheaf == (locality_ok && gluing_ok)
        //   2. overlaps_checked == overlaps.len()
        //   3. overlaps_agreed + disagreements.len() == overlaps_checked
        //   4. max_disagreement >= 0 (or INFINITY for mismatched lengths)
        //   5. all_agree == (overlaps_agreed == overlaps_checked)
        //   6. Zero overlaps → gluing_ok == true (vacuous truth)
        //   7. Consistent overlaps → max_disagreement <= tolerance

        // LCG step function: State -> (f64, State) — a coalgebraic unfold
        fn lcg_step(seed: u64) -> (f64, u64) {
            let next = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let val = ((next >> 33) as f64) / (u32::MAX as f64);
            (val, next)
        }

        // Generate n random values from seed, returning (values, new_seed)
        fn gen_n(n: usize, seed: u64) -> (Vec<f64>, u64) {
            (0..n).fold((Vec::with_capacity(n), seed), |(mut acc, s), _| {
                let (v, s2) = lcg_step(s);
                acc.push(v);
                (acc, s2)
            })
        }

        let tolerance = 1e-6;

        // Fold over trials, threading RNG state through the computation
        // This is a State monad pattern: State s a = s -> (a, s)
        let _final_seed = (0usize..100).fold(42u64, |seed, trial| {
            let n_tiers = 1 + (trial % 5);
            let n_overlaps = trial % 4;

            // Build random sections via nested fold
            let (sections, seed_after_sections) =
                (0..n_tiers).fold((Vec::with_capacity(n_tiers), seed), |(mut secs, s), t| {
                    let n_lambdas = 1 + (trial + t) % 4;
                    let ids: Vec<usize> = (0..n_lambdas).map(|i| t * 10 + i).collect();
                    let (raw_vals, s2) = gen_n(n_lambdas, s);
                    let vals: Vec<f64> = raw_vals.into_iter().map(|v| v * 100.0).collect();
                    secs.push(make_section(t, ids, vals));
                    (secs, s2)
                });

            // Build random overlaps via fold
            let (overlaps, seed_after_overlaps) = (0..n_overlaps).fold(
                (Vec::with_capacity(n_overlaps), seed_after_sections),
                |(mut ovs, s), k| {
                    let ta = k % n_tiers;
                    let tb = (k + 1) % n_tiers;
                    let (val, s2) = lcg_step(s);
                    let val = val * 10.0;
                    let (perturb, s3) = if trial % 3 == 0 {
                        (0.0, s2)
                    } else {
                        let (p, s3) = lcg_step(s2);
                        (p * 2.0, s3)
                    };
                    ovs.push(make_overlap(
                        ta,
                        tb,
                        vec![k * 100],
                        vec![val],
                        vec![val + perturb],
                    ));
                    (ovs, s3)
                },
            );

            let data = TowerSheafData { sections, overlaps };
            let v = verify_sheaf(&data, tolerance);

            // -- Invariant 1: is_sheaf consistency --
            assert_eq!(
                v.is_sheaf,
                v.locality_ok && v.gluing_ok,
                "Trial {trial}: is_sheaf must equal locality_ok && gluing_ok"
            );

            // -- Invariant 2: overlaps_checked --
            assert_eq!(
                v.gluing.overlaps_checked,
                data.overlaps.len(),
                "Trial {trial}: overlaps_checked must match input length"
            );

            // -- Invariant 3: agreed + disagreements == checked --
            assert_eq!(
                v.gluing.overlaps_agreed + v.gluing.disagreements.len(),
                v.gluing.overlaps_checked,
                "Trial {trial}: agreed + disagreed must sum to checked"
            );

            // -- Invariant 4: max_disagreement non-negative --
            assert!(
                v.gluing.max_disagreement >= 0.0 || v.gluing.max_disagreement.is_infinite(),
                "Trial {trial}: max_disagreement must be >= 0 or INF"
            );

            // -- Invariant 5: all_agree consistency --
            assert_eq!(
                v.gluing.all_agree,
                v.gluing.overlaps_agreed == v.gluing.overlaps_checked,
                "Trial {trial}: all_agree must match count comparison"
            );

            // -- Invariant 6: zero overlaps → gluing_ok --
            if data.overlaps.is_empty() {
                assert!(
                    v.gluing_ok,
                    "Trial {trial}: zero overlaps must mean gluing_ok"
                );
            }

            // -- Invariant 7: all agree → max_disagreement <= tolerance --
            if v.gluing.all_agree && !data.overlaps.is_empty() {
                assert!(
                    v.gluing.max_disagreement <= tolerance,
                    "Trial {trial}: if all agree, max_disagreement <= tolerance"
                );
            }

            // Return new seed state for next iteration
            seed_after_overlaps
        });
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l110__gluing_verifier.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__gluing_verifier.rs bytes=18585 sha256=019d47afd5ee3f3d80c93cce21acbae12ae7aab7604fb3a1ddc0f8568ae63adc

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct TierSection {
    pub tier: usize,
    pub lambda_ids: Vec<usize>,
    pub values: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct TierOverlap {
    pub tier_a: usize,
    pub tier_b: usize,
    pub shared_lambda_ids: Vec<usize>,
    pub values_a: Vec<f64>,
    pub values_b: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct TowerSheafData {
    pub sections: Vec<TierSection>,
    pub overlaps: Vec<TierOverlap>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GluingVerdict {
    pub all_agree: bool,
    pub overlaps_checked: usize,
    pub overlaps_agreed: usize,
    pub max_disagreement: f64,
    pub disagreements: Vec<(usize, usize, f64)>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SheafVerdict {
    pub locality_ok: bool,
    pub gluing_ok: bool,
    pub is_sheaf: bool,
    pub gluing: GluingVerdict,
    pub phantom_equivalences: usize,
}

pub fn verify_locality(sections: &[TierSection], tolerance: f64) -> usize {
    (0..sections.len())
        .flat_map(|i| ((i + 1)..sections.len()).map(move |j| (i, j)))
        .filter_map(|(i, j)| {
            let si = &sections[i];
            let sj = &sections[j];

            let shared: Vec<usize> = si
                .lambda_ids
                .iter()
                .filter(|id| sj.lambda_ids.contains(id))
                .copied()
                .collect();

            if shared.is_empty() {
                return None;
            }

            let agree_on_shared = shared.iter().all(|&lid| {
                let vi = si
                    .lambda_ids
                    .iter()
                    .position(|&x| x == lid)
                    .and_then(|idx| si.values.get(idx));
                let vj = sj
                    .lambda_ids
                    .iter()
                    .position(|&x| x == lid)
                    .and_then(|idx| sj.values.get(idx));
                match (vi, vj) {
                    (Some(&a), Some(&b)) => (a - b).abs() <= tolerance,
                    _ => true, // Missing values don't violate agreement
                }
            });

            if agree_on_shared && si.tier == sj.tier {
                let same_everywhere = si.lambda_ids == sj.lambda_ids
                    && si
                        .values
                        .iter()
                        .zip(sj.values.iter())
                        .all(|(a, b)| (a - b).abs() <= tolerance);
                if !same_everywhere {
                    return Some(1usize); // Phantom detected (unit contribution)
                }
            }
            None
        })
        .sum() // Fold via addition monoid
}

pub fn verify_gluing(overlaps: &[TierOverlap], tolerance: f64) -> GluingVerdict {
    #[derive(Clone)]
    struct GluingAcc {
        agreed: usize,
        max_disagreement: f64,
        disagreements: Vec<(usize, usize, f64)>,
    }

    impl GluingAcc {
        fn unit() -> Self {
            Self {
                agreed: 0,
                max_disagreement: 0.0,
                disagreements: Vec::new(),
            }
        }

        fn combine(mut self, other: Self) -> Self {
            self.agreed += other.agreed;
            self.max_disagreement = self.max_disagreement.max(other.max_disagreement);
            self.disagreements.extend(other.disagreements);
            self
        }
    }

    let acc = overlaps
        .iter()
        .map(|ov| {
            if ov.values_a.len() != ov.values_b.len() {
                return GluingAcc {
                    agreed: 0,
                    max_disagreement: f64::INFINITY,
                    disagreements: vec![(ov.tier_a, ov.tier_b, f64::INFINITY)],
                };
            }

            let disagree: f64 = ov
                .values_a
                .iter()
                .zip(ov.values_b.iter())
                .map(|(a, b)| (a - b).abs())
                .fold(0.0f64, f64::max);

            if disagree <= tolerance {
                GluingAcc {
                    agreed: 1,
                    max_disagreement: disagree,
                    disagreements: vec![],
                }
            } else {
                GluingAcc {
                    agreed: 0,
                    max_disagreement: disagree,
                    disagreements: vec![(ov.tier_a, ov.tier_b, disagree)],
                }
            }
        })
        .fold(GluingAcc::unit(), GluingAcc::combine);

    GluingVerdict {
        all_agree: acc.agreed == overlaps.len(),
        overlaps_checked: overlaps.len(),
        overlaps_agreed: acc.agreed,
        max_disagreement: acc.max_disagreement,
        disagreements: acc.disagreements,
    }
}

pub fn verify_sheaf(data: &TowerSheafData, tolerance: f64) -> SheafVerdict {
    let phantoms = verify_locality(&data.sections, tolerance);
    let gluing = verify_gluing(&data.overlaps, tolerance);

    let locality_ok = phantoms == 0;
    let gluing_ok = gluing.all_agree;

    SheafVerdict {
        locality_ok,
        gluing_ok,
        is_sheaf: locality_ok && gluing_ok,
        gluing,
        phantom_equivalences: phantoms,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_section(tier: usize, ids: Vec<usize>, values: Vec<f64>) -> TierSection {
        TierSection {
            tier,
            lambda_ids: ids,
            values,
        }
    }

    fn make_overlap(
        tier_a: usize,
        tier_b: usize,
        shared: Vec<usize>,
        va: Vec<f64>,
        vb: Vec<f64>,
    ) -> TierOverlap {
        TierOverlap {
            tier_a,
            tier_b,
            shared_lambda_ids: shared,
            values_a: va,
            values_b: vb,
        }
    }

    #[test]
    fn test_consistent_tower_is_sheaf() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1, 2], vec![1.0, 2.0, 3.0]),
                make_section(1, vec![2, 3, 4], vec![3.0, 4.0, 5.0]),
            ],
            overlaps: vec![make_overlap(0, 1, vec![2], vec![3.0], vec![3.0])],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.is_sheaf, "Consistent tower must be a sheaf");
        assert!(v.locality_ok);
        assert!(v.gluing_ok);
        assert_eq!(v.gluing.max_disagreement, 0.0);
    }

    #[test]
    fn test_disagreeing_overlap_not_sheaf() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 50], vec![1.0, 3.0]),
                make_section(1, vec![50, 51], vec![4.0, 5.0]),
            ],
            overlaps: vec![make_overlap(0, 1, vec![50], vec![3.0], vec![4.0])],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(!v.gluing_ok, "Disagreeing overlap must fail gluing");
        assert!(!v.is_sheaf);
        assert_eq!(v.gluing.disagreements.len(), 1);
        assert_eq!(v.gluing.disagreements[0].0, 0);
        assert_eq!(v.gluing.disagreements[0].1, 1);
        assert!(
            (v.gluing.max_disagreement - 1.0).abs() < 1e-10,
            "Disagreement should be |3.0 - 4.0| = 1.0"
        );
    }

    #[test]
    fn test_mismatched_overlap_lengths_is_infinity() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1], vec![1.0, 2.0]),
                make_section(1, vec![1, 2], vec![2.0, 3.0]),
            ],
            overlaps: vec![make_overlap(0, 1, vec![1], vec![2.0, 2.0], vec![2.0])],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(!v.is_sheaf);
        assert!(
            v.gluing.max_disagreement.is_infinite(),
            "Mismatched overlap lengths must produce INFINITY"
        );
    }

    #[test]
    fn test_disagreement_exactly_at_tolerance_passes() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0], vec![1.0]),
                make_section(1, vec![0], vec![1.01]),
            ],
            overlaps: vec![make_overlap(0, 1, vec![0], vec![1.0], vec![1.01])],
        };
        let v = verify_sheaf(&data, 0.01);
        assert!(v.gluing_ok, "Disagreement == tolerance should pass");
    }

    #[test]
    fn test_disagreement_just_above_tolerance_fails() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0], vec![1.0]),
                make_section(1, vec![0], vec![1.011]),
            ],
            overlaps: vec![make_overlap(0, 1, vec![0], vec![1.0], vec![1.011])],
        };
        let v = verify_sheaf(&data, 0.01);
        assert!(!v.gluing_ok, "Disagreement > tolerance must fail");
    }

    #[test]
    fn test_no_overlaps_is_sheaf() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1], vec![1.0, 2.0]),
                make_section(5, vec![50, 51], vec![5.0, 6.0]),
            ],
            overlaps: vec![],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.is_sheaf, "No overlaps → trivially a sheaf");
        assert_eq!(v.gluing.overlaps_checked, 0);
    }

    #[test]
    fn test_empty_sections_is_sheaf() {
        let data = TowerSheafData {
            sections: vec![],
            overlaps: vec![],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.is_sheaf, "Empty tower → trivially a sheaf");
        assert_eq!(v.phantom_equivalences, 0);
    }

    #[test]
    fn test_single_section_is_sheaf() {
        let data = TowerSheafData {
            sections: vec![make_section(0, vec![0, 1, 2], vec![1.0, 2.0, 3.0])],
            overlaps: vec![],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.is_sheaf, "Single section → trivially a sheaf");
    }

    #[test]
    fn test_three_tier_chain() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1], vec![1.0, 2.0]),
                make_section(1, vec![1, 2], vec![2.0, 3.0]),
                make_section(2, vec![2, 3], vec![3.0, 4.0]),
            ],
            overlaps: vec![
                make_overlap(0, 1, vec![1], vec![2.0], vec![2.0]),
                make_overlap(1, 2, vec![2], vec![3.0], vec![3.0]),
            ],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.is_sheaf, "Consistent 3-tier chain is a sheaf");
        assert_eq!(v.gluing.overlaps_checked, 2);
        assert_eq!(v.gluing.overlaps_agreed, 2);
    }

    #[test]
    fn test_one_broken_link_in_chain() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1], vec![1.0, 2.0]),
                make_section(1, vec![1, 2], vec![2.0, 3.0]),
                make_section(2, vec![2, 3], vec![99.0, 4.0]),
            ],
            overlaps: vec![
                make_overlap(0, 1, vec![1], vec![2.0], vec![2.0]),
                make_overlap(1, 2, vec![2], vec![3.0], vec![99.0]),
            ],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(!v.is_sheaf);
        assert_eq!(v.gluing.overlaps_agreed, 1, "Only first overlap agrees");
        assert_eq!(v.gluing.disagreements.len(), 1);
        assert!(
            (v.gluing.max_disagreement - 96.0).abs() < 1e-10,
            "Max disagreement should be |3 - 99| = 96"
        );
    }

    #[test]
    fn test_multi_lambda_overlap_all_agree() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1, 2, 3], vec![1.0, 2.0, 3.0, 4.0]),
                make_section(1, vec![1, 2, 3, 5], vec![2.0, 3.0, 4.0, 6.0]),
            ],
            overlaps: vec![make_overlap(
                0,
                1,
                vec![1, 2, 3],
                vec![2.0, 3.0, 4.0],
                vec![2.0, 3.0, 4.0],
            )],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.is_sheaf);
    }

    #[test]
    fn test_multi_lambda_overlap_one_disagrees() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1, 2, 3], vec![1.0, 2.0, 3.0, 4.0]),
                make_section(1, vec![1, 2, 3, 5], vec![2.0, 7.0, 4.0, 6.0]),
            ],
            overlaps: vec![make_overlap(
                0,
                1,
                vec![1, 2, 3],
                vec![2.0, 3.0, 4.0],
                vec![2.0, 7.0, 4.0],
            )],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(!v.is_sheaf);
        assert!(
            (v.gluing.max_disagreement - 4.0).abs() < 1e-10,
            "Max disagreement should be |3 - 7| = 4"
        );
    }

    #[test]
    fn test_phantom_equivalence_detected() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1, 2], vec![1.0, 2.0, 3.0]),
                make_section(0, vec![0, 1, 2], vec![1.0, 2.0, 99.0]),
            ],
            overlaps: vec![],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(!v.locality_ok, "Phantom equivalence breaks locality");
        assert!(!v.is_sheaf);
        assert_eq!(v.phantom_equivalences, 1);
    }

    #[test]
    fn test_same_tier_fully_equal_no_phantom() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1, 2], vec![1.0, 2.0, 3.0]),
                make_section(0, vec![0, 1, 2], vec![1.0, 2.0, 3.0]),
            ],
            overlaps: vec![],
        };
        let v = verify_sheaf(&data, 1e-10);
        assert!(v.locality_ok, "Identical sections → no phantom");
        assert_eq!(v.phantom_equivalences, 0);
    }

    #[test]
    fn test_different_tiers_no_phantom() {
        let data = TowerSheafData {
            sections: vec![
                make_section(0, vec![0, 1], vec![1.0, 2.0]),
                make_section(1, vec![0, 1], vec![1.0, 99.0]),
            ],
            overlaps: vec![],
        };
        let phantoms = verify_locality(&data.sections, 1e-10);
        assert_eq!(
            phantoms, 0,
            "Different tiers cannot produce phantom equivalences"
        );
    }

    #[test]
    fn test_homotopy_perturbation_gluing_verifier() {

        fn lcg_step(seed: u64) -> (f64, u64) {
            let next = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let val = ((next >> 33) as f64) / (u32::MAX as f64);
            (val, next)
        }

        fn gen_n(n: usize, seed: u64) -> (Vec<f64>, u64) {
            (0..n).fold((Vec::with_capacity(n), seed), |(mut acc, s), _| {
                let (v, s2) = lcg_step(s);
                acc.push(v);
                (acc, s2)
            })
        }

        let tolerance = 1e-6;

        let _final_seed = (0usize..100).fold(42u64, |seed, trial| {
            let n_tiers = 1 + (trial % 5);
            let n_overlaps = trial % 4;

            let (sections, seed_after_sections) =
                (0..n_tiers).fold((Vec::with_capacity(n_tiers), seed), |(mut secs, s), t| {
                    let n_lambdas = 1 + (trial + t) % 4;
                    let ids: Vec<usize> = (0..n_lambdas).map(|i| t * 10 + i).collect();
                    let (raw_vals, s2) = gen_n(n_lambdas, s);
                    let vals: Vec<f64> = raw_vals.into_iter().map(|v| v * 100.0).collect();
                    secs.push(make_section(t, ids, vals));
                    (secs, s2)
                });

            let (overlaps, seed_after_overlaps) = (0..n_overlaps).fold(
                (Vec::with_capacity(n_overlaps), seed_after_sections),
                |(mut ovs, s), k| {
                    let ta = k % n_tiers;
                    let tb = (k + 1) % n_tiers;
                    let (val, s2) = lcg_step(s);
                    let val = val * 10.0;
                    let (perturb, s3) = if trial % 3 == 0 {
                        (0.0, s2)
                    } else {
                        let (p, s3) = lcg_step(s2);
                        (p * 2.0, s3)
                    };
                    ovs.push(make_overlap(
                        ta,
                        tb,
                        vec![k * 100],
                        vec![val],
                        vec![val + perturb],
                    ));
                    (ovs, s3)
                },
            );

            let data = TowerSheafData { sections, overlaps };
            let v = verify_sheaf(&data, tolerance);

            assert_eq!(
                v.is_sheaf,
                v.locality_ok && v.gluing_ok,
                "Trial {trial}: is_sheaf must equal locality_ok && gluing_ok"
            );

            assert_eq!(
                v.gluing.overlaps_checked,
                data.overlaps.len(),
                "Trial {trial}: overlaps_checked must match input length"
            );

            assert_eq!(
                v.gluing.overlaps_agreed + v.gluing.disagreements.len(),
                v.gluing.overlaps_checked,
                "Trial {trial}: agreed + disagreed must sum to checked"
            );

            assert!(
                v.gluing.max_disagreement >= 0.0 || v.gluing.max_disagreement.is_infinite(),
                "Trial {trial}: max_disagreement must be >= 0 or INF"
            );

            assert_eq!(
                v.gluing.all_agree,
                v.gluing.overlaps_agreed == v.gluing.overlaps_checked,
                "Trial {trial}: all_agree must match count comparison"
            );

            if data.overlaps.is_empty() {
                assert!(
                    v.gluing_ok,
                    "Trial {trial}: zero overlaps must mean gluing_ok"
                );
            }

            if v.gluing.all_agree && !data.overlaps.is_empty() {
                assert!(
                    v.gluing.max_disagreement <= tolerance,
                    "Trial {trial}: if all agree, max_disagreement <= tolerance"
                );
            }

            seed_after_overlaps
        });
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__gluing_verifier.rs
