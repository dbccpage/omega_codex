//! Canonical Cargo `[lib]` crate root for `omega_mub`.
//!
//! AuthorityEffect: None.
//! Exposes exact standalone MUB(6) kernels, `n6_cover`, `omega_comparison`, and
//! (when `omega_workspace` is enabled) the exact cyclotomic (`Cyc24`) and rational
//! interval `omega_mub` workspace suites.

extern crate self as omega_mub;

pub mod arithmetic;
pub(crate) mod archive_io;

pub mod agreement;
pub mod balanced_words;
pub mod center_locus;
pub mod classification_records;
pub mod cli;
pub mod cube_fibers;
pub mod exceptional_corners;
pub mod family_bounds;
pub mod frame_potential;
pub mod isolated_locus;
pub mod isolated_wall;
pub mod jaswal_appendix_a2;
pub mod mub_gap_identities;
pub mod n6_cover;
pub mod omega_comparison;
pub mod openai_bridge;
pub mod product_ceilings;
pub mod published_ratios;
pub mod quadrant;
pub mod quaternionic_obstructions;
pub mod quaternionic_quartet;
pub mod t1_center_gram;
pub mod two_circulant;

#[cfg(feature = "omega_workspace")]
pub mod deep_run;
#[cfg(feature = "omega_workspace")]
pub mod dita_torus_replay;
#[cfg(feature = "omega_workspace")]
pub mod invariant_systems;
#[cfg(feature = "omega_workspace")]
pub mod native;
#[cfg(feature = "omega_workspace")]
pub mod primitive_map;
#[cfg(feature = "omega_workspace")]
pub mod runtime_adapter;

#[cfg(feature = "omega_workspace")]
pub use native::exact::mub6_cover_tree;
#[cfg(feature = "omega_workspace")]
pub use native::exact::mub6_degree8_sdp;
#[cfg(feature = "omega_workspace")]
pub use native::exact::mub6_moment_ledger;
#[cfg(feature = "omega_workspace")]
pub use native::exact::mub6_nerve_chaining;
#[cfg(feature = "omega_workspace")]
pub use native::exact::mub6_szollosi_t5_cover;

#[cfg(all(feature = "omega_workspace", feature = "python"))]
pub mod python;

#[cfg(feature = "omega_workspace")]
mod workspace_invariants {
    use super::*;
    use engine_number_theory::cyclotomic::Cyc24;
    use engine_number_theory::rational::ri;
    use num_rational::BigRational;

    /// Verifies exact pairwise mutual unbiasedness of the canonical Kronecker triple `T_0` (`OWE-3527`)
    /// and all 6 locked Diţă seed triples (`OWE-3529`) over `Q(zeta_24)`.
    pub fn verify_six_dita_seed_triples() -> Result<(), String> {
        use native::campaign::mub6_dita_seed_cover::{
            all_genuine_dita_seeds, dita_seed_triple_columns_qa, dita_seed_triple_is_pairwise_mu,
            resolve_genuine_dita_qa,
        };
        use native::exact::d6_exact_curvature_cochain::{
            canonical_triple_exact, is_mutually_unbiased_triple_exact,
        };

        let t0 = canonical_triple_exact();
        if t0.len() != 18 || !is_mutually_unbiased_triple_exact(&t0) {
            return Err("Canonical triple T_0 failed exact 18-column pairwise MU check".to_string());
        }

        let seeds = all_genuine_dita_seeds();
        if seeds.len() != 6 {
            return Err(format!("Expected 6 genuine Dita seeds, found {}", seeds.len()));
        }
        let expected = [
            (0_i64, 8_i64, 1_i64),
            (0, 16, 2),
            (8, 0, 1),
            (8, 8, 2),
            (16, 0, 2),
            (16, 16, 1),
        ];
        for &(dx, dy, expected_qa) in &expected {
            let qa = resolve_genuine_dita_qa(dx, dy)?;
            if qa != expected_qa {
                return Err(format!(
                    "Dita seed ({dx}, {dy}) resolved qa={qa}, expected {expected_qa}"
                ));
            }
            if !dita_seed_triple_is_pairwise_mu(dx, dy) {
                return Err(format!("Dita seed ({dx}, {dy}) failed dita_seed_triple_is_pairwise_mu"));
            }
            let cols = dita_seed_triple_columns_qa(dx, dy, qa);
            if cols.len() != 18 || !is_mutually_unbiased_triple_exact(&cols) {
                return Err(format!(
                    "Dita seed ({dx}, {dy}, qa={qa}) failed 18x18 inner-product MU check"
                ));
            }
        }
        Ok(())
    }

    /// Verifies exact Hadamard orthogonality and mutual unbiasedness between `F_6` and
    /// chirped `diag(zeta_12^(j^2)) F_6` (`OWE-4724`), plus normalized basis unbiasedness
    /// and self-overlap negative control.
    pub fn verify_f6_and_chirped_f6_unbiasedness() -> Result<(), String> {
        use native::exact::mub6_field::inv_sqrt6;
        use native::exact::mub6_g1_variety::check_triad_compatibility;
        use native::exact::mub6_matrix6::Matrix6;
        use native::exact::mub6_normalized_triples::{is_unscaled_hadamard, transition_scaling_holds};
        use native::exact::mub6_orbit_exhaustiveness::standard_fourier_f6;

        let f6 = standard_fourier_f6();
        let chirped_f6: Matrix6 = std::array::from_fn(|j| {
            std::array::from_fn(|k| Cyc24::zeta24(((2 * j * j + 4 * j * k) % 24) as i32))
        });
        if !is_unscaled_hadamard(&f6) || !is_unscaled_hadamard(&chirped_f6) {
            return Err("F_6 or chirped F_6 failed exact unscaled Hadamard check".to_string());
        }
        let compat = check_triad_compatibility(&f6, &chirped_f6);
        if !compat.is_compatible || !compat.unit_modulus_satisfied || !compat.orthogonality_satisfied {
            return Err(format!("F_6 vs chirped F_6 triad compatibility failed: {}", compat.reason));
        }
        if check_triad_compatibility(&f6, &f6).is_compatible {
            return Err("Self-compatibility negative control failed on (F_6, F_6)".to_string());
        }
        let s = inv_sqrt6();
        let f6_norm: Matrix6 = std::array::from_fn(|r| std::array::from_fn(|c| f6[r][c].mul(&s)));
        let chirp_norm: Matrix6 =
            std::array::from_fn(|r| std::array::from_fn(|c| chirped_f6[r][c].mul(&s)));
        if !transition_scaling_holds(&f6_norm, &chirp_norm) {
            return Err("Normalized F_6 and chirped F_6 failed transition_scaling_holds".to_string());
        }
        Ok(())
    }

    /// Verifies the exact order-2 frame potential `FP_2 = 45` vs MUB bound `36` (`defect = 9`)
    /// on the canonical 4-basis candidate quartet (`OWE-4723`), with `mub_nonexistence_established == false`.
    pub fn verify_quartet_frame_potential_defect() -> Result<(), String> {
        use native::exact::mub6_frame_potential::{
            canonical_candidate_bases, compute_total_frame_potential, ideal_mub_frame_potential,
            solve_frame_potential_certificate,
        };

        let bases = canonical_candidate_bases();
        let fp2 = compute_total_frame_potential(&bases);
        let ideal = ideal_mub_frame_potential(6, 4);
        if fp2 != BigRational::from_integer(45.into()) || ideal != BigRational::from_integer(36.into())
        {
            return Err(format!("Unexpected quartet frame potential {fp2} vs ideal {ideal}"));
        }
        let cert = solve_frame_potential_certificate();
        if !cert.verified_sound
            || cert.computed_frame_potential != "45"
            || cert.ideal_frame_potential != "36"
            || cert.frame_potential_defect != "9"
            || !cert.welch_bound_satisfied
            || cert.mub_nonexistence_established
        {
            return Err("FramePotentialCertificate invariant mismatch".to_string());
        }
        Ok(())
    }

    /// Verifies Matolcsi-Weiner Conjecture-2 vanishing on `F_6`, uniform squared modulus `9`
    /// across all 20 balanced splits of Tao `S_6` (`OWE-4727`, `OWE-3486`), and Conjecture-2
    /// vanishing on the canonical non-Hadamard 2-circulant witness (`OWE-4726`).
    pub fn verify_matolcsi_conjecture2_witnesses() -> Result<(), String> {
        use native::exact::mub6_matolcsi_weiner_conj2::{
            canonical_non_hadamard_two_circulant_witness, evaluate_g_h, gamma1_permutations,
            verify_conjecture2_single,
        };
        use native::exact::mub6_normalized_triples::is_unscaled_hadamard;
        use native::exact::mub6_orbit_exhaustiveness::standard_fourier_f6;
        use native::exact::mub6_tao_chart::tao_s6_matrix;

        let f6 = standard_fourier_f6();
        let f6_res = verify_conjecture2_single("F6", &f6);
        if !is_unscaled_hadamard(&f6)
            || !f6_res.conjecture_2_holds
            || f6_res.gamma1_failures != 0
            || f6_res.gamma2_failures != 0
        {
            return Err("Standard Fourier F_6 failed Conjecture-2 vanishing check".to_string());
        }

        let s6 = tao_s6_matrix();
        let perms = gamma1_permutations();
        let nine = Cyc24::rat(ri(9));
        if !is_unscaled_hadamard(&s6) || perms.len() != 20 {
            return Err("Tao S_6 Hadamard or gamma_1 permutation count check failed".to_string());
        }
        for gamma in &perms {
            if evaluate_g_h(&s6, gamma) != nine {
                return Err("Tao S_6 balanced split did not evaluate to exact norm squared 9".to_string());
            }
        }
        let s6_res = verify_conjecture2_single("Tao_S6", &s6);
        if s6_res.gamma1_failures != 20 || s6_res.conjecture_2_holds {
            return Err("Tao S_6 Conjecture-2 failure count mismatch".to_string());
        }

        let witness = canonical_non_hadamard_two_circulant_witness();
        let w_res = verify_conjecture2_single("two_circulant_witness", &witness);
        if is_unscaled_hadamard(&witness) || !w_res.conjecture_2_holds {
            return Err("Non-Hadamard 2-circulant Conjecture-2 witness check failed".to_string());
        }
        Ok(())
    }

    /// Verifies all 225 `2x2` cross-ratio exponents of Tao `S_6` (`OWE-4728`), confirming
    /// exact cube-root histogram `(0 -> 45, 8 -> 93, 16 -> 87, 12 -> 0)`.
    pub fn verify_tao_s6_cross_ratio_spectrum() -> Result<(), String> {
        use native::exact::mub6_tao_chart::{extract_cross_ratio_exponents, tao_s6_matrix};
        use native::exact::mub6_tao_confluence::solve_tao_confluence;

        let tao_rep = solve_tao_confluence();
        let exps = extract_cross_ratio_exponents(&tao_s6_matrix())?;
        let portable = crate::exceptional_corners::tao_cross_ratios(None)?;
        if exps != portable.exponents_mod24
            || exps.len() != 225
            || exps != tao_rep.cross_ratio_exponents_mod24
            || !tao_rep.cross_ratios_cubic
            || !tao_rep.no_cross_ratio_minus_one
            || tao_rep.karlsson_confluence_established
            || tao_rep.tubular_neighborhood_excluded
        {
            return Err("Tao S_6 cross-ratio report mismatch".to_string());
        }
        let c0 = exps.iter().filter(|&&e| e == 0).count();
        let c8 = exps.iter().filter(|&&e| e == 8).count();
        let c16 = exps.iter().filter(|&&e| e == 16).count();
        let c12 = exps.iter().filter(|&&e| e == 12).count();
        if (c0, c8, c16, c12) != (45, 93, 87, 0) || c0 + c8 + c16 != 225 {
            return Err(format!(
                "Unexpected Tao S_6 cross-ratio histogram: (0->{c0}, 8->{c8}, 16->{c16}, 12->{c12})"
            ));
        }
        Ok(())
    }

    /// Verifies exact `Cyc24` Hadamard orthogonality, 225 sixth-root cross-ratio landing,
    /// and diagonal phase-gauge invariance on `F_6` and all 6 Diţă seed matrices.
    pub fn verify_fourier_landing_invariants() -> Result<(), String> {
        let receipt = native::exact::mub6_fourier_landing_verifier::verify_fourier_landing();
        if receipt.status != "PASS"
            || !receipt.standard_f6_verified
            || !receipt.cross_ratio_invariant_valid
            || !receipt.sixth_root_landing_verified
            || !receipt.gauge_invariance_certified
            || receipt.constituent_triples_checked != 6
            || receipt.mub_nonexistence_established
        {
            return Err("Fourier landing cross-ratio invariant check failed".to_string());
        }
        Ok(())
    }

    /// Top-level `omega_mub` invariant verification executing six exact `Cyc24` / `BigRational`
    /// mathematical checks without tautologies or unverified fixture constants.
    pub fn verify_mub_crate_invariants() -> Result<(), String> {
        verify_six_dita_seed_triples()?;
        verify_f6_and_chirped_f6_unbiasedness()?;
        verify_quartet_frame_potential_defect()?;
        verify_matolcsi_conjecture2_witnesses()?;
        verify_tao_s6_cross_ratio_spectrum()?;
        verify_fourier_landing_invariants()?;
        Ok(())
    }

    #[cfg(test)]
    mod crate_tests {
        use super::*;

        #[test]
        fn canonical_frame_potential_matches_the_math_library() {
            use crate::native::exact::mub6_frame_potential::{
                canonical_candidate_bases, compute_total_frame_potential,
            };
            let bases = canonical_candidate_bases();
            let experiment = compute_total_frame_potential(&bases);
            let math = crate::frame_potential::certify_frame_potential(Default::default())
                .expect("finite exact frame potential");
            assert_eq!(experiment.to_string(), math.total);
        }

        #[test]
        fn test_mub_crate_invariants() {
            assert_eq!(verify_mub_crate_invariants(), Ok(()));
        }

        #[test]
        fn test_all_six_individual_invariant_helpers() {
            assert_eq!(verify_six_dita_seed_triples(), Ok(()));
            assert_eq!(verify_f6_and_chirped_f6_unbiasedness(), Ok(()));
            assert_eq!(verify_quartet_frame_potential_defect(), Ok(()));
            assert_eq!(verify_matolcsi_conjecture2_witnesses(), Ok(()));
            assert_eq!(verify_tao_s6_cross_ratio_spectrum(), Ok(()));
            assert_eq!(verify_fourier_landing_invariants(), Ok(()));
        }

        #[test]
        fn test_dita_seed_pairwise_mu_check() {
            for (dx, dy) in [(0, 8), (0, 16), (8, 0), (8, 8), (16, 0), (16, 16)] {
                assert!(
                    native::campaign::mub6_dita_seed_cover::dita_seed_triple_is_pairwise_mu(dx, dy),
                    "seed ({dx}, {dy}) must satisfy pairwise MU"
                );
            }
            assert!(native::campaign::mub6_dita_seed_cover::resolve_genuine_dita_qa(0, 0).is_err());
            let wrong_qa_cols =
                native::campaign::mub6_dita_seed_cover::dita_seed_triple_columns_qa(0, 8, 2);
            assert!(
                native::exact::mub6_zerorel_variety::verify_triple_pairwise_mu(&wrong_qa_cols).is_err()
            );
        }
    }
}

#[cfg(feature = "omega_workspace")]
pub use workspace_invariants::{
    verify_f6_and_chirped_f6_unbiasedness, verify_fourier_landing_invariants,
    verify_matolcsi_conjecture2_witnesses, verify_mub_crate_invariants,
    verify_quartet_frame_potential_defect, verify_six_dita_seed_triples,
    verify_tao_s6_cross_ratio_spectrum,
};
