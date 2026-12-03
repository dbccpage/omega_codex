# RH Research Playpen Experiments Manifest & Table of Contents

**Location:** `omega_engine/research/ooutwire_docs/omega_engine_frontier_research/riemann_hypothesis/_experiments_manifest.md`  
**Date:** 2026-08-07  
**AuthorityEffect:** `None` (Numerical Playpen & Replay Log)  
**Total Experiments:** 35 Python Scripts + 35 Execution Output JSONs  

---

## Overview & Execution Discipline

All experiments in this directory run Python float / arbitrary-precision numerical checks for finite Gram matrices $G_N$, quadrature majorants, exact B-spline convolutions ($F=g*g$), and origin-mode repairs.

> **Claim Discipline:** Float probe results and sample-grid matrix eigenvalues are **numerical replays only**. They verify discrete finite model behavior under declared parameters; they do **not** constitute GlobalGreen certification or universal continuum proofs of the Riemann Hypothesis.

---

## Experiments Index & Results Table

| Experiment Script (.py) | Result Artifact (.json) | Description / Objective | Result Status | Min Eigenvalue ($\lambda_{\min}$) |
|-------------------------|------------------------|-------------------------|---------------|-----------------------------------|
| [exp_c001_finite_wn.py](experiments/exp_c001_finite_wn.py) | [exp_c001_finite_wn_result.json](experiments/exp_c001_finite_wn_result.json) | Cycle 1: smallest finite Weil arithmetic residual on hat basis. | `COMPLETED` | `N/A` |
| [exp_c002_full_wn.py](experiments/exp_c002_full_wn.py) | [exp_c002_full_wn_result.json](experiments/exp_c002_full_wn_result.json) | Cycle 2: full finite Weil form G_N = H_N + G^infty at N=5, M=2. | `COMPLETED` | `N/A` |
| [exp_c003_bspline_full_wn.py](experiments/exp_c003_bspline_full_wn.py) | [exp_c003_bspline_full_wn_result.json](experiments/exp_c003_bspline_full_wn_result.json) | Cycle 3: C^2 cubic B-spline even positive-type model; full G_N = H + G^inft | `COMPLETED` | `N/A` |
| [exp_c004_zero_side_audit.py](experiments/exp_c004_zero_side_audit.py) | [exp_c004_zero_side_audit_result.json](experiments/exp_c004_zero_side_audit_result.json) | Cycle 4: zero-side audit of B-spline min-eigen direction F_b. | `COMPLETED` | `N/A` |
| [exp_c005_recipe_a_wn.py](experiments/exp_c005_recipe_a_wn.py) | [exp_c005_recipe_a_wn_result.json](experiments/exp_c005_recipe_a_wn_result.json) | Cycle 5: Recipe A rebuild of valid finite W_N Gram at N=5. | `COMPLETED` | `N/A` |
| [exp_c006_recipe_a_n16.py](experiments/exp_c006_recipe_a_n16.py) | [exp_c006_recipe_a_n16_result.json](experiments/exp_c006_recipe_a_n16_result.json) | Cycle 6: Recipe A scale to N=16, dim M+1 >= 4. | `COMPLETED` | `N/A` |
| [exp_c007_lambda_min_enclosure_g5.py](experiments/exp_c007_lambda_min_enclosure_g5.py) | [exp_c007_lambda_min_enclosure_g5_result.json](experiments/exp_c007_lambda_min_enclosure_g5_result.json) | Cycle 7: residual-budget enclosure of lambda_min(G_5) under Recipe A. | `COMPLETED` | `N/A` |
| [exp_c008_cphi_analytic_bound.py](experiments/exp_c008_cphi_analytic_bound.py) | [exp_c008_cphi_analytic_bound_result.json](experiments/exp_c008_cphi_analytic_bound_result.json) | Cycle 8: analytic C_phi bound for Recipe A cubic B-splines; recompute resid | `COMPLETED` | `N/A` |
| [exp_c009_a_priori_trap_bounds.py](experiments/exp_c009_a_priori_trap_bounds.py) | [exp_c009_a_priori_trap_bounds_result.json](experiments/exp_c009_a_priori_trap_bounds_result.json) | Cycle 9: a priori trapezoid residual budget for Recipe A G_5 (non-comparati | `COMPLETED` | `N/A` |
| [exp_c010_sharp_winfty_quad.py](experiments/exp_c010_sharp_winfty_quad.py) | [exp_c010_sharp_winfty_quad_result.json](experiments/exp_c010_sharp_winfty_quad_result.json) | Cycle 10: sharp W_infty t-quadrature — split [0,T0] trap + t^{-8} analytic  | `COMPLETED` | `N/A` |
| [exp_c011_recipe_a_n32.py](experiments/exp_c011_recipe_a_n32.py) | [exp_c011_recipe_a_n32_result.json](experiments/exp_c011_recipe_a_n32_result.json) | Cycle 11: Recipe A float probe at N=32, dim M+1 >= 4, exact sinc^4 phi for  | `COMPLETED` | `N/A` |
| [exp_c012_recipe_a_n32_m5.py](experiments/exp_c012_recipe_a_n32_m5.py) | [exp_c012_recipe_a_n32_m5_result.json](experiments/exp_c012_recipe_a_n32_m5_result.json) | Cycle 12: Recipe A denser basis at N=32, M=5 (dim 6), exact sinc^4 phi. | `COMPLETED` | `N/A` |
| [exp_c013_resolve_g32_m5_sign.py](experiments/exp_c013_resolve_g32_m5_sign.py) | [exp_c013_resolve_g32_m5_sign_result.json](experiments/exp_c013_resolve_g32_m5_sign_result.json) | Cycle 13: Resolve Recipe A G_32^{M=5} float lambda_min sign with finer grid | `COMPLETED` | `N/A` |
| [exp_c014_recipe_a_n64.py](experiments/exp_c014_recipe_a_n64.py) | [exp_c014_recipe_a_n64_result.json](experiments/exp_c014_recipe_a_n64_result.json) | Cycle 14: Recipe A float probe at N=64, M=3 (dim 4), exact sinc^4 phi. | `COMPLETED` | `N/A` |
| [exp_c015_resolve_g64_m3_sign.py](experiments/exp_c015_resolve_g64_m3_sign.py) | [exp_c015_resolve_g64_m3_sign_result.json](experiments/exp_c015_resolve_g64_m3_sign_result.json) | Cycle 15: Resolve Recipe A G_64^{M=3} float lambda_min sign with finer grid | `COMPLETED` | `N/A` |
| [exp_c016_assembly_majorant_n64.py](experiments/exp_c016_assembly_majorant_n64.py) | [exp_c016_assembly_majorant_n64_result.json](experiments/exp_c016_assembly_majorant_n64_result.json) | Cycle 16: a priori assembly error majorant for Recipe A W_N at N=64, M=3. | `COMPLETED` | `N/A` |
| [exp_c017_exact_poles_bspline.py](experiments/exp_c017_exact_poles_bspline.py) | [exp_c017_exact_poles_bspline_result.json](experiments/exp_c017_exact_poles_bspline_result.json) | Cycle 17: exact hatg(0), hatg(1) for even cubic B-spline Recipe A basis. | `COMPLETED` | `N/A` |
| [exp_c018_exact_f_bspline.py](experiments/exp_c018_exact_f_bspline.py) | [exp_c018_exact_f_bspline_result.json](experiments/exp_c018_exact_f_bspline_result.json) | Cycle 18: exact F=g*g for even cubic B-spline Recipe A; kill E_arith. | `COMPLETED` | `N/A` |
| [exp_c019_g5_exact_apriori_cert.py](experiments/exp_c019_g5_exact_apriori_cert.py) | [exp_c019_g5_exact_apriori_cert_result.json](experiments/exp_c019_g5_exact_apriori_cert_result.json) | Cycle 19: Practical numerical margin (conditional majorants) for Recipe A G | `COMPLETED` | `N/A` |
| [exp_c020_m2_rigorous_majorant.py](experiments/exp_c020_m2_rigorous_majorant.py) | [exp_c020_m2_rigorous_majorant_result.json](experiments/exp_c020_m2_rigorous_majorant_result.json) | Cycle 20: Rigorous M2 majorant for (Psi * phi)'' on [0, T0] (Recipe A G_5). | `COMPLETED` | `N/A` |
| [exp_c021_g16_exact_apriori_cert.py](experiments/exp_c021_g16_exact_apriori_cert.py) | [exp_c021_g16_exact_apriori_cert_result.json](experiments/exp_c021_g16_exact_apriori_cert_result.json) | Cycle 21: A priori cert attempt for Recipe A G_16 (M=3) with exact poles +  | `COMPLETED` | `N/A` |
| [exp_c022_tight_weyl_gram.py](experiments/exp_c022_tight_weyl_gram.py) | [exp_c022_tight_weyl_gram_result.json](experiments/exp_c022_tight_weyl_gram_result.json) | Cycle 22 (QA-15): Tighter Weyl factor for polarization-assembled Gram. | `COMPLETED` | `N/A` |
| [exp_c023_simpson_m4_winfty.py](experiments/exp_c023_simpson_m4_winfty.py) | [exp_c023_simpson_m4_winfty_result.json](experiments/exp_c023_simpson_m4_winfty_result.json) | Cycle 23 (QA-16): Composite Simpson W_infty under M4 envelope + c*=5.5. | `COMPLETED` | `N/A` |
| [exp_c024_simpson_g16_assembly.py](experiments/exp_c024_simpson_g16_assembly.py) | [exp_c024_simpson_g16_assembly_result.json](experiments/exp_c024_simpson_g16_assembly_result.json) | Cycle 24 (QA-17): Assemble G_16 with Simpson W_infty + exact poles/F; check | `COMPLETED` | `N/A` |
| [exp_c025_simpson_g32_cert.py](experiments/exp_c025_simpson_g32_cert.py) | [exp_c025_simpson_g32_cert_result.json](experiments/exp_c025_simpson_g32_cert_result.json) | Cycle 25 (QA-18): Scale Simpson+c* Simpson replay stack to Recipe A G_32. | `COMPLETED` | `N/A` |
| [exp_c026_simpson_g64_cert.py](experiments/exp_c026_simpson_g64_cert.py) | [exp_c026_simpson_g64_cert_result.json](experiments/exp_c026_simpson_g64_cert_result.json) | Cycle 26 (QA-19): Scale Simpson+c* Simpson replay stack to Recipe A G_64 (M | `COMPLETED` | `N/A` |
| [exp_c028_t_continuity_modulus.py](experiments/exp_c028_t_continuity_modulus.py) | [exp_c028_t_continuity_modulus_result.json](experiments/exp_c028_t_continuity_modulus_result.json) | Cycle 28 (SL-01): Numerical checks for T continuity modulus. | `COMPLETED` | `N/A` |
| [exp_c029_spline_density_witness.py](experiments/exp_c029_spline_density_witness.py) | [exp_c029_spline_density_witness_result.json](experiments/exp_c029_spline_density_witness_result.json) | Cycle 29 (SL-02): Spline density witness + Recipe A g(0)=0 structural check | `COMPLETED` | `N/A` |
| [exp_c030_origin_mode_g5_cert.py](experiments/exp_c030_origin_mode_g5_cert.py) | [exp_c030_origin_mode_g5_cert_result.json](experiments/exp_c030_origin_mode_g5_cert_result.json) | Cycle 30 (QA-20): Origin-mode Recipe A basis + G5 Simpson numerical margin  | `COMPLETED` | `N/A` |
| [exp_c031_origin_g16_cert.py](experiments/exp_c031_origin_g16_cert.py) | [exp_c031_origin_g16_cert_result.json](experiments/exp_c031_origin_g16_cert_result.json) | Cycle 31 (QA-21): Origin-mode Recipe A G_16 a priori Simpson cert. | `COMPLETED` | `N/A` |
| [exp_c032_origin_g32_cert.py](experiments/exp_c032_origin_g32_cert.py) | [exp_c032_origin_g32_cert_result.json](experiments/exp_c032_origin_g32_cert_result.json) | Cycle 32 (QA-22): Origin-mode Recipe A G_32 a priori Simpson cert. | `COMPLETED` | `N/A` |
| [exp_c033_origin_g64_cert.py](experiments/exp_c033_origin_g64_cert.py) | [exp_c033_origin_g64_cert_result.json](experiments/exp_c033_origin_g64_cert_result.json) | Cycle 33 (QA-23): Origin-mode Recipe A G_64 a priori Simpson cert. | `COMPLETED` | `N/A` |
| [exp_c036_b1a_m_scan_n5.py](experiments/exp_c036_b1a_m_scan_n5.py) | [exp_c036_b1a_m_scan_n5_result.json](experiments/exp_c036_b1a_m_scan_n5_result.json) | Cycle 36: Float lambda_min vs M scan for origin-mode N=5 (B1a-forall-M witn | `COMPLETED` | `N/A` |
| [exp_c037_nested_dyadic_g5.py](experiments/exp_c037_nested_dyadic_g5.py) | [exp_c037_nested_dyadic_g5_result.json](experiments/exp_c037_nested_dyadic_g5_result.json) | Cycle 37 (QA-24): Nested dyadic even cubic model for N=5, levels j=0,1,2. | `COMPLETED` | `N/A` |
| [exp_c038_even_cardinal_nested_g5.py](experiments/exp_c038_even_cardinal_nested_g5.py) | [exp_c038_even_cardinal_nested_g5_result.json](experiments/exp_c038_even_cardinal_nested_g5_result.json) | Cycle 38 (QA-25): True even cardinal cubic S_h^even nested model, N=5. | `COMPLETED` | `N/A` |
