# RH Research Playpen Proof & Majorant Specifications Manifest

**Location:** `omega_engine/research/ooutwire_docs/omega_engine_frontier_research/riemann_hypothesis/_proof_manifest.md`  
**Date:** 2026-08-07  
**AuthorityEffect:** `None` (Proof & Majorant Specification Index)  
**Total Documents:** 34 Markdown Proof & Majorant Specifications  

---

## Overview & Mathematical Proof Discipline

This directory contains formal proof specifications, majorant error derivations ($M_2, M_4$), Simpson quadrature bounds, exact B-spline auto-convolution formulas ($F=g*g$), and density bridge specifications ($\mathcal{A}_N$).

> **Claim Hygiene & Status:**
> - `exact_f_bspline.md`: Proves exact closed-form B-spline convolution (kills $E_{\text{arith}}$).
> - `sl02_origin_density.md`: Contains `CX_ORIGIN-JET-C2` counterexample refuting naive $C^2$ origin density.
> - `sl03_positive_type_c2_closure.md`: Establishes positive-type $C^2$ closure bridge conditions.
> - Standalone conditional claims (`IF M4 THEN ...`) are demoted unless full stage arithmetic bounds exist.

---

## Proof Documents Index

| Proof File (.md) | Document Title | Status / Refutation Tag | Key Mathematical Summary |
|------------------|----------------|-------------------------|--------------------------|
| [a3_analytic_wn_skeleton.md](proof/a3_analytic_wn_skeleton.md) | A3 — Analytic \(W_N\) skeleton (post-mesh pivot) | `** DEFINED / PROOF_CANDIDATE (identities` | **AuthorityEffect:** None | **Cycle:** 039 |
| [a_n_controlling_definition.md](proof/a_n_controlling_definition.md) | Finite classes \(\mathcal{A}_N^{\mathrm{slice}}\) and \ | `** DEFINED (two named classes) + OPEN br` | **AuthorityEffect:** None | **Cycle:** 040 (reconciliation) / **040b (OMC d |
| [a_priori_trap_bounds_g5.md](proof/a_priori_trap_bounds_g5.md) | A priori trapezoid bounds for Recipe A \(G_5\) assembly | `** DEFINED (non-comparative residual bud` | **AuthorityEffect:** None | **Cycle:** 009 |
| [archimedean_w_infty.md](proof/archimedean_w_infty.md) | Archimedean term \(W_\infty(F)\) in playpen Fourier con | `** DEFINED + EXPERIMENTAL (float64 spect` | **AuthorityEffect:** None | **Status:** DEFINED + EXPERIMENTAL (float64 spe |
| [assembly_majorant_n64.md](proof/assembly_majorant_n64.md) | Assembly error majorant for Recipe A \(W_{64}\) (\(M=3\ | `** DEFINED (a priori residual budget; **` | **AuthorityEffect:** None | **Cycle:** 016 |
| [b1a_forall_m_obstruction.md](proof/b1a_forall_m_obstruction.md) | B1a-∀M — fixed-\(N\) obstruction packet | `** OBSTRUCTION MAP + EXPERIMENTAL witnes` | **AuthorityEffect:** None | **Cycle:** 036 |
| [bridge_b1_skeleton.md](proof/bridge_b1_skeleton.md) | Bridge B1 skeleton — finite \(W_N\) to continuum Weil p | `** DEFINED / OPEN (definitions + obligat` | **AuthorityEffect:** None | **Cycle:** 027 (QB-01) |
| [convolution_support_law.md](proof/convolution_support_law.md) | Convolution support law for discrete positive-type mode | `** DEFINED (kills prior finite-neg Gram ` | **AuthorityEffect:** None | **Cycle:** 004 |
| [cphi_bspline_bound.md](proof/cphi_bspline_bound.md) | Analytic \(C_\varphi\) bound for Recipe A cubic B-splin | `** DEFINED (closed-form bound; replaces ` | **AuthorityEffect:** None | **Cycle:** 008 |
| [even_cardinal_nested.md](proof/even_cardinal_nested.md) | True even cardinal cubic space \(S_h^{\mathrm{even}}\)  | `** EXPERIMENTAL + PROOF_CANDIDATE nestin` | **AuthorityEffect:** None | **Cycle:** 038 |
| [exact_f_bspline.md](proof/exact_f_bspline.md) | Exact autocorrelation \(F=g*g\) for even cubic B-spline | `** DEFINED (exact via \(B_3\) autocorrel` | **AuthorityEffect:** None | **Cycle:** 018 |
| [exact_poles_bspline.md](proof/exact_poles_bspline.md) | Exact \(\hat g(0),\hat g(1)\) for even cubic B-spline R | `** DEFINED (closed form; float-verified;` | **AuthorityEffect:** None | **Cycle:** 017 |
| [g16_exact_apriori_cert.md](proof/g16_exact_apriori_cert.md) | A priori enclosure attempt for Recipe A \(G_{16}\) (\(M | `** EXPERIMENTAL (float PSD; a priori \(n` | **AuthorityEffect:** None | **Cycle:** 021 |
| [g16_simpson_assembly_cert.md](proof/g16_simpson_assembly_cert.md) | Simpson-assembled \(G_{16}\) numerical margin (conditio | `** EXPERIMENTAL (declared \(M_4\); finit` | **AuthorityEffect:** None | **Cycle:** 024 |
| [g32_simpson_cert.md](proof/g32_simpson_cert.md) | Simpson numerical margin (conditional majorants)ificate | `** EXPERIMENTAL (declared \(M_4\); finit` | **AuthorityEffect:** None | **Cycle:** 025 |
| [g5_exact_apriori_cert.md](proof/g5_exact_apriori_cert.md) | A priori positivity certificate for Recipe A \(G_5\) (e | `** EXPERIMENTAL enclosure under declared` | **AuthorityEffect:** None | **Cycle:** 019 |
| [g64_simpson_cert.md](proof/g64_simpson_cert.md) | Simpson numerical margin (conditional majorants)ificate | `** EXPERIMENTAL (declared \(M_4\); finit` | **AuthorityEffect:** None | **Cycle:** 026 |
| [lambda_min_enclosure_g5.md](proof/lambda_min_enclosure_g5.md) | Residual-budget enclosure of \(\lambda_{\min}(G_5)\) (R | `** PARTIAL certificate (explicit \(\vare` | **AuthorityEffect:** None | **Cycle:** 007 |
| [m2_rigorous_majorant.md](proof/m2_rigorous_majorant.md) | Rigorous \(M_2\) majorant for \((\Psi\varphi)''\) on \( | `** DEFINED (Lipschitz grid certificate u` | **AuthorityEffect:** None | **Cycle:** 020 |
| [m4_sampled_not_supremum.md](proof/m4_sampled_not_supremum.md) | Sampled M4 is not a supremum certificate | `** PROOF_CANDIDATE (kill test) / program` | **AuthorityEffect:** None | **Status:** PROOF_CANDIDATE (kill test) / progr |
| [m4_terminology_sweep_pr1975.md](proof/m4_terminology_sweep_pr1975.md) | M4 terminology sweep (PR #1975 OMC) | `RECORDED` | **AuthorityEffect:** None | **Date:** 2026-08-07 |
| [nested_dyadic_model.md](proof/nested_dyadic_model.md) | Nested dyadic even cubic model (QA-24) | `** EXPERIMENTAL design test — verdict **` | **AuthorityEffect:** None | **Cycle:** 037 |
| [origin_g16_cert.md](proof/origin_g16_cert.md) | Origin-mode \(G_{16}\) numerical margin (conditional ma | `** EXPERIMENTAL (`ORIGIN_G16_REPLAY_OK_C` | **AuthorityEffect:** None | **Cycle:** 031 |
| [origin_g32_cert.md](proof/origin_g32_cert.md) | Origin-mode \(G_{32}\) numerical margin (conditional ma | `** EXPERIMENTAL (`ORIGIN_G32_REPLAY_OK_C` | **AuthorityEffect:** None | **Cycle:** 032 |
| [origin_g64_cert.md](proof/origin_g64_cert.md) | Origin-mode \(G_{64}\) numerical margin (conditional ma | `** EXPERIMENTAL (`ORIGIN_G64_REPLAY_OK_C` | **AuthorityEffect:** None | **Cycle:** 033 |
| [origin_mode_basis.md](proof/origin_mode_basis.md) | Origin-mode Recipe A basis (QA-20) | `** DEFINED + EXPERIMENTAL cert (`ORIGIN_` | **AuthorityEffect:** None | **Cycle:** 030 |
| [sharp_winfty_quadrature.md](proof/sharp_winfty_quadrature.md) | Sharp \(W_\infty\) \(t\)-quadrature (split + \(t^{-8}\) | `** DEFINED (improves Cycle 9; still forc` | **AuthorityEffect:** None | **Cycle:** 010 |
| [simpson_m4_winfty.md](proof/simpson_m4_winfty.md) | Composite Simpson \(W_\infty\) under \(M_4\) (QA-16) | `** EXPERIMENTAL (declared \(M_4\) envelo` | **AuthorityEffect:** None | **Cycle:** 023 |
| [sl02_origin_density.md](proof/sl02_origin_density.md) | SL-02-origin — Density of origin-mode splines in \(\mat | `**` | **AuthorityEffect:** None | **Cycle:** 035 (stated) / **040 (operator red-t |
| [sl03_positive_type_c2_closure.md](proof/sl03_positive_type_c2_closure.md) | SL-03 — Positive type under \(C^2\) limits | `** PROOF_CANDIDATE (classical Bochner + ` | **AuthorityEffect:** None | **Cycle:** 034 |
| [spline_density_a_n.md](proof/spline_density_a_n.md) | Spline density in \(\mathcal{A}_N\) (SL-02) | `** PROOF_CANDIDATE on corrected/restrict` | **AuthorityEffect:** None | **Cycle:** 029 |
| [t_continuity_modulus.md](proof/t_continuity_modulus.md) | Continuity modulus for the Weil functional \(T\) on fix | `** PROOF_CANDIDATE (unconditional estima` | **AuthorityEffect:** None | **Cycle:** 028 |
| [tight_weyl_polarization.md](proof/tight_weyl_polarization.md) | Tight Weyl factor for polarization-assembled Gram | `** DEFINED (structural lemma; reschedule` | **AuthorityEffect:** None | **Cycle:** 022 (QA-15) |
| [weil_criterion_finite_wn.md](proof/weil_criterion_finite_wn.md) | Exact Weil Criterion and Finite \(W_N\) (Cycle 1) | `** PARTIAL (definitions + bridge skeleto` | **AuthorityEffect:** None | **Status:** PARTIAL (definitions + bridge skele |
