# Source concordance

**AuthorityEffect:** None.

Companion to the [monograph](../paper.md). Each regular file in the reviewed edition has a corresponding entry here. The 169 original/extension pairs share one row each. The links open the surviving copy. Original bytes, including line endings, are available at [revision 365a377](https://github.com/dbccpage/omega_codex/tree/365a377bea69e144fc0ebacd21646d61a21b590b/experiments/mub_derivations). The [kit concordance](verification-kits.md) continues inside the compressed deposits.


## Original wall and Omega extension


### 1_mub_omega_extension

| Source | Contents |
| --- | --- |
| [.gitattributes](../1_mub_omega_extension/.gitattributes) | Checkout rules for byte-exact source and certificate files. |
| [.gitignore](../1_mub_omega_extension/.gitignore) | Ignore rules for local outputs. |
| [Cargo.toml](../1_mub_omega_extension/Cargo.toml) | Rust package targets and dependency declarations. |
| [PROVENANCE.md](../1_mub_omega_extension/PROVENANCE.md) | PROVENANCE — crates/mub is a QUARANTINED Apache-derived port This crate is NOT native Omega work and carries NO Omega authority. It is a line-by-line Rust port of a third party's published artifact, kept only as a reproduction / comparison… |

### 1_mub_omega_extension/cover_certificates

| Source | Contents |
| --- | --- |
| [mub6_quadrant_cell_vector_cover_20260728.json](../1_mub_omega_extension/cover_certificates/mub6_quadrant_cell_vector_cover_20260728.json) | COMPLETE local vector-level exclusion on the stated cell: no fourth mutually unbiased VECTOR exists for the canonical triple inside that cell. |

### 1_mub_omega_extension/docs

| Source | Contents |
| --- | --- |
| [artifact_manifest.md](../1_mub_omega_extension/docs/artifact_manifest.md) | MUB Artifact Manifest This crate separates two lanes: apache_verifier: Apache-derived exact verifier surfaces and loaded certificate replay. omega_native: clean-room carrier declarations, primitive maps, and scope |
| [deep_run_ledgers.md](../1_mub_omega_extension/docs/deep_run_ledgers.md) | MUB Deep-Run Ledgers These ledgers bind the current run to unified_mub_prompt.md. They summarize what is executable in Rust and what remains only a candidate obligation. 1. Encyclopedia Pull Report Local search of… |
| [deep_run_report.md](../1_mub_omega_extension/docs/deep_run_report.md) | MUB Deep-Run Report Contract Executable target: cargo run -p mub --bin mub_deep_run -- --crate-root &lt;omega_engine/crates/mub The command emits JSON from mub::deep_run::run_deep_mub. The report is the current terminalization surface for the… |
| [deep_run_terminalization_ledger.md](../1_mub_omega_extension/docs/deep_run_terminalization_ledger.md) | Deep MUB Run Terminalization Ledger This ledger records the current autonomous run boundary. Executable report: cargo run -p mub --bin mub_deep_run -- --crate-root &lt;omega_engine/crates/mub The report currently emits terminal state… |
| [mub_first_run_A_F.md](../1_mub_omega_extension/docs/mub_first_run_A_F.md) | MUB First Run A-F Primitive Map Scope: first run only. This is a PrimitiveDifference map and obstruction ledger, not a terminalization run and not a general MUB(N) theorem. A. MUB Formulation Declaration Primary formulation: pinned triple… |

### 1_mub_omega_extension/mub_d10_wall

| Source | Contents |
| --- | --- |
| [.gitignore](../1_mub_omega_extension/mub_d10_wall/.gitignore) | Ignore rules for local outputs. |
| [cerebras_v001.py](../1_mub_omega_extension/mub_d10_wall/cerebras_v001.py) | Python replay or fixture. |
| [d10_census_receipt.py](../1_mub_omega_extension/mub_d10_wall/d10_census_receipt.py) | Emit a committed machine receipt for the d=10 full single-qudit Clifford census. |
| [d10_census_verify.py](../1_mub_omega_extension/mub_d10_wall/d10_census_verify.py) | Decisive check of the full-Clifford census antiunitary hit, HIGH-PRECISION v*. |
| [d10_findings_for_noah.md](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/FINDINGS.md) | d = 10 MUB wall — corrected status after full Clifford census This note supersedes the earlier draft titled "a structural no-go for the easy closed form." The high-precision wall value survived independent reproduction; the claimed trivial… |
| [d10_full_clifford_census.py](../1_mub_omega_extension/mub_d10_wall/d10_full_clifford_census.py) | Full single-qudit Clifford stabilizer census of the d=10 maximizer. |
| [d10_full_stabilizer.py](../1_mub_omega_extension/mub_d10_wall/d10_full_stabilizer.py) | Full stabilizer of the d=10 maximizer: unitary AND antiunitary. |
| [d10_phase_a.py](../1_mub_omega_extension/mub_d10_wall/d10_phase_a.py) | Phase A of the d=10 MUB wall closed-form attack. |
| [d10_pslq2.py](../1_mub_omega_extension/mub_d10_wall/d10_pslq2.py) | d=10 wall: aggressive PSLQ strike #2. |
| [d10_real_locus_resolve.py](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/d10_real_locus_resolve.py) | Real-locus re-solve of the d=10 maximizer via the antiunitary Clifford involution K = conj o U (K^2 = +I), found by the full-Clifford census. |
| [d10_reflection.py](../1_mub_omega_extension/mub_d10_wall/d10_reflection.py) | Historical broad stabilizer search for the d=10 maximizer. |
| [d10_scale_digits.py](../1_mub_omega_extension/mub_d10_wall/d10_scale_digits.py) | Scale W_10 up the precision ladder (for fun): how many digits can Python hold? |
| [d10_stabilizer.py](../1_mub_omega_extension/mub_d10_wall/d10_stabilizer.py) | Historical Weyl-Heisenberg stabilizer probe for the d=10 maximizer. |
| [d10_symmetry.py](../1_mub_omega_extension/mub_d10_wall/d10_symmetry.py) | Step 9 (operator/operad/symmetry) for the d=10 wall, done structurally. |
| [d10_symmetry_characterize.py](../1_mub_omega_extension/mub_d10_wall/d10_symmetry_characterize.py) | Characterize the antiunitary Clifford symmetry that fixes the d=10 maximizer. |

### 1_mub_omega_extension/mub_d10_wall/evidence

| Source | Contents |
| --- | --- |
| [d10_clifford_census_20260728.json](../1_mub_omega_extension/mub_d10_wall/evidence/d10_clifford_census_20260728.json) | Full single-qudit Cl(2)xCl(5) Clifford census of the d=10 wall maximizer v*, decided with a high-precision v*. |
| [d10_phase_a_460_20260620.json](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/evidence/d10_phase_a_460_20260620.json) | Recorded data. Fields include dps, stationarity_residual, W_120, mu_120, lam_plus_80, lam_minus_80, schmidt_det_80, schmidt_disc_80, abs_err_vs_noah_W. |

### 1_mub_omega_extension/mub_d10_wall/share

| Source | Contents |
| --- | --- |
| [d10_wall_extension_for_noah_20260620.zip](../1_mub_omega_extension/mub_d10_wall/share/d10_wall_extension_for_noah_20260620.zip) | Verification package. See the kit concordance for member documents and programs. |

### 1_mub_omega_extension/mub_d10_wall/share/d10_wall_extension_for_noah_20260620

| Source | Contents |
| --- | --- |
| [CLAIM_PACKET.md](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/CLAIM_PACKET.md) | d=10 Wall Claim Packet Status: shareable obstruction-discipline packet Scope: canonical dimension-10 product triple {Z2 x Z5, X2 x Q0, Y2 x Q1}. This packet is a claim-boundary and replay guide. It is not a proof system and |
| [FINDINGS.md](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/FINDINGS.md) | d = 10 MUB wall — corrected status after full Clifford census This note supersedes the earlier draft titled "a structural no-go for the easy closed form." The high-precision wall value survived independent reproduction; the claimed trivial… |
| [README.md](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/README.md) | d=10 MUB Wall Extension Pack Standalone Python extension notes and scripts for the canonical dimension-10 MUB wall experiment. Baseline reference: Zenodo record: 20682233 |
| [SHA256SUMS.txt](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/SHA256SUMS.txt) | Published file-integrity digests. |
| [d10_census_verify.py](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/d10_census_verify.py) | Decisive check of the full-Clifford census antiunitary hit, HIGH-PRECISION v*. |
| [d10_full_clifford_census.py](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/d10_full_clifford_census.py) | Full single-qudit Clifford stabilizer census of the d=10 maximizer. |
| [d10_phase_a.py](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/d10_phase_a.py) | Phase A of the d=10 MUB wall closed-form attack. |
| [d10_real_locus_resolve.py](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/d10_real_locus_resolve.py) | Real-locus re-solve of the d=10 maximizer via the antiunitary Clifford involution K = conj o U (K^2 = +I), found by the full-Clifford census. |
| [d10_symmetry_characterize.py](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/d10_symmetry_characterize.py) | Characterize the antiunitary Clifford symmetry that fixes the d=10 maximizer. |
| [requirements.txt](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/requirements.txt) | Python replay dependencies. |

### 1_mub_omega_extension/mub_d10_wall/share/d10_wall_extension_for_noah_20260620/evidence

| Source | Contents |
| --- | --- |
| [d10_phase_a_460_20260620.json](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/evidence/d10_phase_a_460_20260620.json) | Recorded data. Fields include dps, stationarity_residual, W_120, mu_120, lam_plus_80, lam_minus_80, schmidt_det_80, schmidt_disc_80, abs_err_vs_noah_W. |

### 1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724

| Source | Contents |
| --- | --- |
| [CITATION.md](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/CITATION.md) | Citation Baseline (please continue to cite) Erlwein / Invariant Systems (2026). The exact fourth-vector feasibility wall of the canonical MUB triple in dimension six. Zenodo. DOI: 10.5281/zenodo.20682233. |
| [NOTICE.md](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/NOTICE.md) | NOTICE Upstream MUB(6) wall artifact line: Copyright (c) 2026 Invariant Systems. License: Apache-2.0 (code), CC BY 4.0 (docs) as published on Zenodo 20682233. Extension scripts and 460 dps receipts in this pack: provided under Apache-2.0 for… |
| [README.md](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/README.md) | MUB wall upgrade pack for Invariant Systems (2026-07-24) Audience: Noah Erlwein / Invariant Systems Baseline: Zenodo record 20682233, DOI 10.5281/zenodo.20682233 License: Code Apache-2.0; docs CC BY 4.0 where upstream used that split… |
| [SHA256SUMS.txt](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/SHA256SUMS.txt) | Published file-integrity digests. |
| [baseline_pointer.md](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/baseline_pointer.md) | Baseline pointer All numeric claims in this upgrade pack are extensions of that baseline, not independent discovery of your d=6 wall theorem. |

### 1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/claim_packet

| Source | Contents |
| --- | --- |
| [CLAIM_BOUNDARY.md](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/claim_packet/CLAIM_BOUNDARY.md) | Claim boundary — d=10 extension (this pack) Asserted (evidence) 1. High-precision critical value / lower-bound witness at dps = 460. 2. Stationarity residual on the order of \(10^{-462}\) (see receipt). 3. Agreement with the baseline… |
| [MECHANISM_INVENTORY.md](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/claim_packet/MECHANISM_INVENTORY.md) | Mechanism inventory template (public-safe) Use this table on any experimental claim packet so precision work cannot silently upgrade into a theorem. Instantiation for this pack’s d=10 critical value |

### 1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension

| Source | Contents |
| --- | --- |
| [CLAIM_PACKET.md](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/CLAIM_PACKET.md) | d=10 Wall Claim Packet Status: shareable obstruction-discipline packet Scope: canonical dimension-10 product triple {Z2 x Z5, X2 x Q0, Y2 x Q1}. This packet is a claim-boundary and replay guide. It is not a proof system and |
| [FINDINGS.md](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/FINDINGS.md) | d = 10 MUB wall — corrected status after full Clifford census This note supersedes the earlier draft titled "a structural no-go for the easy closed form." The high-precision wall value survived independent reproduction; the claimed trivial… |
| [README.md](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/README.md) | d=10 MUB Wall Extension Pack Standalone Python extension notes and scripts for the canonical dimension-10 MUB wall experiment. Baseline reference: Zenodo record: 20682233 |
| [SHA256SUMS.txt](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/SHA256SUMS.txt) | Published file-integrity digests. |
| [d10_census_verify.py](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/d10_census_verify.py) | Decisive check of the full-Clifford census antiunitary hit, HIGH-PRECISION v*. |
| [d10_full_clifford_census.py](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/d10_full_clifford_census.py) | Full single-qudit Clifford stabilizer census of the d=10 maximizer. |
| [d10_phase_a.py](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/d10_phase_a.py) | Phase A of the d=10 MUB wall closed-form attack. |
| [d10_real_locus_resolve.py](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/d10_real_locus_resolve.py) | Real-locus re-solve of the d=10 maximizer via the antiunitary Clifford involution K = conj o U (K^2 = +I), found by the full-Clifford census. |
| [d10_symmetry_characterize.py](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/d10_symmetry_characterize.py) | Characterize the antiunitary Clifford symmetry that fixes the d=10 maximizer. |
| [requirements.txt](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/requirements.txt) | Python replay dependencies. |

### 1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/evidence

| Source | Contents |
| --- | --- |
| [d10_phase_a_460_20260620.json](../1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/evidence/d10_phase_a_460_20260620.json) | Recorded data. Fields include dps, stationarity_residual, W_120, mu_120, lam_plus_80, lam_minus_80, schmidt_det_80, schmidt_disc_80, abs_err_vs_noah_W. |

### 1_mub_omega_extension/public-export

| Source | Contents |
| --- | --- |
| [00_README.pdf](../1_mub_omega_extension/public-export/00_README.pdf) | Reader’s introduction to the original wall paper, its artifact and the verification route. |
| [CITATION.pdf](../1_mub_omega_extension/public-export/CITATION.pdf) | Citation and licensing metadata for the original wall calculation and its software. |
| [LICENSE](../1_mub_omega_extension/public-export/LICENSE) | Software and documentation licensing. |
| [Makefile](../1_mub_omega_extension/public-export/Makefile) | Named replay targets for the public verification package. |
| [README.md](../1_mub_omega_extension/public-export/README.md) | MUB(6) projector-polytope artifacts. Sections include Core verification path, Layout, Path convention, Module inventory, How to run, Long runs and the shipped artifacts. |
| [SHA256SUMS](../1_mub_omega_extension/public-export/SHA256SUMS) | Published file-integrity digests. |
| [VERIFYING.pdf](../1_mub_omega_extension/public-export/VERIFYING.pdf) | Short verification sequence for the witness, positive certificate and file digests. |
| [mub6-wall-paper-v1.pdf](../1_mub_omega_extension/public-export/mub6-wall-paper-v1.pdf) | Original wall paper, including the sharp canonical wall, product ceiling, symmetry, certificate, and comparison dimensions. |
| [verify_global_certificate.py](../1_mub_omega_extension/public-export/verify_global_certificate.py) | Minimal INDEPENDENT verifier for the d=6 global-wall exact certificate. |

### 1_mub_omega_extension/public-export/docs

| Source | Contents |
| --- | --- |
| [D6_WALL_EXTREMAL_FAMILY.md](../1_mub_omega_extension/public-export/docs/D6_WALL_EXTREMAL_FAMILY.md) | The d=6 Closed Form W = (88 + 3√6)/100 Is Attained Exactly. Sections include Statement, The witness, Exact verification (no floats, no simplifier trust), Corollaries and structure, Discovery provenance (how the numbers were found), Open… |
| [ICHING_GO_BOARDS.md](../1_mub_omega_extension/public-export/docs/ICHING_GO_BOARDS.md) | Go on the I Ching Board: the Two-Board Frame for MUB(6). Sections include The thesis, Board A — IChingGo-8: the solved game, Board B — MUBGo-6: the broken board, The fourth stone, The dictionary (sharpened by the rounds), Honest scope. |
| [PRODUCT_CEILING_LAW.md](../1_mub_omega_extension/public-export/docs/PRODUCT_CEILING_LAW.md) | The Product-Ceiling Law: f_prod = (d − a)/(d − 1). Sections include Setting, Lemma 1 (the feasibility identity), Lemma 2 (the tiling/purity identity, self-contained), Theorem (product ceiling), Proof, Checks. |
| [UNALIGNED_CEILING_NOTE.md](../1_mub_omega_extension/public-export/docs/UNALIGNED_CEILING_NOTE.md) | The Unaligned Product Ceiling: conditioning does not move (d − a)/(d − 1). Sections include Setting, Theorem (conditioned-product ceiling), Proof, Corollary (T1: exact ceiling 4/5, finite attainment), Remarks. |

### 1_mub_omega_extension/public-export/evidence

| Source | Contents |
| --- | --- |
| [d10-wall-closed-form-hunt-2026-06-11.json](../1_mub_omega_extension/public-export/evidence/d10-wall-closed-form-hunt-2026-06-11.json) | invariant_systems.mub6_d10_wall_closed_form_hunt.v1. Fields include schema, created_at, seed, room, prior_reference, float64_stage, mp_stage, pslq, bonus_high_degree_minpoly_W. |
| [d12-d24-closed-form-hunt-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/d12-d24-closed-form-hunt-2026-06-12.json) | invariant_systems.mub6_d12_d24_closed_form_hunt.v1. Fields include schema, created_at, seed, prior_reference, pipeline, rooms, cross_room, closed_form_found, non_claims. |
| [d16-room-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/d16-room-2026-06-12.json) | invariant_systems.mub6_d16_room_scan.v1. Fields include schema, created_at, d, construction, self_dual_basis_correction, ambient_dim, rooms, runtime_seconds, non_claims. |
| [d24-aligned-product-room-2026-06-11.json](../1_mub_omega_extension/public-export/evidence/d24-aligned-product-room-2026-06-11.json) | invariant_systems.mub6_d24_aligned_product_room.v1. Fields include schema, created_at, room, law, law_test, entangled_wall, prefix_doors, seeds, non_claims. |
| [d6-spectraplex-shadow-exact-2026-06-11.json](../1_mub_omega_extension/public-export/evidence/d6-spectraplex-shadow-exact-2026-06-11.json) | invariant_systems.mub6_d6_spectraplex_shadow_exact.v1. Fields include schema, created_at, results, verification, non_claims. |
| [d6-stabilizer-orbit-census-2026-06-11.json](../1_mub_omega_extension/public-export/evidence/d6-stabilizer-orbit-census-2026-06-11.json) | invariant_systems.mub6_d6_stabilizer_orbit_census.v1. Fields include schema, created_at, seed, wall, group, antiunitary, orbit, completeness, structure. |
| [d6-w-prime-galois-shadow-2026-06-11.json](../1_mub_omega_extension/public-export/evidence/d6-w-prime-galois-shadow-2026-06-11.json) | invariant_systems.mub6_d6_w_prime_galois_shadow.v1. Fields include schema, created_at, results, verification, non_claims. |
| [d6-wall-attainment-exact-2026-06-11.json](../1_mub_omega_extension/public-export/evidence/d6-wall-attainment-exact-2026-06-11.json) | attainment: max feasibility after the d=6 triple {Z2xZ3, X2xQ0, Y2xQ1} is &gt;= (88+3*sqrt(6))/100, witnessed by an explicit algebraic vector. This module proves the lower-bound (attainment) half only; the matching global upper bound max f &lt;= W… |
| [d6-wall-hessian-study-2026-06-11.json](../1_mub_omega_extension/public-export/evidence/d6-wall-hessian-study-2026-06-11.json) | invariant_systems.mub6_d6_wall_hessian_study.v1. Fields include schema, created_at, method, round1_bug_resolution, critical_points, non_claims. |
| [d6-wall-local-certificate-2026-06-11.json](../1_mub_omega_extension/public-export/evidence/d6-wall-local-certificate-2026-06-11.json) | f(u) &lt; W = (88+3*sqrt6)/100 for every unit u with 0 &lt; arccos\|&lt;u, v*&gt;\| &lt;= 111/12640 (= 111/12640 rad; closed ball via strictly positive LDL pivots =&gt; B - eps*I positive DEFINITE =&gt; strict Hessian inequality at the endpoint) |
| [degree6-refutation-exact-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/degree6-refutation-exact-2026-06-12.json) | invariant_systems.mub6_degree6_refutation_exact.v1. Fields include schema, created_at, seed, stages_completed, setup, elapsed_seconds, degree4, degree6, non_claims. |
| [global-wall-exact-certificate-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/global-wall-exact-certificate-2026-06-12.json) | for all v in C^6: sum_j (\|&lt;w_j,v&gt;\|^2 - \|v\|^2/6)^2 &gt;= c\|v\|^4 |
| [global-wall-exact-run-log-2026-06-12.txt](../1_mub_omega_extension/public-export/evidence/global-wall-exact-run-log-2026-06-12.txt) | STAGE 1 — exact group + exact O_g cache STAGE 2 — exact invariant generating set (group averages) STAGE 3 — exact constraint rows (identity transport) + exact RHS c_L rows 0/330 t=0s c_L rows 60/330 t=9s |
| [iching-weyl-boards-2026-06-11.json](../1_mub_omega_extension/public-export/evidence/iching-weyl-boards-2026-06-11.json) | invariant_systems.mub6_iching_weyl_boards.v1. Fields include schema, created_at, board_a, board_b_combinatorial, board_b_spectral, crt_bridge, go_reading, non_claims. |
| [lift-law-lemma-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/lift-law-lemma-2026-06-12.json) | invariant_systems.mub6_lift_law_lemma.v1. Fields include schema, created_at, seed, mechanism, proven, conjectured, exact_stage, float64_stage, mp_stage. |
| [product-ceiling-law-verification-2026-06-11.json](../1_mub_omega_extension/public-export/evidence/product-ceiling-law-verification-2026-06-11.json) | invariant_systems.mub6_product_ceiling_law_verification.v1. Fields include schema, created_at, law, rooms, all_pass, non_claims. |
| [projector-polytope-game-round-6-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/projector-polytope-game-round-6-2026-06-12.json) | invariant_systems.mub6_projector_polytope_game_round.v2_k4_loop. Fields include status_note, schema, created_at, round, loop_shape, cores, collapse, non_claims. |
| [projector-polytope-game-round-7-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/projector-polytope-game-round-7-2026-06-12.json) | invariant_systems.mub6_projector_polytope_game_round.v2_k4_loop. Fields include schema, created_at, round, loop_shape, cores, collapse, non_claims. |
| [projector-polytope-game-round-8-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/projector-polytope-game-round-8-2026-06-12.json) | invariant_systems.mub6_projector_polytope_game_round.v2_k4_loop. Fields include schema, created_at, round, loop_shape, cores, non_claims. |
| [projector-polytope-game-rounds-9-11-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/projector-polytope-game-rounds-9-11-2026-06-12.json) | invariant_systems.mub6_projector_polytope_game_round.v2_k4_loop. Fields include schema, created_at, rounds, headline, chain, verification_status, operator_directives, non_claims. |
| [projector-polytope-invariants-2026-06-11.json](../1_mub_omega_extension/public-export/evidence/projector-polytope-invariants-2026-06-11.json) | invariant_systems.mub6_projector_polytope_invariants.v1. Fields include schema, created_at, law, method, rooms, non_claims. |
| [projector-polytope-symmetry-orbit-2026-06-11.json](../1_mub_omega_extension/public-export/evidence/projector-polytope-symmetry-orbit-2026-06-11.json) | invariant_systems.mub6_projector_polytope_symmetry_orbit.v1. Fields include schema, created_at, cycler_word, u_cubed_structure, u_projective_order, newton_polish, symmetry, extremal_cubic, witness_hints_mag2_fits. |
| [round7-profile-lift-algebra-2026-06-11.json](../1_mub_omega_extension/public-export/evidence/round7-profile-lift-algebra-2026-06-11.json) | invariant_systems.mub6_round7_profile_lift_algebra.v1. Fields include schema, created_at, inputs, profile_lift, profile_defects, defect_algebra, negative_control, proof_obligation_next, non_claims. |
| [sos-global-scout-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/sos-global-scout-2026-06-12.json) | invariant_systems.mub6_sos_global_scout.v1. Fields include schema, created_at, seed, wall, objective, stages_completed, setup, elapsed_seconds, stage1_dimension_count. |
| [t1-exact-attainment-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/t1-exact-attainment-2026-06-12.json) | attainment: max feasibility after the McNulty-Weigert indirect product triple T1 (arXiv:1111.3632 Eq. 40) is &gt;= (1163+38*sqrt(3))/1265, witnessed by an explicit algebraic vector (in fact two Galois-conjugate ones); equality with the sampled… |
| [t1-wall-study-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/t1-wall-study-2026-06-12.json) | invariant_systems.mub6_t1_wall_study.v1. Fields include schema, created_at, seed, room, t1_verification, float64_stage, mp_stage, t0_comparison, product_ceiling_question. |
| [transport-closure-exact-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/transport-closure-exact-2026-06-12.json) | invariant_systems.mub6_transport_closure_exact.v1. Fields include schema, created_at, purpose, upstream, stages_completed, stage1_group, elapsed_seconds, stage2_ztilde_transport, stage4_dim_inv. |
| [transport-closure-run-log-2026-06-12.txt](../1_mub_omega_extension/public-export/evidence/transport-closure-run-log-2026-06-12.txt) | STAGE 1 — exact group BFS (phase-invariant fingerprints) + generator facts STAGE 2 — deterministic ztilde transport for the generators (2,2) determining set: rank mod 67108439 = 441/441 gen 5: d*ztilde(Tu) == O ztilde(u) at 441/441 pts… |
| [unaligned-product-ceiling-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/unaligned-product-ceiling-2026-06-12.json) | invariant_systems.mub6_unaligned_product_ceiling.v1. Fields include schema, created_at, seed, statement, exact_stage, float64_stage, round6_comparison, consequence, non_claims. |
| [verify-global-certificate-postfreeze-rerun-2026-06-12.txt](../1_mub_omega_extension/public-export/evidence/verify-global-certificate-postfreeze-rerun-2026-06-12.txt) | == post-freeze rerun: clean unpack of the exported bundle == == bundle as shipped; verifier + Q + witness hashes match SHA256SUMS == python3 verify_global_certificate.py == MUB6 global-wall certificate: INDEPENDENT verification ==… |
| [verify-global-certificate-run-log-2026-06-12.txt](../1_mub_omega_extension/public-export/evidence/verify-global-certificate-run-log-2026-06-12.txt) | == MUB6 global-wall certificate: INDEPENDENT verification == stdlib-only; no construction code imported; Q is LOADED, never rebuilt. worst margin at row 23: exact F4 element with component bit-lengths \[7027, 7027, 7025, 7024\]; certified… |
| [xspace-level2-certificate-2026-06-12.json](../1_mub_omega_extension/public-export/evidence/xspace-level2-certificate-2026-06-12.json) | invariant_systems.mub6_xspace_level2_certificate.v1. Fields include schema, created_at, seed, rng_streams, wall, target, stages_completed, setup, elapsed_seconds. |

### 1_mub_omega_extension/public-export/lean

| Source | Contents |
| --- | --- |
| [AxiomAudit.lean](../1_mub_omega_extension/public-export/lean/AxiomAudit.lean) | Formal source or executable replay. |
| [Mub6Lemmas.lean](../1_mub_omega_extension/public-export/lean/Mub6Lemmas.lean) | Formal source or executable replay. |
| [README.md](../1_mub_omega_extension/public-export/lean/README.md) | mub6-lemmas — kernel-checked finite lemmas for the MUB(6) obstruction line Lifts the combinatorial spine of the MUB(6) theorem ledger from Python-checked evidence artifacts to Lean 4 theorems checked by the kernel. lake build Mub6Lemmas on… |
| [lake-manifest.json](../1_mub_omega_extension/public-export/lean/lake-manifest.json) | Lake dependency manifest. |
| [lakefile.lean](../1_mub_omega_extension/public-export/lean/lakefile.lean) | Formal source or executable replay. |
| [lean-toolchain](../1_mub_omega_extension/public-export/lean/lean-toolchain) | Pinned Lean toolchain. |

### 1_mub_omega_extension/public-export/lean/Mub6Lemmas

| Source | Contents |
| --- | --- |
| [CatalogIncidence.lean](../1_mub_omega_extension/public-export/lean/Mub6Lemmas/CatalogIncidence.lean) | Declarations include Mub6.Catalog, bases, productVectors, isProductVector, basis, interCount, productBases. |
| [IChingBoardCap.lean](../1_mub_omega_extension/public-export/lean/Mub6Lemmas/IChingBoardCap.lean) | Declarations include Mub6.IChing, px, pz, smul, orderOf, points, order6_count. |
| [RookBound.lean](../1_mub_omega_extension/public-export/lean/Mub6Lemmas/RookBound.lean) | Declarations include Mub6.Rook, rows, cols, choose2, popcount, rowCount, colCount. |
| [WordCount.lean](../1_mub_omega_extension/public-export/lean/Mub6Lemmas/WordCount.lean) | Declarations include Mub6.WordCount, succs, count3Cycles, entangledInterior, tensorGridBoundary, nonGridOrigin, nonGridAxis. |

### 1_mub_omega_extension/public-export/python

| Source | Contents |
| --- | --- |
| [mub6_d10_wall_closed_form_hunt.py](../1_mub_omega_extension/public-export/python/mub6_d10_wall_closed_form_hunt.py) | ~10–60 min · d10-wall-closed-form-hunt-2026-06-11.json |
| [mub6_d12_d24_closed_form_hunt.py](../1_mub_omega_extension/public-export/python/mub6_d12_d24_closed_form_hunt.py) | ~10–60 min · d12-d24-closed-form-hunt-2026-06-12.json |
| [mub6_d16_room_scan.py](../1_mub_omega_extension/public-export/python/mub6_d16_room_scan.py) | the d = 16 board room (round 10): 17 MUBs via the general dual-basis symplectic spread over GF(16), exact 255-dimensional tiling (residual 0) · exact chain + float |
| [mub6_d24_aligned_product_room.py](../1_mub_omega_extension/public-export/python/mub6_d24_aligned_product_room.py) | ~10–60 min · d24-aligned-product-room-2026-06-11.json |
| [mub6_d6_spectraplex_shadow_exact.py](../1_mub_omega_extension/public-export/python/mub6_d6_spectraplex_shadow_exact.py) | two exact results on the wall eigenspace E (the dim-3 cycler eigenspace): spectraplex shadow of the witness · exact |
| [mub6_d6_stabilizer_orbit_census.py](../1_mub_omega_extension/public-export/python/mub6_d6_stabilizer_orbit_census.py) | ~10–60 min · d6-stabilizer-orbit-census-2026-06-11.json |
| [mub6_d6_w_prime_galois_shadow.py](../1_mub_omega_extension/public-export/python/mub6_d6_w_prime_galois_shadow.py) | Galois transport σ₇ of the witness; the second critical value W′ and its transported moduli · exact |
| [mub6_d6_wall_attainment_exact.py](../1_mub_omega_extension/public-export/python/mub6_d6_wall_attainment_exact.py) | Theorem. The explicit algebraic witness v\* attains W = (88+3√6)/100 after the canonical triple (18 overlap identities, democratic counts, W) · exact |
| [mub6_d6_wall_hessian_study.py](../1_mub_omega_extension/public-export/python/mub6_d6_wall_hessian_study.py) | 60-digit Hessian of f on the CP⁵ tangent at both exact critical points (signature, nondegeneracy) · 60-digit (needs mpmath) |
| [mub6_d6_wall_local_certificate.py](../1_mub_omega_extension/public-export/python/mub6_d6_wall_local_certificate.py) | Theorem (local certificate). f(u) &lt; W for every unit u with 0 &lt; θ(u, v*) ≤ r₀ = 111/12640 (round-6 widening, ×3.19 over the original 37/13440; closed ball via strictly positive interval-LDL pivots), by exact rational interval arithmetic ·… |
| [mub6_degree6_refutation_exact.py](../1_mub_omega_extension/public-export/python/mub6_degree6_refutation_exact.py) | &gt; 5 min · degree6-refutation-exact-2026-06-12.json |
| [mub6_global_wall_exact_certificate.py](../1_mub_omega_extension/public-export/python/mub6_global_wall_exact_certificate.py) | ~20 min · global-wall-exact-certificate-2026-06-12.json + run log |
| [mub6_gw_exact_basis.py](../1_mub_omega_extension/public-export/python/mub6_gw_exact_basis.py) | Exact invariant basis of Sym(441)^G by group-averaging sparse seeds. |
| [mub6_gw_exact_core.py](../1_mub_omega_extension/public-export/python/mub6_gw_exact_core.py) | Exact-arithmetic core for the global-wall exact certificate (round 9). |
| [mub6_gw_exact_group.py](../1_mub_omega_extension/public-export/python/mub6_gw_exact_group.py) | Exact 432-element symmetry group and its exact 441x441 ztilde action. |
| [mub6_gw_psd.py](../1_mub_omega_extension/public-export/python/mub6_gw_psd.py) | Exact PSD certification and final exact checks for the global wall. |
| [mub6_gw_solve.py](../1_mub_omega_extension/public-export/python/mub6_gw_solve.py) | Exact affine system (identity + pinning) and the interior float solve. |
| [mub6_gw_stages_f4.py](../1_mub_omega_extension/public-export/python/mub6_gw_stages_f4.py) | F4-formulation solve stages for the global-wall exact certificate. |
| [mub6_gw_transport.py](../1_mub_omega_extension/public-export/python/mub6_gw_transport.py) | Exact (4,4)-form coefficient transport for the global-wall certificate. Both sides of the certificate identity are bidegree-(4,4) forms on C^6, written as Hermitian coefficient matrices on Sym^4(C^6) (dim 126): |
| [mub6_gw_witness.py](../1_mub_omega_extension/public-export/python/mub6_gw_witness.py) | Exact witness ztilde vector z* in E8 = Q(sqrt2,sqrt3,sqrt5) (real, deg 8). |
| [mub6_iching_weyl_boards.py](../1_mub_omega_extension/public-export/python/mub6_iching_weyl_boards.py) | the two-board frame: the F₂⁶ hexagram board (Board A) and the Z₆² Weyl board (Board B — 12 full lines, almost-disjoint cap at 3, 24 maximal triples, CRT factorization) · exact (+ kernel companion lean/Mub6Lemmas/IChingBoardCap.lean) |
| [mub6_lift_law_lemma.py](../1_mub_omega_extension/public-export/python/mub6_lift_law_lemma.py) | Lemma (round 7). the lift law is stabilizer-code compression: the d12→d24 profile lift explained structurally (referee: sound with fixes, applied) · exact + float |
| [mub6_product_ceiling_law_verifier.py](../1_mub_omega_extension/public-export/python/mub6_product_ceiling_law_verifier.py) | the product-ceiling law f_prod = (d−a)/(d−1): attainment / ceiling / identity-residual checks per room · float (law exact in the aligned model) |
| [mub6_projector_polytope_invariants.py](../1_mub_omega_extension/public-export/python/mub6_projector_polytope_invariants.py) | the projector-polytope frame: MUB chains for d = 2…16 (incl. the complete GF(8) chain at d = 8 and, since round 10, the general dual-basis symplectic-spread chain at d = 16), residual spans and sampled per-room walls · float + exact chain… |
| [mub6_projector_polytope_wall_study.py](../1_mub_omega_extension/public-export/python/mub6_projector_polytope_wall_study.py) | ~10–60 min · none — regenerate if wanted |
| [mub6_round7_profile_lift_algebra.py](../1_mub_omega_extension/public-export/python/mub6_round7_profile_lift_algebra.py) | the profile-lift algebra deriving the 11/23 defect identity from the d12→d24 profile lift (consumes the two hunt artifacts) · exact (100-digit Decimal) |
| [mub6_sos_global_scout.py](../1_mub_omega_extension/public-export/python/mub6_sos_global_scout.py) | degree-4 SOS feasibility scout for W − f: the certificate map that located the obstruction (round 7) · float |
| [mub6_symmetry_orbit_study.py](../1_mub_omega_extension/public-export/python/mub6_symmetry_orbit_study.py) | order-3 ray-set cycler U = C⊗V of the canonical triple, exact permutation of the 18 projectors, orbit decomposition, Newton polish of the maximizer · exact permutation + float polish |
| [mub6_t1_exact_attainment.py](../1_mub_omega_extension/public-export/python/mub6_t1_exact_attainment.py) | Theorem (round 7). the explicit algebraic witness attains W(T1) exactly (referee: sound, zero blockers; includes the in-module non-square certificate) · exact |
| [mub6_t1_wall_study.py](../1_mub_omega_extension/public-export/python/mub6_t1_wall_study.py) | ~10–60 min · t1-wall-study-2026-06-12.json |
| [mub6_transport_closure_exact.py](../1_mub_omega_extension/public-export/python/mub6_transport_closure_exact.py) | ~37 min · transport-closure-exact-2026-06-12.json + run log |
| [mub6_unaligned_product_ceiling.py](../1_mub_omega_extension/public-export/python/mub6_unaligned_product_ceiling.py) | Theorem (conditioned product ceiling, round 7). the (d−a)/(d−1) ceiling holds without the alignment hypothesis; exact T1 attainment over Q(i,√2,√3); companion note docs/UNALIGNED_CEILING_NOTE.md · exact |
| [mub6_xspace_level2_certificate.py](../1_mub_omega_extension/public-export/python/mub6_xspace_level2_certificate.py) | &gt; 5 min · xspace-level2-certificate-2026-06-12.json |

### 1_mub_omega_extension/public-export/tests

| Source | Contents |
| --- | --- |
| [test_mub6_d6_round3_exact_modules.py](../1_mub_omega_extension/public-export/tests/test_mub6_d6_round3_exact_modules.py) | Python routines include test_spectraplex_shadow_exact_full_verification, test_w_prime_galois_shadow_full_verification, test_gf8_chain_verified. |
| [test_mub6_d6_round4_modules.py](../1_mub_omega_extension/public-export/tests/test_mub6_d6_round4_modules.py) | Python routines include test_local_certificate_full_rigorous_run, test_local_certificate_evidence_records_round4_1_widening, test_interval_arithmetic_primitives, test_heavy_numeric_modules_compile_and_evidence_exists. |
| [test_mub6_d6_wall_attainment_exact.py](../1_mub_omega_extension/public-export/tests/test_mub6_d6_wall_attainment_exact.py) | Python routines include test_cyclotomic_field_arithmetic, test_profile_symmetric_functions_exact, test_witness_moduli_and_denestings_exact, test_full_exact_attainment_verification. |
| [test_mub6_iching_weyl_boards.py](../1_mub_omega_extension/public-export/tests/test_mub6_iching_weyl_boards.py) | Python routines include test_board_a_partition_exact, test_board_b_combinatorics_exact, test_full_boards_run. |
| [test_mub6_round6_wall_ladders.py](../1_mub_omega_extension/public-export/tests/test_mub6_round6_wall_ladders.py) | Python routines include test_round6_ladder_modules_compile, test_t1_wall_closed_form_artifact, test_d12_d24_defect_relation_artifact, test_d10_closed_form_miss_is_not_qutrit_defect_ladder. |
| [test_mub6_round7_profile_lift_algebra.py](../1_mub_omega_extension/public-export/tests/test_mub6_round7_profile_lift_algebra.py) | Python routines include test_round7_profile_lift_algebra_module_builds_receipt, test_round7_profile_lift_algebra_evidence_artifact. |

### 1_mub_omega_extension/src

| Source | Contents |
| --- | --- |
| [apache_verifier.rs](../1_mub_omega_extension/src/apache_verifier.rs) | Apache-derived verifier lane. This lane contains the Rust verifier surfaces that are derived from the Apache-2.0 MUB(6) artifact bundle. Omega-native carrier declarations live in the separate omega_mub crate (omega_mub::omega_native) and… |
| [artifact_manifest.rs](../1_mub_omega_extension/src/artifact_manifest.rs) | Artifact manifest and replay target gate for the MUB(6) wall verifier. |
| [d10_extension.rs](../1_mub_omega_extension/src/d10_extension.rs) | Shareable d=10 extension receipt for the Zenodo MUB(6) artifact line. This module does not verify a new theorem. It binds the published d=10 baseline receipt from the Invariant Systems bundle to the local extension scripts that improve the… |
| [lib.rs](../1_mub_omega_extension/src/lib.rs) | Exact MUB(6) projector-polytope wall verifier — the Apache reproduction lane. Upstream: Apache-2.0 / Invariant Systems (c) 2026. See public-export/ for the original bundle and PROVENANCE.md for the quarantine boundary. This crate is a… |

### 1_mub_omega_extension/src/bin

| Source | Contents |
| --- | --- |
| [mub_cover.rs](../1_mub_omega_extension/src/bin/mub_cover.rs) | Run an exact finite-cover exclusion certificate and write it as JSON. Usage: mub_cover \[--region full\|quadrant\] \[--depth N\] \[--nodes N\] \[--out FILE\] The certificate is local and vector-level: it says no fourth mutually unbiased VECTOR exists… |
| [verify_global_certificate.rs](../1_mub_omega_extension/src/bin/verify_global_certificate.rs) | Independent Rust verification of the MUB(6) global-wall PSD certificate. Loads (never rebuilds) Q + the PSD witness from an evidence directory and checks \[A\] well-formedness, \[B\] the identity, and \[C\] PSD, proving max_{\|v\|=1} f(v) &lt;= W =… |

### 1_mub_omega_extension/src/exact

| Source | Contents |
| --- | --- |
| [algebraic_field.rs](../1_mub_omega_extension/src/exact/algebraic_field.rs) | An algebraic number field K = Q(alpha) represented by a multiplication table over a rational basis, with exact element sign via isolating-interval refinement of the primitive generator. Sparse multiplication rule: basis_i * basis_j… |
| [cyclotomic.rs](../1_mub_omega_extension/src/exact/cyclotomic.rs) | Exact cyclotomic arithmetic for the d=6 wall attainment proof. Cyc is the cyclotomic field Q(zeta_24): elements sum_{k&lt;8} a_k zeta^k with Phi_24(x) = x^8 - x^4 + 1 (so zeta^8 = zeta^4 - 1). L1 is the degree-2 extension K = Q(zeta_24)(sqrt5)… |
| [f4.rs](../1_mub_omega_extension/src/exact/f4.rs) | Exact arithmetic in F4 = Q(sqrt2, sqrt3) on basis (1, sqrt2, sqrt3, sqrt6), and complex numbers over it (Cf4). Used by the global-wall certificate verifier (the upper bound max f &lt;= W). Basis product table: B\[i\]*B\[j\] = (k, m) meaning m *… |
| [interval.rs](../1_mub_omega_extension/src/exact/interval.rs) | Closed intervals \[lo, hi\] over exact rationals, with the standard interval-arithmetic add/sub/mul. |
| [mod.rs](../1_mub_omega_extension/src/exact/mod.rs) | Genuinely-new exact-arithmetic layer (no equivalent in our crates), ported from the upstream Apache-2.0 Python math/ and python/ modules. |
| [real_algebraic_number.rs](../1_mub_omega_extension/src/exact/real_algebraic_number.rs) | A real algebraic number as a minimal polynomial plus an isolating interval (coefficients low-degree first). refine bisects the interval. |

### 1_mub_omega_extension/src/finite_cover

| Source | Contents |
| --- | --- |
| [enclosure.rs](../1_mub_omega_extension/src/finite_cover/enclosure.rs) | Certified rational-interval enclosures for elements of Q(zeta_24). zeta = e^{i*pi/12}, so zeta^k = cos(pi k/12) + i sin(pi k/12). Every such cosine and sine lies in the real subfield Q(sqrt2, sqrt3, sqrt6): it is q0 + q2*sqrt2 + q3*sqrt3 +… |
| [mod.rs](../1_mub_omega_extension/src/finite_cover/mod.rs) | Exact finite-cover exclusion certificates for a fourth mutually unbiased vector in dimension six. # What this computes Fix a mutually unbiased (MU) triple of orthonormal bases of C^6 whose first basis is the standard basis. Write the 18… |

### 1_mub_omega_extension/src/wall

| Source | Contents |
| --- | --- |
| [attainment.rs](../1_mub_omega_extension/src/wall/attainment.rs) | EXACT attainment of the d=6 wall: f(v*) = W = (88 + 3*sqrt6)/100 is a theorem. Verifies, in exact field arithmetic over K = Q(zeta_24)(sqrt5) (degree 16), that an explicit algebraic vector v* attains feasibility W after the canonical triple… |
| [certificate.rs](../1_mub_omega_extension/src/wall/certificate.rs) | Independent verifier of the global-wall PSD certificate (the upper bound max_{\|v\|=1} f(v) &lt;= W = (88+3*sqrt6)/100). Q is LOADED, never rebuilt. The canonical triple is rebuilt from first principles here so the verifier shares no construction… |
| [mod.rs](../1_mub_omega_extension/src/wall/mod.rs) | The d=6 MUB wall calculation (the load-bearing theorem max f = W). Ported from the upstream Apache-2.0 python/ modules. attainment is the exact lower bound (f(v*) = W); certificate is the independent upper-bound verifier (max f &lt;= W) over… |

### 1_mub_omega_extension/tests

| Source | Contents |
| --- | --- |
| [global_certificate_target.rs](../1_mub_omega_extension/tests/global_certificate_target.rs) | Declarations include global_certificate_target_is_non_ignored_and_manifest_bound. |

## December manuscript and verification package


### 2_mub_invariant_systems_20261201

| Source | Contents |
| --- | --- |
| [One_equator_three_axes.pdf](../2_mub_invariant_systems_20261201/One_equator_three_axes.pdf) | Full December manuscript with proofs, figures, bibliography and checker guide. |

### 2_mub_invariant_systems_20261201/One_equator_three_axes_sources

| Source | Contents |
| --- | --- |
| [README.md](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/README.md) | One equator, three axes Editable manuscript and figures, 30 November 2026. This 12 pt manuscript extends the earlier v1.4 preprint. One equator, three axes, v1.4 To rebuild, extract this archive, set SOURCE_DATE_EPOCH to 1795996800 and run… |
| [appendix-certificate.tex](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/appendix-certificate.tex) | The global certificate; Files and replay.; The polynomial identity.; Positivity.; A second check of the identity.; What equality determines. |
| [appendix-no-third.tex](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/appendix-no-third.tex) | Why the certified pair cannot be extended; Relative phases.; Adding the signs.; Subtracting the signs. |
| [appendix-pair.tex](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/appendix-pair.tex) | Certifying the quaternionic orthogonal pair; The polynomial system.; The contraction.; The orthogonal partner. |
| [appendix-witness.tex](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/appendix-witness.tex) | Checking the attaining state |
| [checker-guide.tex](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/checker-guide.tex) | Main typesetting source and statement assembly. |
| [context.tex](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/context.tex) | Which question does the classification leave? |
| [family.tex](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/family.tex) | The range over complex measurement triples; Coordinates and coverage; The second product triple is the center.; The weakest triple; The strongest triple in the continuous family; The floor at the family center; family:range; family:spectrum… |
| [interpretation.tex](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/interpretation.tex) | What the four results tell us |
| [isolated-orbit.tex](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/isolated-orbit.tex) | All states attaining equality for the isolated triple; thm:isolated-orbit |
| [manuscript.bbl](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/manuscript.bbl) | Resolved manuscript bibliography. |
| [manuscript.tex](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/manuscript.tex) | The isolated triple and its agreement score; Why two restrictions give the same score; The state that attains the bound; Why no pure state can do better; Four quaternionic bases and an unextendible pair; Methods and availability of the… |
| [opening.tex](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/opening.tex) | A compass with six possible answers; A compass inside the six-outcome box. |
| [quaternion-extension.tex](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/quaternion-extension.tex) | Which pairs can belong to an orthogonal triple?; thm:quat-isolated-pairs; lem:quat-physical-trace; cor:circle-max; prop:quat-circle-pairs |
| [refs.bib](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/refs.bib) | Bibliographic source entries, identifiers and publication metadata. |

### 2_mub_invariant_systems_20261201/One_equator_three_axes_sources/figures

| Source | Contents |
| --- | --- |
| [compass.pdf](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/figures/compass.pdf) | Diagram of the directions in the measurement construction. |
| [draw_floor_range.py](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/figures/draw_floor_range.py) | Draw the set of possible minimum two-copy match rates. Uses ReportLab. |
| [floor-range.pdf](../2_mub_invariant_systems_20261201/One_equator_three_axes_sources/figures/floor-range.pdf) | Plot of the interval of family floors and the isolated value. |

### 2_mub_invariant_systems_20261201/One_equator_three_axes_verification

| Source | Contents |
| --- | --- |
| [LICENSE-CODE.txt](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/LICENSE-CODE.txt) | Apache-2.0 software license. |
| [LICENSE.md](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/LICENSE.md) | Licensing and attribution Copyright 2026 Noah Erlwein. Noah Erlwein licenses the new software he authored for this verification supplement under the Apache License, Version 2.0. See the full Apache license. Noah Erlwein licenses the new… |
| [README.md](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/README.md) | Checking the two-copy agreement results in dimension six. Sections include Theorem 3.2. The central product triple, Other checks, How to inspect the evidence. |
| [REVIEWER-CHECKLIST.md](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/REVIEWER-CHECKLIST.md) | Referee checks for the agreement bounds. Sections include Reading the center receipt. |
| [manifest.json](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/manifest.json) | Recorded data. Fields include format, files, external_input. |
| [verify.py](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/verify.py) | Run the companion proof packages, using a fresh writable extraction for each job. |

### 2_mub_invariant_systems_20261201/One_equator_three_axes_verification/circle-pairs

| Source | Contents |
| --- | --- |
| [CIRCLE-PAIRS.md](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/circle-pairs/CIRCLE-PAIRS.md) | Generic orthogonal pairs on the eight circles have no unbiased orthogonal extension. Sections include The two linear reductions, Why one specialization proves an almost-everywhere result, Checks. |
| [CIRCLE_FAMILY_PROOF.md](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/circle-pairs/CIRCLE_FAMILY_PROOF.md) | Eight circles of common unbiased rays with no orthogonal triple in their union. Sections include Vectors, Orthogonality. |
| [MIXED_PROOF.md](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/circle-pairs/MIXED_PROOF.md) | Separation of the eight ray circles and 384 boxes. Sections include Label conventions, Extending the exact sampled bound, Replay. |
| [circle-pair-receipt.json](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/circle-pairs/circle-pair-receipt.json) | Recorded data. Fields include status, prime, zeta24, grid_points, certified_points, cases, checker_sha256. |
| [circle-trace-24-receipt.json](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/circle-pairs/circle-trace-24-receipt.json) | Recorded data. Fields include status, scale, physical_cube_lower, max_implied_cube_upper, cases, input_sha256. |
| [circle-trace-receipt.json](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/circle-pairs/circle-trace-receipt.json) | Recorded data. Fields include status, scale, physical_cube_lower, max_implied_cube_upper, cases, input_sha256. |
| [verify_circle_pluecker.py](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/circle-pairs/verify_circle_pluecker.py) | Exact specializations for generic circle-pair nonextension of the fixed quartet. |
| [verify_circle_trace.py](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/circle-pairs/verify_circle_trace.py) | Bound the physical trace cubed for a third ray at exceptional circle phases. |

### 2_mub_invariant_systems_20261201/One_equator_three_axes_verification/cross-checks

| Source | Contents |
| --- | --- |
| [QUATERNIONIC-TRACE.md](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/cross-checks/QUATERNIONIC-TRACE.md) | A physical trace obstruction for the 192 exceptional isolated pairs. Sections include The physical constraint, Verified coordinates, Cubic polynomial check, Replay. |
| [audit_pair_coverage.py](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/cross-checks/audit_pair_coverage.py) | Independently join the two extension obstructions to the original interval-box graph. |
| [pair-coverage-audit.json](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/cross-checks/pair-coverage-audit.json) | Recorded data. Fields include status, boxes, tested_unordered_pairs, candidate_edges, quadratic, physical_trace_cubed, sign_flip_subset_of_quadratic, uncovered_candidate_edges, sha256. |
| [pluecker-selected-diagnostic.json](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/cross-checks/pluecker-selected-diagnostic.json) | Recorded data. Fields include status, results. |
| [trace-cubic-receipt.json](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/cross-checks/trace-cubic-receipt.json) | Recorded data. Fields include status, scale, pair_count, number_of_11_dimensional_cases, strict_physical_cube_lower_scaled, max_cube_upper_scaled, results, inputs. |
| [verify_trace_cubic.py](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/cross-checks/verify_trace_cubic.py) | Certify that no normalized quaternionic projector extends any selected isolated pair. |

### 2_mub_invariant_systems_20261201/One_equator_three_axes_verification/kits

| Source | Contents |
| --- | --- |
| [.gitattributes](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/kits/.gitattributes) | Checkout rules for byte-exact source and certificate files. |
| [boundary.zip](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/kits/boundary.zip) | Verification package. See the kit concordance for member documents and programs. |
| [family-maximum.zip](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/kits/family-maximum.zip) | Verification package. See the kit concordance for member documents and programs. |
| [family-minimum.zip](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/kits/family-minimum.zip) | Verification package. See the kit concordance for member documents and programs. |
| [fixed-pair-v1.4.zip](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/kits/fixed-pair-v1.4.zip) | Verification package. See the kit concordance for member documents and programs. |
| [isolated-equality.zip](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/kits/isolated-equality.zip) | Verification package. See the kit concordance for member documents and programs. |
| [quaternionic-pairs.zip](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/kits/quaternionic-pairs.zip) | Verification package. See the kit concordance for member documents and programs. |
| [quaternionic-regular.zip](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/kits/quaternionic-regular.zip) | Verification package. See the kit concordance for member documents and programs. |

### 2_mub_invariant_systems_20261201/One_equator_three_axes_verification/proofs

| Source | Contents |
| --- | --- |
| [T1-center-proof.zip](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/proofs/T1-center-proof.zip) | Verification package. See the kit concordance for member documents and programs. |

### 2_mub_invariant_systems_20261201/One_equator_three_axes_verification/provenance

| Source | Contents |
| --- | --- |
| [component-checksums.json](../2_mub_invariant_systems_20261201/One_equator_three_axes_verification/provenance/component-checksums.json) | Recorded data. Fields include collection, author, included_components, published_fixed_pair, published_complex_input, central_product_triple. |

## Carroll’s MUB(6) archive


### mub6

| Source | Contents |
| --- | --- |
| [completion_supplement.md](../mub6/completion_supplement.md) | Completion supplement: exact diagnostics after repository migration. Sections include Completed repair and focused replay, How this binds to the Symbol Game. |
| [mub6.md](../mub6/mub6.md) | &lt;div align="center"&gt;# Exact reductions and quantitative bounds for mutually unbiased bases in dimension six&lt;/div. Sections include Abstract, 1. Mathematical problem and normalization, 1.1. Gauge coordinates for a fixed first Hadamard matrix… |
| [mub6_claim_ledger.md](../mub6/mub6_claim_ledger.md) | MUB(6) claim ledger. Sections include Evidence boundary, Frontier gaps, Route C, Conjecture 2 and R6, Honesty addendum 2026-10-21: legacy receipts that are not certificates, Conjecture 3 / 56-cell sentry. |
| [mub6_executive_checkpoint.md](../mub6/mub6_executive_checkpoint.md) | MUB(6) executive research checkpoint. Sections include Custody and scope, What is established in the checked formal setting, Remaining premises and frontiers, Route C, The 56-cell and cusp calculation, Moment positivity and flat extension. |
| [mub6_global_proof_atlas.md](../mub6/mub6_global_proof_atlas.md) | MUB(6) evidence atlas AuthorityEffect: None. This index distinguishes historical records, finite computations, and unresolved mathematical obligations. It does not assert a complete global cover. Lean paths below are relative to the source… |
| [mub6_paper_update_and_frontier_synthesis_plan.md](../mub6/mub6_paper_update_and_frontier_synthesis_plan.md) | MUB6 Option B synthesis and completion plan. Sections include Baseline and integrated changes, Frontier 1: concrete Route C landing, Frontier 2: depth-64 56-cell and cusp contractor reflection, Frontier 3: adequate operator domain and flat… |
| [theory_of_finite_mub6.jsonl](../mub6/theory_of_finite_mub6.jsonl) | Line-delimited records in the original edition. |
| [theory_of_finite_mub6.md](../mub6/theory_of_finite_mub6.md) | Theory of Finite MUB(6): Complete Derivation Directed Acyclic Graph. Sections include Table of Contents & Stage Summary, &lt;a id="stage-01-pregenesis"&gt;&lt;/a&gt;Stage 01: Pre-Genesis Foundations & Primitive Difference, MUB6-DERIV-001: Inert… |

### mub6/artifacts

| Source | Contents |
| --- | --- |
| [README.md](../mub6/artifacts/README.md) | Artifacts This folder holds the 13 artifacts that exist only for this program: manifest.json and the 12 mub_target_*_receipt.json files that the mub_verify Python harness produces. All other artifacts this program cites live in |
| [balanced_quadratic_density_20261011.json](../mub6/artifacts/balanced_quadratic_density_20261011.json) | mub6.balanced_quadratic.density.v1. Fields include schema, authority_effect, old_model, reduced_model, repeated_exports_byte_identical, first_324_rows_identical, numerical_solver_benchmark, inference, next_experiment. |
| [manifest.json](../mub6/artifacts/manifest.json) | Recorded data. Fields include manifest_version, project, authority_effect, firewall_line, timestamp, total_receipts, receipts. |
| [mub6_balanced_coefficients_20261011_receipt.json](../mub6/artifacts/mub6_balanced_coefficients_20261011_receipt.json) | Recorded data. Fields include schema_version, authority_effect, result, created_at_utc, baseline_remote_main, parent_checkpoint_commit, branch, goal_status, commands. |
| [mub6_balanced_reduction_20261011_receipt.json](../mub6/artifacts/mub6_balanced_reduction_20261011_receipt.json) | Recorded data. Fields include schema_version, authority_effect, result, created_at_utc, baseline_remote_main, parent_checkpoint_commit, branch, goal_status, commands. |
| [mub6_bounded_export_20261011_receipt.json](../mub6/artifacts/mub6_bounded_export_20261011_receipt.json) | Four new canonical modules and their exact local import closure; complete native coefficient export. No whole Mub6 build, serialized-byte reflection or global exclusion. |
| [mub6_bounded_expressions_20261011_receipt.json](../mub6/artifacts/mub6_bounded_expressions_20261011_receipt.json) | Two canonical expression/expansion targets and their local import closure. No whole Mub6 build, full native coefficient export or exclusion is claimed. |
| [mub6_bounded_polynomials_20261011_receipt.json](../mub6/artifacts/mub6_bounded_polynomials_20261011_receipt.json) | Two canonical targets and their local import closure. No external classification import, whole Mub6 build, native export or runtime exclusion is claimed. |
| [mub6_bounded_quartet_20261011_receipt.json](../mub6/artifacts/mub6_bounded_quartet_20261011_receipt.json) | Two canonical targets and their local import closure. No external classification import, whole Mub6 build, or runtime exclusion is claimed. |
| [mub6_derivation_20261011_receipt.json](../mub6/artifacts/mub6_derivation_20261011_receipt.json) | Recorded data. Fields include schema_version, authority_effect, date, baseline_commit, branch, goal_status, result, proof, negative_control. |
| [mub6_entrypoints_20261011_receipt.json](../mub6/artifacts/mub6_entrypoints_20261011_receipt.json) | Recorded data. Fields include schema_version, authority_effect, result, created_at_utc, parent_commit, entrypoint_fix_merge, reviewed_head, lean_version, full_library_build. |
| [mub6_finite_corner_20261011_receipt.json](../mub6/artifacts/mub6_finite_corner_20261011_receipt.json) | Recorded data. Fields include schema_version, authority_effect, result, created_at_utc, baseline_remote_main, parent_checkpoint_commit, branch, goal_status, canonical_replay. |
| [mub6_mu_factor_20261011_receipt.json](../mub6/artifacts/mub6_mu_factor_20261011_receipt.json) | One new factor-cancellation proof module, the extended native exporter, and their exact local import closure. Only the new mu-factors export mode was executed in this checkpoint. |
| [mub6_mu_factor_replacements_20261011.jsonl](../mub6/artifacts/mub6_mu_factor_replacements_20261011.jsonl) | Line-delimited records in the original edition. |
| [mub6_prompt05_campaign_receipt.json](../mub6/artifacts/mub6_prompt05_campaign_receipt.json) | omega.mub6.prompt05_campaign_checks.v1. Fields include schema, authority_effect, firewall_line, balanced_table, negative_controls, jacobian_at_centre, d1_product_triple, d2_decoys, d3_gram_spectrum. |
| [mub6_quadratic_coefficients_20261011_receipt.json](../mub6/artifacts/mub6_quadratic_coefficients_20261011_receipt.json) | Five new modules and their 37-module local import closure; two complete native exports and a checked literal table. No full aggregate build. |
| [mub6_quadratic_compatibility_20261011_receipt.json](../mub6/artifacts/mub6_quadratic_compatibility_20261011_receipt.json) | Recorded data. Fields include schema_version, authority_effect, result, created_at_utc, baseline_remote_main, parent_checkpoint_commit, branch, goal_status, commands. |
| [mub6_quadratic_lift_20261011_receipt.json](../mub6/artifacts/mub6_quadratic_lift_20261011_receipt.json) | Three new proof modules and their 28-module local import closure; no full aggregate build or native export. |
| [mub6_quadratic_native_20261011_receipt.json](../mub6/artifacts/mub6_quadratic_native_20261011_receipt.json) | One new Lean module with its local import closure; three targeted Rust tests; two standalone full-box executions. |
| [mub6_szollosi_t5_cover_receipt.json](../mub6/artifacts/mub6_szollosi_t5_cover_receipt.json) | Recorded data. Fields include schema_version, certificate_status, certificate_status_note, certificate_status_corrected, point, leaf_count, excluded_leaves, isolating_leaves, min_exclusion_margin. |
| [mub6_transport_semantics_20261011_receipt.json](../mub6/artifacts/mub6_transport_semantics_20261011_receipt.json) | Recorded data. Fields include schema_version, authority_effect, result, created_at_utc, baseline_remote_main, parent_checkpoint_commit, branch, goal_status, proof. |
| [mub_continuous_boundary_homotopy_receipt.json](../mub6/artifacts/mub_continuous_boundary_homotopy_receipt.json) | Recorded data. Fields include schema_version, receipt_id, timestamp_utc, task, firewall, authority_effect, lean4_verification, rust_solver_verification, mathematical_findings. |
| [mub_decisive_bifurcation_terminal_receipt.json](../mub6/artifacts/mub_decisive_bifurcation_terminal_receipt.json) | Recorded data. Fields include schema_version, project, firewall, authority_effect, phase, name, status, verified, arithmetic. |
| [mub_flat_extension_rank_obstruction_receipt.json](../mub6/artifacts/mub_flat_extension_rank_obstruction_receipt.json) | Recorded data. Fields include schema_version, phase, status, firewall, authority_effect, curto_fialkow_evaluations, soundness_bridge_closure, claim_hygiene, zero_float_verified. |
| [mub_karlsson_volume_cover.json](../mub6/artifacts/mub_karlsson_volume_cover.json) | Recorded data. Fields include schema_version, target_orbit, domain, parameter_space, delta, delta_num, delta_den, total_boxes_explored, off_torus_boxes_pruned. |
| [mub_option_b_checkpoint_receipt.json](../mub6/artifacts/mub_option_b_checkpoint_receipt.json) | Recorded data. Fields include schema_version, authority_effect, status, created_at_utc, mathematical_goal_complete, publication_ready, all_requested_execution_gates_complete, test_build_and_axiom_gates_complete… |
| [mub_r7_genuine_positivstellensatz_receipt.json](../mub6/artifacts/mub_r7_genuine_positivstellensatz_receipt.json) | r7_singular_segre_positivstellensatz_karlsson_boundary |
| [mub_r7_singular_segre_exhaustion_receipt.json](../mub6/artifacts/mub_r7_singular_segre_exhaustion_receipt.json) | Recorded data. Fields include cells, claim_hygiene, firewall, identity_reduces_to, method, phase, polynomial_identity_holds, schema_version, status. |
| [mub_route_c_fourier_landing_receipt.json](../mub6/artifacts/mub_route_c_fourier_landing_receipt.json) | Recorded data. Fields include schema_version, project, authority_effect, phase, name, status, verified, arithmetic, total_mub6_bases. |
| [mub_subgap_r6_closure_receipt.json](../mub6/artifacts/mub_subgap_r6_closure_receipt.json) | Recorded data. Fields include schema_version, phase, status, firewall, authority_effect, conjecture_2_clauses, triples_catalog_verification, proposition_4_2_moduli_reduction, lean4_mechanization. |
| [mub_subgap_r6_general_mechanization_receipt.json](../mub6/artifacts/mub_subgap_r6_general_mechanization_receipt.json) | Recorded data. Fields include schema_version, project, firewall, authority_effect, subgap_id, name, status, verified, zero_float_verified. |
| [mub_szollosi_balance_exclusion_receipt.json](../mub6/artifacts/mub_szollosi_balance_exclusion_receipt.json) | omega.mub6.rectangular-replay.v1. Fields include schema, status, input_sha256, coefficient_reference_sha256, request_sha256, checked_coefficient_rows, nonzero_preconditioner_entries, request, center_residuals. |
| [mub_szollosi_balance_exclusion_request.json](../mub6/artifacts/mub_szollosi_balance_exclusion_request.json) | omega.mub6.rectangular-request.v1. Fields include schema, variable_count, equation_count, bounds, center, preconditioner. |
| [mub_szollosi_column_gauge_box.json](../mub6/artifacts/mub_szollosi_column_gauge_box.json) | omega.mub6.szollosi-column-gauge-box.v1. Fields include bounds, equation_count, point_count, schema, variable_count. |
| [mub_szollosi_executable_system.json](../mub6/artifacts/mub_szollosi_executable_system.json) | omega.mub6.szollosi-expressions.v1. Fields include box, equation_count, equations, probes, schema, variable_count. |
| [mub_szollosi_gauged_executable_system.json](../mub6/artifacts/mub_szollosi_gauged_executable_system.json) | omega.mub6.szollosi-gauged-expressions.v1. Fields include box, equation_count, equations, probes, schema, variable_count. |
| [mub_szollosi_gauged_lean_coefficients.json](../mub6/artifacts/mub_szollosi_gauged_lean_coefficients.json) | Indexed data with 666 entries. |
| [mub_szollosi_gauged_native_inspection.json](../mub6/artifacts/mub_szollosi_gauged_native_inspection.json) | omega.mub6.szollosi-native-replay.v1. Fields include schema, status, input_sha256, coefficient_reference_sha256, checked_coefficient_rows, coefficients, variable_count, equation_count, sparse_terms. |
| [mub_szollosi_gauged_root_receipt.json](../mub6/artifacts/mub_szollosi_gauged_root_receipt.json) | omega.mub6.rectangular-replay.v1. Fields include schema, status, input_sha256, coefficient_reference_sha256, request_sha256, checked_coefficient_rows, nonzero_preconditioner_entries, request, center_residuals. |
| [mub_szollosi_lean_coefficients.json](../mub6/artifacts/mub_szollosi_lean_coefficients.json) | Indexed data with 618 entries. |
| [mub_szollosi_native_replay_receipt.json](../mub6/artifacts/mub_szollosi_native_replay_receipt.json) | omega.mub6.szollosi-native-replay.v1. Fields include schema, status, input_sha256, coefficient_reference_sha256, checked_coefficient_rows, coefficients, variable_count, equation_count, sparse_terms. |
| [mub_szollosi_rectangular_native_receipt.json](../mub6/artifacts/mub_szollosi_rectangular_native_receipt.json) | omega.mub6.rectangular-replay.v1. Fields include schema, status, input_sha256, coefficient_reference_sha256, request_sha256, checked_coefficient_rows, nonzero_preconditioner_entries, request, center_residuals. |
| [mub_szollosi_rectangular_request.json](../mub6/artifacts/mub_szollosi_rectangular_request.json) | omega.mub6.rectangular-request.v1. Fields include schema, variable_count, equation_count, bounds, center, preconditioner. |
| [mub_target_4_gap_propagation_receipt.json](../mub6/artifacts/mub_target_4_gap_propagation_receipt.json) | Recorded data. Fields include schema_version, firewall, authority_effect, target, base_gap, lipschitz_bound, mesh_step, delta_crit, erosion. |
| [mub_target_a10_global_cover_receipt.json](../mub6/artifacts/mub_target_a10_global_cover_receipt.json) | Recorded data. Fields include schema_version, certificate_status, certificate_status_note, certificate_status_corrected, firewall, authority_effect, canonical_parameters, regional_covers, global_volume_conservation. |
| [mub_target_a11_orbit_exhaustiveness_receipt.json](../mub6/artifacts/mub_target_a11_orbit_exhaustiveness_receipt.json) | Recorded data. Fields include schema_version, firewall, authority_effect, catalog_exhaustiveness, canonical_matrices_reduction, negative_controls, epistemic_notes, verified. |
| [mub_target_a12_smale_sentry_receipt.json](../mub6/artifacts/mub_target_a12_smale_sentry_receipt.json) | Recorded data. Fields include schema_version, certificate_status, certificate_status_note, certificate_status_corrected, firewall, authority_effect, smale_alpha_theory, sentry_scan_summary, bifurcation_status. |
| [mub_target_a13_grand_synthesis_receipt.json](../mub6/artifacts/mub_target_a13_grand_synthesis_receipt.json) | Recorded data. Fields include schema_version, firewall, authority_effect, premise_g1_orbit_exhaustiveness, premise_g2_partition_cover, premise_g2_smale_sentry, premise_g3_combinatorial_gluing, grand_synthesis, epistemic_notes. |
| [mub_target_a2_deltoid_cusp_receipt.json](../mub6/artifacts/mub_target_a2_deltoid_cusp_receipt.json) | Recorded data. Fields include schema_version, certificate_status, certificate_status_note, certificate_status_corrected, firewall, authority_effect, canonical_parameters, deltoid_cusps, bisection_partition. |
| [mub_target_a8_collar_boundary_receipt.json](../mub6/artifacts/mub_target_a8_collar_boundary_receipt.json) | Recorded data. Fields include schema_version, certificate_status, certificate_status_note, certificate_status_corrected, firewall_line, authority_effect, epsilon_base, lipschitz_bound, mesh_step. |
| [mub_target_a9_haagerup_receipt.json](../mub6/artifacts/mub_target_a9_haagerup_receipt.json) | Recorded data. Fields include schema_version, firewall, authority_effect, canonical_parameters, haagerup_h6_chm, cross_ratios_225, orbit_isolation, network_simplex, negative_controls. |
| [mub_target_b1_continuous_chaining_receipt.json](../mub6/artifacts/mub_target_b1_continuous_chaining_receipt.json) | Recorded data. Fields include schema_version, target, firewall_line, authority_effect, certified_constants, sample_count, sample_points, cyclotomic_anchor_points, min_margin. |
| [mub_target_b2_global_gluing_receipt.json](../mub6/artifacts/mub_target_b2_global_gluing_receipt.json) | Recorded data. Fields include schema_version, target, firewall_line, authority_effect, certified_constants, covering_nerve, transition_cocycles, loop_holonomy, loop_circulations. |
| [mub_target_b3_manifold_integration_receipt.json](../mub6/artifacts/mub_target_b3_manifold_integration_receipt.json) | Recorded data. Fields include schema_version, target, firewall_line, authority_effect, certified_constants, discrete_partition_summary, continuous_chaining_summary, cech_nerve_summary, loop_holonomy_circulation_summary. |
| [mub_target_g1_matolcsi_conjecture2_receipt.json](../mub6/artifacts/mub_target_g1_matolcsi_conjecture2_receipt.json) | omega.mub.target_g1_matolcsi_conjecture2.v1. Fields include schema, authority_effect, firewall_line, discipline, target, ideal_55_poly_status, ideal_membership_verdict, tao_s6_obstruction_witness, fourier_f6_report. |
| [mub_target_g1_orbit_incompatibilities_receipt.json](../mub6/artifacts/mub_target_g1_orbit_incompatibilities_receipt.json) | omega.mub.target_g1_orbit_incompatibilities.v1. Fields include schema, authority_effect, firewall_line, discipline, target, all_vectors_verified, vectors, summary. |
| [quadratic_lift_close_columns_box_20261011.json](../mub6/artifacts/quadratic_lift_close_columns_box_20261011.json) | mub6.quadratic_lift.box.v1. Fields include schema, input_sha256, bounds. |
| [quadratic_lift_close_columns_exclusion_20261011.json](../mub6/artifacts/quadratic_lift_close_columns_exclusion_20261011.json) | mub6.quadratic_lift.interval_inspection.v2. Fields include schema, authority_effect, input_sha256, status, variable_count, equation_count, term_count, probe_comparisons, algorithm. |
| [quadratic_lift_coefficients_20261011.jsonl](../mub6/artifacts/quadratic_lift_coefficients_20261011.jsonl) | Line-delimited records in the original edition. |
| [quadratic_lift_full_box_20261011.json](../mub6/artifacts/quadratic_lift_full_box_20261011.json) | mub6.quadratic_lift.interval_inspection.v1. Fields include schema, authority_effect, input_sha256, status, variable_count, equation_count, term_count, probe_comparisons, algorithm. |
| [quadratic_lift_full_box_compatibility_20261011.json](../mub6/artifacts/quadratic_lift_full_box_compatibility_20261011.json) | mub6.quadratic_lift.interval_inspection.v2. Fields include schema, authority_effect, input_sha256, status, variable_count, equation_count, term_count, probe_comparisons, algorithm. |

### mub6/code

| Source | Contents |
| --- | --- |
| [deposit_paths.py](../mub6/code/deposit_paths.py) | Fail-closed paths shared by deposit verification, manifests and ZIP assembly. |

### mub6/documentation

| Source | Contents |
| --- | --- |
| [category_deltoid_cusp_collar_singularity.md](../mub6/documentation/category_deltoid_cusp_collar_singularity.md) | Category: deltoid_cusp_collar_singularity. Sections include Entries. |
| [category_krawczyk_unsubdivided_candidate_blowup.md](../mub6/documentation/category_krawczyk_unsubdivided_candidate_blowup.md) | Category: krawczyk_unsubdivided_candidate_blowup. Sections include Entries. |
| [category_moore_penrose_least_squares_annihilation.md](../mub6/documentation/category_moore_penrose_least_squares_annihilation.md) | Category: moore_penrose_least_squares_annihilation. Sections include Entries. |
| [category_off_domain_balance_artifact.md](../mub6/documentation/category_off_domain_balance_artifact.md) | Category: off_domain_balance_artifact. Sections include Entries. |
| [category_polar_u2_block_completion_dimensional_hallucination.md](../mub6/documentation/category_polar_u2_block_completion_dimensional_hallucination.md) | Category: polar_u2_block_completion_dimensional_hallucination. Sections include Entries. |
| [category_sos_degree4_tractability_and_pseudo_moment_gap.md](../mub6/documentation/category_sos_degree4_tractability_and_pseudo_moment_gap.md) | Category: sos_degree4_tractability_and_pseudo_moment_gap. Sections include Entries. |
| [category_unimodular_zerosum_continuous_phase_breakdown.md](../mub6/documentation/category_unimodular_zerosum_continuous_phase_breakdown.md) | Category: unimodular_zerosum_continuous_phase_breakdown. Sections include Entries. |
| [category_unproved_hadamard_moduli_bridge.md](../mub6/documentation/category_unproved_hadamard_moduli_bridge.md) | Category: unproved_hadamard_moduli_bridge. Sections include Entries. |
| [index.md](../mub6/documentation/index.md) | Knowledge Index. Sections include Failed Approach Categories (158 entries in 8 categories), Theorems, Observations, References, Node Directions, Iteration 1, Round 1. |
| [mub6_master_classification_and_openai_comparative_synthesis.md](../mub6/documentation/mub6_master_classification_and_openai_comparative_synthesis.md) | Grand Unified Master Classification Closure & OpenAI Comparator Monograph. Sections include 1. Executive Summary & Epistemic Demarcation, 2. Mathematical Comparison: Exact Rational Arithmetic vs. Empirical Floating-Point Search, 2.1 What is… |
| [mub6_provenance_and_bridge_coverage.md](../mub6/documentation/mub6_provenance_and_bridge_coverage.md) | MUB(6) Provenance Delineation & Bridge Coverage Specification. Sections include 1. Foundational Governance, 2. Rigorous Delineation: Computer Search vs Exact Rational Certificates, 2.1 Empirical Branch-and-Bound Floating-Point Search Bound… |
| [mub_openai_bridge_compile_receipt.md](../mub6/documentation/mub_openai_bridge_compile_receipt.md) | Compile receipt: lean4/MubOpenAIBridge.lean. Sections include Full compile output, What is and is not proved. |
| [observation_balance_equations_algebraic_syzygy.md](../mub6/documentation/observation_balance_equations_algebraic_syzygy.md) | Algebraic Syzygy Status and Preconditioner Norm Inflation of Balance Equations. Sections include Statement, Evidence, Implications, Caveats. |
| [observation_balance_hyperplane_chart_zero_residual.md](../mub6/documentation/observation_balance_hyperplane_chart_zero_residual.md) | Feasible Balance Hyperplane Configurations Admit Zero Residual within Candidate Charts. Sections include Statement, Evidence, Implications, Caveats. |
| [observation_candidate_basis_120_real_variables_scaling.md](../mub6/documentation/observation_candidate_basis_120_real_variables_scaling.md) | Candidate Basis Dimension Scaling and Coordinate Misidentification. Sections include Statement, Evidence, Implications, Caveats. |
| [observation_deltoid_cusp_imaginary_factorization_lines.md](../mub6/documentation/observation_deltoid_cusp_imaginary_factorization_lines.md) | Zero-Residual Factoring Lines and Deficit Separation at Deltoid Boundary Cusps. Sections include Statement, Evidence, Implications, Claim Hygiene Summary. |
| [observation_deltoid_cusp_imaginary_hessian_zero.md](../mub6/documentation/observation_deltoid_cusp_imaginary_hessian_zero.md) | Zero Hessian of Imaginary Boundary Constraint at Deltoid Cusp. Sections include Statement, Evidence, Implications, Caveats. |
| [observation_distinct_label_metric_ball_repulsion.md](../mub6/documentation/observation_distinct_label_metric_ball_repulsion.md) | Metric Ball Repulsion and Distinct Label Property for Candidate MUB Vectors. Sections include Statement, Evidence, Implications, Claim Hygiene Summary. |
| [observation_frobenius_displacement_taylor_remainder_dominance.md](../mub6/documentation/observation_frobenius_displacement_taylor_remainder_dominance.md) | Frobenius Displacement Inflation and Taylor Remainder Dominance in Stage B Dual Separation. Sections include Statement, Evidence, Implications, Caveats, Claim Hygiene Summary. |
| [observation_haagerup_dephased_minus_one_rows.md](../mub6/documentation/observation_haagerup_dephased_minus_one_rows.md) | Haagerup Complex Hadamard Matrix Dephased Row Sign Multiplicity. Sections include Statement, Evidence, Implications, Claim Hygiene Summary. |
| [observation_karlsson_ansatz_minus_one_rows.md](../mub6/documentation/observation_karlsson_ansatz_minus_one_rows.md) | Karlsson Affine Family Minus-One Row Multiplicity and Invariant Vanishing. Sections include Statement, Evidence, Implications, Claim Hygiene Summary. |
| [observation_permuted_hadamard_breaks_balance_sum.md](../mub6/documentation/observation_permuted_hadamard_breaks_balance_sum.md) | Row Permutations in Hadamard Equivalence Orbits Break Transition Balance Identities. Sections include Statement, Evidence, Implications, Caveats. |
| [observation_phase_ball_atlas_hausdorff_measure_deficit.md](../mub6/documentation/observation_phase_ball_atlas_hausdorff_measure_deficit.md) | Geometric Measure Deficit of the 22,379 Phase Ball Atlas on Continuous Hadamard Submanifolds. Sections include Statement, Evidence, Implications, Claim Hygiene Summary. |
| [observation_puiseux_chain_rule_zero_derivative.md](../mub6/documentation/observation_puiseux_chain_rule_zero_derivative.md) | Vanishing Derivative Artifact in Cusp Puiseux Reparameterization. Sections include Statement, Evidence, Implications, Caveats. |
| [observation_quadratic_origin_jacobian_degeneracy.md](../mub6/documentation/observation_quadratic_origin_jacobian_degeneracy.md) | Jacobian Degeneracies and Gauge Nullspace Obstructions in Lifted Quadratic MUB Formulations. Sections include Statement, Evidence, Implications, Caveats. |
| [observation_quartic_overlap_secant_failure.md](../mub6/documentation/observation_quartic_overlap_secant_failure.md) | Secant Remainder Breakdown for Degree-4 Two-Basis Overlap Polynomials. Sections include Statement, Evidence, Implications, Caveats. |
| [observation_rational_torus_diophantine_obstruction.md](../mub6/documentation/observation_rational_torus_diophantine_obstruction.md) | Rational Torus Diophantine Obstruction to Circle Transition Centers. Sections include Statement, Evidence, Implications, Claim Hygiene Summary. |
| [observation_stage_c_lloyd_clustering_corner_leakage.md](../mub6/documentation/observation_stage_c_lloyd_clustering_corner_leakage.md) | Stage C Multi-Bin Lloyd Clustering Corner Leakage. Sections include Statement, Evidence, Implications, Claim Hygiene Summary. |
| [observation_tao_matrix_fails_conjecture2_slice.md](../mub6/documentation/observation_tao_matrix_fails_conjecture2_slice.md) | Tao Matrix Obstruction to Conjecture 2 Hadamard Slice Reduction. Sections include Statement, Evidence, Implications, Caveats. |
| [openai_bridge_definition_check.md](../mub6/documentation/openai_bridge_definition_check.md) | Symbol-by-Symbol Definition Check: lean4/MubOpenAIBridge.lean Against Upstream openai/math. Sections include 1. Executive Summary & Claim Hygiene, Claim Hygiene Summary, 2. Upstream Files Inspected at Commit… |
| [openai_mub6_le5_external_import.md](../mub6/documentation/openai_mub6_le5_external_import.md) | OpenAI's kernel-checked bound N(6) &lt;= 5: recorded as an external, imported theorem. Sections include 1. The imported statement, 2. Why it is not vendored or built here, 3. What this repository does with it, 4. External context (not imported). |
| [reference_brierley_weigert2010_mub_ceilings.md](../mub6/documentation/reference_brierley_weigert2010_mub_ceilings.md) | Brierley-Weigert MUB Extension Ceilings for Dimension Six. Sections include Bibliographic Info, Key Result, Hypotheses / Conditions, How It Applies, Caveats. |
| [reference_jaming2010_fourier_dita.md](../mub6/documentation/reference_jaming2010_fourier_dita.md) | Fourier-Dita Family MUB Quartet Exclusion (Jaming et al. 2010). Sections include Bibliographic Info, Key Result, Hypotheses / Conditions, How It Applies, Caveats. |
| [reference_matolcsi2025_conjecture2.md](../mub6/documentation/reference_matolcsi2025_conjecture2.md) | Laurent Monomial Vanishing and MUB Conjectures (Matolcsi et al. 2025). Sections include Bibliographic Info, Key Result, Hypotheses / Conditions, How It Applies, Caveats. |
| [reference_szollosi2010_two_circulant.md](../mub6/documentation/reference_szollosi2010_two_circulant.md) | Szöllősi Two-Circulant Complex Hadamard Matrix Construction (Szöllősi 2010). Sections include Bibliographic Info, Key Result, Hypotheses / Conditions, How It Applies, Caveats. |
| [theorem_exact_polar_kernel_isometry.md](../mub6/documentation/theorem_exact_polar_kernel_isometry.md) | Exact Polar Kernel Isometry for (2+4) Block Completions. Sections include Statement, Proof, Hypotheses / Conditions, How It Applies, Caveats. |
| [theorem_first_row_gauge_balance_conservation.md](../mub6/documentation/theorem_first_row_gauge_balance_conservation.md) | First-Row Column Gauge and Transition Balance Conservation. Sections include Statement, Proof, Hypotheses / Conditions, How It Applies, Caveats. |
| [theorem_mub6_lower_bound_kronecker_construction.md](../mub6/documentation/theorem_mub6_lower_bound_kronecker_construction.md) | Constructive Lower Bound N(6) &gt;= 3 via Kronecker Products. Sections include Statement, Proof, Hypotheses / Conditions, How It Applies, Caveats. |
| [theorem_mub_projector_gram_spectrum.md](../mub6/documentation/theorem_mub_projector_gram_spectrum.md) | Positive Semidefiniteness and Spectrum of the 24x24 MUB Quartet Projector Gram Matrix. Sections include Statement, Proof, Hypotheses / Conditions, How It Applies, Caveats. |
| [theorem_polar_deficit_trace_bound.md](../mub6/documentation/theorem_polar_deficit_trace_bound.md) | Polar Deficit Trace Bound and Polar Factor Contraction for (2+4) Block Completions. Sections include Statement, Proof, Hypotheses / Conditions, How It Applies, Caveats. |
| [theorem_quadratic_midpoint_secant_identity.md](../mub6/documentation/theorem_quadratic_midpoint_secant_identity.md) | Exact Quadratic Midpoint Secant Identity and Rectangular Enclosure. Sections include Statement, Proof, Hypotheses / Conditions, How It Applies, Caveats. |
| [theorem_qubit_odd_parity_laurent_vanishing.md](../mub6/documentation/theorem_qubit_odd_parity_laurent_vanishing.md) | Qubit Odd-Parity Laurent Monomial Vanishing for Tensor-Product MUB Transitions. Sections include Statement, Proof, Hypotheses / Conditions, How It Applies, Caveats. |
| [theorem_six_chart_transition_pigeonhole_cover.md](../mub6/documentation/theorem_six_chart_transition_pigeonhole_cover.md) | Six-Chart Transition Pigeonhole Cover for Gauged MUB Candidates. Sections include Statement, Proof, Hypotheses / Conditions, How It Applies, Caveats. |
| [theorem_two_circulant_parity_pairing.md](../mub6/documentation/theorem_two_circulant_parity_pairing.md) | Two-Circulant Parity Pairing and Laurent Monomial Cancellation. Sections include Statement, Proof, Hypotheses / Conditions, How It Applies, Caveats. |

### mub6/research

| Source | Contents |
| --- | --- |
| [balanced_coefficients_20261011.md](../mub6/research/balanced_coefficients_20261011.md) | Exact coefficients for the 320-coordinate quartet model. Sections include Formal connection, Export and density evidence, Falsification checks and search consequence, Closure at the user request. |
| [balanced_reduction_20261011.md](../mub6/research/balanced_reduction_20261011.md) | Global affine reduction to 320 real coordinates. Sections include Completion formula and coverage, Polynomial semantics and bounds, Evidence and next obligation. |
| [bounded_export_20261011.md](../mub6/research/bounded_export_20261011.md) | Complete numbered coefficient system for the bounded quartet problem. Sections include Checked coverage and polynomial semantics, Native artifact and its boundary, Subsequent positive-factor cancellation. |
| [bounded_expressions_20261011.md](../mub6/research/bounded_expressions_20261011.md) | Bounded quartet expression semantics, degree and coefficient expansion. Sections include Checked expression semantics, Degree bounds, Finite coefficient representation, Verification and remaining obligation, Subsequent numbered coefficient… |
| [bounded_polynomials_20261011.md](../mub6/research/bounded_polynomials_20261011.md) | Bounded quartet coordinates and rational polynomial semantics. Sections include Exact coordinate domain, Polynomial carrier and equations, Verification and limits. |
| [bounded_quartet_equations_20261011.md](../mub6/research/bounded_quartet_equations_20261011.md) | Bounded reconstruction and division-free quartet equations. Sections include Exact coverage by a bounded block chart, Removing the inverse without admitting singular solutions, Coordinates, verification and remaining work. |
| [derivation_20261011.md](../mub6/research/derivation_20261011.md) | MUB6 derivation checkpoint, 2026-10-11. Sections include What changed mathematically, Dependency graph, Sources and scope corrections, Operational recommendation, Immediate continuation. |
| [finite_corner_and_minor_20261011.md](../mub6/research/finite_corner_and_minor_20261011.md) | Finite-corner audit and a quantitative minor bound. Sections include 1. The external coverage theorem has passed replay, 2. The concrete quartet bridge has passed replay, 3. Canonical quantitative bounds, 4. Strategic consequences and next… |
| [mu_factor_cancellation_20261011.md](../mub6/research/mu_factor_cancellation_20261011.md) | Positive determinant factor cancellation in 36 MU equations. Sections include Polynomial identity and domain, Coefficient replacement artifact, Replay and remaining obligation. |
| [mub6.md](../mub6/research/mub6.md) | MUB(6) — Mathematical Foundations, Orbit Classification, and Gluing Obstructions. Sections include 1. Introduction and Problem Formulation, 2. Equivalence to Complex Hadamard Matrices, 3. Extension Curvature and the Non-Extendibility… |
| [mub6_frontier_synthesis.md](../mub6/research/mub6_frontier_synthesis.md) | Frontier diagnostics and outstanding proof obligations. Sections include Supported scope, Certification boundary, Formal interfaces, Replay, Open obligations. |
| [mub6_gap_registry.json](../mub6/research/mub6_gap_registry.json) | Recorded data. Fields include schema_version, firewall, authority_effect, gap_id_scope, last_updated, active_front, gaps, open_residuals, literature_landscape. |
| [mub6_review_and_next_derivation.md](../mub6/research/mub6_review_and_next_derivation.md) | MUB(6) review on main and the next derivation. Sections include 1. Where the problem stands, 2. The 2026-10-15 status changes and what they rest on, 3. The next derivation, 4. The omega_mub crate, 5. Envelope. |
| [mub6_roadmap.md](../mub6/research/mub6_roadmap.md) | MUB(6) Strategic Research Roadmap & Decisive Bifurcation Analysis. Sections include 1. Discharged Milestones & Certified Interfaces, 2. Active Prioritized Queue: Next Research Horizon, 3. Decisive Bifurcation: Regional Obstruction (Branch A)… |
| [next_five_derivations_20261015.md](../mub6/research/next_five_derivations_20261015.md) | Five derivations toward MUB(6) = 3. Sections include Starting evidence, Derivation 1 — Family identification and the common-ray reduction, Derivation 2 — From the sample solutions to an open exclusion region, Derivation 3 — Complete family… |
| [prompt05_campaign_checks.md](../mub6/research/prompt05_campaign_checks.md) | Prompt 05 campaign: claims checked in Rust. Sections include Code and rerun, Next step B-0.1 and B-0.2, Statuses, The walls, What needs the owner's machine. |
| [quadratic_coefficients_20261011.md](../mub6/research/quadratic_coefficients_20261011.md) | Exact coefficients for the full quadratic lift. Sections include Defined coefficients and numbering, Native replay and literal table, Replay. |
| [quadratic_compatibility_20261011.md](../mub6/research/quadratic_compatibility_20261011.md) | Transition compatibility and a regional exclusion. Sections include Matrix and polynomial consequences, A quantitative exclusion criterion, Native replay. |
| [quadratic_lift_20261011.md](../mub6/research/quadratic_lift_20261011.md) | Full matrix and transition lift for the quartet problem. Sections include Coordinates and equations, Coverage, soundness and degree, Validation and next obligation. |
| [quadratic_native_20261011.md](../mub6/research/quadratic_native_20261011.md) | Exact inspection and a smaller box for the quadratic lift. Sections include What the contractor does, Independent formal bound, Replay and limits. |
| [subgap_r7_adversarial_audit_note.md](../mub6/research/subgap_r7_adversarial_audit_note.md) | Adversarial Reality Audit: Subgap R7 (ENC-1147 Singular Segre Positivstellensatz). Sections include 1. Executive Summary & The Nocebo Challenge, 2. Anatomy of the Candidate Algebraic Identity, 3. The Adversarial Variety Evaluation, 4. Why… |
| [subgap_r7_genuine_separation_specification.md](../mub6/research/subgap_r7_genuine_separation_specification.md) | Subgap R7 Authentic Semi-Algebraic Separation Specification. Sections include Non-Tautological Positivstellensatz Refutation on the Singular Segre Locus, 1. Executive Summary & Defect of Candidate Tautologies, 2. Coordinates and the Defining… |
| [superseded_notice.md](../mub6/research/superseded_notice.md) | Superseded research statements. Sections include Withdrawn statements, What this notice does not do, Correction notes added in place (2026-10-21). |
| [transport_and_syzygy_20261011.md](../mub6/research/transport_and_syzygy_20261011.md) | Concrete transport and gauge syzygies. Sections include Concrete transport, Exact balance identities, Tao semantic bridge and nonextension source, Pinned classification audit, Remaining decisive obligation. |

### mub6/research/five_derivations_20261015

| Source | Contents |
| --- | --- |
| [derivations.md](../mub6/research/five_derivations_20261015/derivations.md) | Five derivations: execution on 2026-10-15. Sections include 1. Family transport and concrete rays, 2. Exact special-point replay and local continuation, 3. The whole phase base and its boundary, 4. Laurent cancellation and orientation, 5… |
| [execution_receipt.json](../mub6/research/five_derivations_20261015/execution_receipt.json) | Recorded data. Fields include status, base_commit, lean_toolchain, lean_build, python_tests, lint, symbolic_receipt_sha256, special_replay_sha256, special_pair_gap_strict_lower_bound. |
| [generic_replay.json](../mub6/research/five_derivations_20261015/generic_replay.json) | Recorded data. Fields include status, point, parameter_point, roots_count, roots, system. |
| [replay_rur.py](../mub6/research/five_derivations_20261015/replay_rur.py) | Check a supplied RUR, isolate its real roots, and enclose common-ray pairs. |
| [special_replay.json](../mub6/research/five_derivations_20261015/special_replay.json) | Recorded data. Fields include status, rur, sturm_counts, real_solutions, groups, jacobians, sources, checker_sha256, python_flint_version. |
| [symbolic_receipt.json](../mub6/research/five_derivations_20261015/symbolic_receipt.json) | specified symbolic identities and three explicit bases |
| [test_rur.py](../mub6/research/five_derivations_20261015/test_rur.py) | Mutation controls for the RUR's soundness and separating-form checks. |
| [test_symbolic.py](../mub6/research/five_derivations_20261015/test_symbolic.py) | Focused negative controls for the symbolic derivation checker. |
| [verify_symbolic.py](../mub6/research/five_derivations_20261015/verify_symbolic.py) | Replay exact identities used in the five MUB(6) derivations. |

### mub6/research/g1_foundation

| Source | Contents |
| --- | --- |
| [branch_elimination_receipt.md](../mub6/research/g1_foundation/branch_elimination_receipt.md) | Branch Elimination & Case Coverage Receipt: Target C2. Sections include 1. Executive Summary, 2. Formal Branch Ledger Table, 3. Exact Mathematical Certificates, 3.1 Annihilated Entry Nullstellensatz Identity, 3.2 All-Ones Row Orthogonality… |
| [case_ledger.json](../mub6/research/g1_foundation/case_ledger.json) | omega.mub.g1_case_ledger.v1. Fields include schema, generated_at, authority_effect, firewall_line, target, coordinate_system, master_routing_theorem, branches, verification_summary. |
| [catalog_crosswalk.md](../mub6/research/g1_foundation/catalog_crosswalk.md) | Complex Hadamard Dimension 6 Catalog Crosswalk. Sections include 1. Executive Summary, 2. Catalog Crosswalk Matrix, 3. Detailed Crosswalk Analysis, 3.1 The Beauchamp–Nicoară Scope Error, 3.2 The Missing Higher-Dimensional Families ($X_6$ and… |
| [classification_manifest.json](../mub6/research/g1_foundation/classification_manifest.json) | omega.mub.g1_classification_manifest.v1. Fields include schema, generated_at, authority_effect, firewall_line, claim_status, target, moduli_components, eliminated_subvarieties, theorems. |
| [foundation_receipt.md](../mub6/research/g1_foundation/foundation_receipt.md) | Scoped Foundation Receipt & Bridge Synthesis (Prompt 09). Sections include 1. Executive Summary & Foundation Scope, 1.1 Foundation Deliverables Released in this Pass, 1.2 Explicit Global Classification Status: OPEN, 2. Independent Build and… |
| [g1_elimination_receipt.md](../mub6/research/g1_foundation/g1_elimination_receipt.md) | Master Classification & Premise G1 Elimination Receipt: Target C3. Sections include 1. Executive Summary, 2. Certified Moduli Components, 3. Discharged & Eliminated Subvarieties, 4. Formal Theorems & Axiom Footprint, 5. Claim Hygiene &… |
| [polynomial_manifest.json](../mub6/research/g1_foundation/polynomial_manifest.json) | Recorded data. Fields include meta, variable_order, variable_order_hash, monomial_order, monomial_order_hash, coefficient_hash, equations, content_hash, overall_sha256. |
| [premise_ledger.json](../mub6/research/g1_foundation/premise_ledger.json) | Recorded data. Fields include $schema, title, metadata, premises. |
| [rejection_suite_receipt.json](../mub6/research/g1_foundation/rejection_suite_receipt.json) | Recorded data. Fields include results, hashes. |
| [reuse_audit.md](../mub6/research/g1_foundation/reuse_audit.md) | Upstream Reuse Audit Report: all_hadamard_matrices_in_dimension_six. Sections include 1. Executive Summary and Primary Audit Outcomes, Explicit Tri-Fold Determination, 2. Pinned Upstream Specification & Environment, 2.1 Git Ingest & Commit… |
| [target_audit.md](../mub6/research/g1_foundation/target_audit.md) | Target and Premise Audit Report: MUB(6) G1 and Moduli Foundations. Sections include 1. Environment and File Hash Integrity, 1.1 Repository State, 1.2 Cryptographic Digests (SHA-256), 2. Type and Constructor Audit: Syntactic vs Concrete… |

### mub6/research/szollosi_vectors

| Source | Contents |
| --- | --- |
| [README.md](../mub6/research/szollosi_vectors/README.md) | Vectors unbiased to I and a Szöllősi matrix: exact computations (2026-10-15). Sections include Setup, Method, Result at (x, y, u, v) = (1, −1, 1, i), Result at a generic point, Controls, Reproduce. |

### mub6/research/szollosi_vectors/generic_point

| Source | Contents |
| --- | --- |
| [clique_check.txt](../mub6/research/szollosi_vectors/generic_point/clique_check.txt) | Warning: new maximum stack size = 2000003072 (1907.352 Mbytes). clique 1: 15 pairs exactly orthogonal: 1 clique 2: 15 pairs exactly orthogonal: 1 |
| [pt2.ms](../mub6/research/szollosi_vectors/generic_point/pt2.ms) | Source artifact in mub6/research/szollosi_vectors/generic_point. |
| [pt2_approx.txt](../mub6/research/szollosi_vectors/generic_point/pt2_approx.txt) | Source artifact in mub6/research/szollosi_vectors/generic_point. |
| [pt2_cert.json](../mub6/research/szollosi_vectors/generic_point/pt2_cert.json) | Recorded data. Fields include nreal_per_factor, factor_degrees, sols. |
| [pt2_certgraph.json](../mub6/research/szollosi_vectors/generic_point/pt2_certgraph.json) | Recorded data. Fields include groups. |
| [pt2_check.json](../mub6/research/szollosi_vectors/generic_point/pt2_check.json) | Recorded data. Fields include deg, subst_ok, factor_degrees. |
| [pt2_clq.gp](../mub6/research/szollosi_vectors/generic_point/pt2_clq.gp) | Source artifact in mub6/research/szollosi_vectors/generic_point. |

### mub6/research/szollosi_vectors/scripts

| Source | Contents |
| --- | --- |
| [analyse.py](../mub6/research/szollosi_vectors/scripts/analyse.py) | Exact graph analysis from the GP status file: 0 orthogonal, 1 unbiased, 2 neither. |
| [certgraph.py](../mub6/research/szollosi_vectors/scripts/certgraph.py) | Ball-arithmetic orthogonality / unbiasedness graph from certroots.py output. A pair is certified not orthogonal when Re or Im of &lt;v,v'&gt; excludes 0, and certified not unbiased when \|&lt;v,v'&gt;\|^2 - 6 excludes 0. Pairs whose balls contain 0 are… |
| [certroots.py](../mub6/research/szollosi_vectors/scripts/certroots.py) | Certified real solutions from an msolve rational parametrization, independent of msolve's own boxes. Real roots of each exact factor of ELIM: isolated by FLINT (arb_fmpz_poly_complex_roots), refined by Newton in ball arithmetic, then… |
| [clique_exact.gp](../mub6/research/szollosi_vectors/scripts/clique_exact.gp) | Source artifact in mub6/research/szollosi_vectors/scripts. |
| [clique_prep.py](../mub6/research/szollosi_vectors/scripts/clique_prep.py) | For the candidate cliques of certgraph.py, write a small GP file: the factors holding their rays, the coordinates reduced exactly to Q\[A\]/f (x_i = -NUM_i/(c_i DER) mod f), and each ray's (factor, root index). Usage: clique_prep.py output.par… |
| [eqs2gp.py](../mub6/research/szollosi_vectors/scripts/eqs2gp.py) | Python replay or fixture. |
| [exactcheck.py](../mub6/research/szollosi_vectors/scripts/exactcheck.py) | Exact checks on an msolve rational parametrization with python-flint: every root of the eliminating polynomial gives a solution of the input system (checked modulo ELIM), ELIM is squarefree, DER is invertible modulo ELIM, and the factor… |
| [gen.py](../mub6/research/szollosi_vectors/scripts/gen.py) | Write the msolve input for M(H): unit vectors v (v_0=1) unbiased to the columns of H. Real coordinates v_j = a_j + i b_j (j=1..5). Entries of H may contain the complex unknowns U=(au+i bu), W=(aw+i bw) (unit roots of a cubic) when a point of… |
| [gen_pt2.py](../mub6/research/szollosi_vectors/scripts/gen_pt2.py) | Exact system for M(S) at x=(-8-15i)/17, y=(56-33i)/65, u=(3+4i)/5 (all Gaussian rational). v and w=1/(uv) are the other two unit roots of t^3 - d t^2 + conj(d) t - 1, d=-phi(x,y); they satisfy w^2+(u-d)w+(u^2-du+conj d)=0. Unknown w=aw+i*bw… |
| [graph.gp](../mub6/research/szollosi_vectors/scripts/graph.gp) | Source artifact in mub6/research/szollosi_vectors/scripts. |
| [mksing.py](../mub6/research/szollosi_vectors/scripts/mksing.py) | Python replay or fixture. |
| [param.py](../mub6/research/szollosi_vectors/scripts/param.py) | Python routines include load_param. |
| [parse.py](../mub6/research/szollosi_vectors/scripts/parse.py) | Python routines include load. |
| [roots.gp](../mub6/research/szollosi_vectors/scripts/roots.gp) | Source artifact in mub6/research/szollosi_vectors/scripts. |
| [search6.py](../mub6/research/szollosi_vectors/scripts/search6.py) | Points of D with x, y, u in Q(i): u a Gaussian-rational root of t^3 - d t^2 + conj(d) t - 1. |
| [tailsols.py](../mub6/research/szollosi_vectors/scripts/tailsols.py) | Extract the real-solution boxes (last top-level element) of an msolve output without parsing the rest. |
| [togp.py](../mub6/research/szollosi_vectors/scripts/togp.py) | Write a gp data file from an msolve parametrization: elim, der, nums, lin. |

### mub6/research/szollosi_vectors/special_1_m1_1_i

| Source | Contents |
| --- | --- |
| [clique_check.txt](../mub6/research/szollosi_vectors/special_1_m1_1_i/clique_check.txt) | Warning: new maximum stack size = 2000003072 (1907.352 Mbytes). clique 1: 15 pairs exactly orthogonal: 1 clique 2: 15 pairs exactly orthogonal: 1 clique 3: 15 pairs exactly orthogonal: 1 clique 4: 15 pairs exactly orthogonal: 1 |
| [control_fake_clique.gp](../mub6/research/szollosi_vectors/special_1_m1_1_i/control_fake_clique.gp) | Source artifact in mub6/research/szollosi_vectors/special_1_m1_1_i. |
| [control_fake_clique.txt](../mub6/research/szollosi_vectors/special_1_m1_1_i/control_fake_clique.txt) | Warning: new maximum stack size = 2000003072 (1907.352 Mbytes). pair 16 not zero: -0.89442719099991587856366946749251049418 -1.7888543819998317571273389349850209884 pair 36 not zero: -0.45897258491721281241485175430172290014… |
| [special.ms](../mub6/research/szollosi_vectors/special_1_m1_1_i/special.ms) | Source artifact in mub6/research/szollosi_vectors/special_1_m1_1_i. |
| [special.par](../mub6/research/szollosi_vectors/special_1_m1_1_i/special.par) | Source artifact in mub6/research/szollosi_vectors/special_1_m1_1_i. |
| [special_approx.txt](../mub6/research/szollosi_vectors/special_1_m1_1_i/special_approx.txt) | Source artifact in mub6/research/szollosi_vectors/special_1_m1_1_i. |
| [special_cert.json](../mub6/research/szollosi_vectors/special_1_m1_1_i/special_cert.json) | Recorded data. Fields include nreal_per_factor, factor_degrees, sols. |
| [special_certgraph.json](../mub6/research/szollosi_vectors/special_1_m1_1_i/special_certgraph.json) | Recorded data. Fields include groups. |
| [special_check.json](../mub6/research/szollosi_vectors/special_1_m1_1_i/special_check.json) | Recorded data. Fields include deg, subst_ok, factor_degrees. |
| [special_result.json](../mub6/research/szollosi_vectors/special_1_m1_1_i/special_result.json) | Recorded data. Fields include rays, orth, bases, mub_pairs. |

### mub6/scripts

| Source | Contents |
| --- | --- |
| [check_manuscript_math.mjs](../mub6/scripts/check_manuscript_math.mjs) | Source artifact in mub6/scripts. |
| [compute_r7_singular_segre_sos.py](../mub6/scripts/compute_r7_singular_segre_sos.py) | Exact Stengle Positivstellensatz identity for Phase 1 Step 1.3: Subgap R7 (ENC-1147) Singular Segre Branch. |
| [compute_subgap_r6_closure_receipt.py](../mub6/scripts/compute_subgap_r6_closure_receipt.py) | Subgap R6 (Sporadic Literature Classes / Conjecture 2 Slices Reduction) Receipt Generator. |
| [execute_decisive_bifurcation_terminal_sentry.py](../mub6/scripts/execute_decisive_bifurcation_terminal_sentry.py) | Phase 4 Execution: Decisive Bifurcation Smale Sentry Terminal Receipt Generator. |
| [reflect_balanced_quadratic.py](../mub6/scripts/reflect_balanced_quadratic.py) | Validate the balanced-quadratic JSONL and format its rows and bounds as Lean literals. |
| [reflect_quadratic_lift.py](../mub6/scripts/reflect_quadratic_lift.py) | Validate the quadratic-lift JSONL and format its rows and bounds as Lean literals. |
| [reflect_szollosi_gauged.py](../mub6/scripts/reflect_szollosi_gauged.py) | Format added coefficient rows and one candidate-box exclusion as Lean literals. |
| [reflect_szollosi_native.py](../mub6/scripts/reflect_szollosi_native.py) | Format the exact native replay data as kernel-checked Lean literals. |
| [reflect_szollosi_rectangular.py](../mub6/scripts/reflect_szollosi_rectangular.py) | Format native rectangular data for exact Lean kernel checks. |
| [regen_sha256sums.py](../mub6/scripts/regen_sha256sums.py) | Deterministically (re)generate or verify deposit checksum manifests. |
| [replay_finite_corner_bridge.py](../mub6/scripts/replay_finite_corner_bridge.py) | Replay the concrete quartet bridge in a prepared, pinned external checkout. |
| [solve_r7_55gen_positivstellensatz.py](../mub6/scripts/solve_r7_55gen_positivstellensatz.py) | Subgap R7: Full 55-Generator Positivstellensatz Solver & Exact Rational Certificate Verifier. |
| [test_r7_refuses_uncomputed_identity.py](../mub6/scripts/test_r7_refuses_uncomputed_identity.py) | The R7 diagnostic must refuse a Stengle certificate it did not compute. |
| [verify_publication.contract.score.yaml](../mub6/scripts/verify_publication.contract.score.yaml) | Source artifact in mub6/scripts. |
| [verify_publication.py](../mub6/scripts/verify_publication.py) | Read-only preprint custody checks; no mathematical or publication approval. |

### mub6/tests

| Source | Contents |
| --- | --- |
| [conftest.py](../mub6/tests/conftest.py) | MUB(6) test suite configuration and path setup. |
| [test_36_check_publication_audit.py](../mub6/tests/test_36_check_publication_audit.py) | Comprehensive 36-Check Publication Review Audit Suite for MUB(6) v0.1. |
| [test_conj2_all_slice_configurations.py](../mub6/tests/test_conj2_all_slice_configurations.py) | Pytest integration test suite for Matolcsi-Weiner Conjecture 2 across all candidate slice configurations. |
| [test_gauged_reflection_wire.py](../mub6/tests/test_gauged_reflection_wire.py) | Refuse malformed or unbound candidate-box reflection inputs. |
| [test_option_b_premises.py](../mub6/tests/test_option_b_premises.py) | Exact falsification of trace-frame gauge invariance suggested for Route C. |
| [test_publication_release.py](../mub6/tests/test_publication_release.py) | Preprint release controls, including resealed stale renders and archive tampering. |
| [test_rectangular_reflection_wire.py](../mub6/tests/test_rectangular_reflection_wire.py) | Adversarial wire-boundary checks; mathematical checks run in Lean. |
| [test_remediation_b1_b11.py](../mub6/tests/test_remediation_b1_b11.py) | Comprehensive Unit Regression Tests for Remediation of Findings B1-B11 from the 1 October 2026 MUB(6) Publication & Code Review. |
| [test_remediation_m1_m4.py](../mub6/tests/test_remediation_m1_m4.py) | Direct Unit Regression Tests for Remediation of M1-M4 Findings from 1 October 2026 Publication Review. |
| [test_route_c_fourier_landing.py](../mub6/tests/test_route_c_fourier_landing.py) | Pytest integration test suite for Route C: The Fourier Landing Bypass. |
| [test_zenodo_release_archive.py](../mub6/tests/test_zenodo_release_archive.py) | Independent Test Suite for Zenodo Release Archive & Checksum Manifest. |

### mub6/zenodo/preprint

| Source | Contents |
| --- | --- |
| [mub6.md](../mub6/zenodo/preprint/mub6.md) | &lt;div align="center"&gt;# Exact reductions and quantitative bounds for mutually unbiased bases in dimension six&lt;/div. Sections include Abstract, 1. Mathematical problem and normalization, 1.1. Gauge coordinates for a fixed first Hadamard matrix… |

## Editorial sources and prior inventories


### Experiment root

| Source | Contents |
| --- | --- |
| [.gitattributes](../.gitattributes) | Checkout rules for byte-exact source and certificate files. |
| [ATTRIBUTION_AND_LICENSES.md](../ATTRIBUTION_AND_LICENSES.md) | Verbatim on-disk attribution, software/text license register (Apache-2.0 / CC BY 4.0; zero MIT), Rust `PolyForm-Noncommercial-1.0.0` dependency boundary, and pre-open-repository compliance checklist. |
| [MUB_DERIVATIONS_DAG.md](../MUB_DERIVATIONS_DAG.md) | Program dependency graph, certified `M1`–`M5` spine, `holds_on` terms, and critical path to establishing $N(6) = 3$ ($< 4$) and standalone dual-repo extraction. |
| [README.md](../README.md) | Mutually unbiased bases and invariant systems. Sections include Archive provenance. |
| [grok_research_prompt.md](../grok_research_prompt.md) | Grok research handoff · One MUB paper with attributable, reproducible results. Sections include Start here, 1. Freeze the corpus and establish credit, 2. Recover the actual Rust and DAG map, 3. Consolidate Lean under fm/lean/MUB/, 4. Write… |
| [monograph_disposition.jsonl](../monograph_disposition.jsonl) | Machine-readable 429-line disposition ledger covering 100% of tracked `HEAD` entries across the four frozen research subtrees with live SHA-256 digests, symlink/LFS dual custody, contributor/license records, and exact reconciliation to 607 `PIN` rows in `archive/source_manifest.tsv`. |
| [mub_derivations_dag.json](../mub_derivations_dag.json) | Machine-readable JSON dependency graph (`AuthorityEffect: None`) covering `DAG-01`–`DAG-08`, Routes CT/J/W to $N(6)=3$, $\mathbb H^6$ and $d=10$ frontiers, and standalone dual-repo refactoring nodes. |
| [paper.md](../paper.md) | Unified 7-part monograph: Mutually unbiased bases in dimension six and beyond (Parts I–VII, sequential chapters 1–14, preserved `#13-running-the-program` and `#exact-replays-added-on-3-december` anchors). |
| [paper_change_log.md](../paper_change_log.md) | MUB paper change log, M1–M5 milestone progression, and 10/10 December job recovery status table. |
| [paper_claim_ledger.md](../paper_claim_ledger.md) | 25-claim 5-field Terms ledger (`MUB-01`–`MUB-25`) with explicit `countermodel:`/`obstructs:` tags, PR #848 conditional boundaries, and `R6`/`R7` `NOT_A_CERTIFICATE` firewall. |
| [system_inventory.md](../system_inventory.md) | Carroll’s MUB research system in Omega Codex (pre-import Rust/Lean baseline, F11–F17 replays, 20 active `MUB.*` roots, and licensing boundaries). |

### archive

| Source | Contents |
| --- | --- |
| [README.md](../archive/README.md) | Source archive for the unified MUB paper The manifest accounts for every original path in the four source trees at revision c5735d7fd1d9e916c67e27203b0d4b987fafcd92. It contains the original path, program, Git blob, SHA-256, size, number of… |
| [source_manifest.tsv](../archive/source_manifest.tsv) | Columns include program, repository_path, git_blob, storage, sha256, bytes, paths_with_same_blob, disposition, direct_file_links_in, input_of. |

### inventory

| Source | Contents |
| --- | --- |
| [README.md](../inventory/README.md) | Sources connecting the Rust calculations to the DAG The Rust index surveys the working checkout under code/rust/. Dedicated MUB package files, tests, related representation and math sources, text matches and broader Hadamard leads carry… |
| [build.py](../inventory/build.py) | Index the working Rust sources and pinned MUB corpus and DAG using the standard library. |
| [dag_evidence.tsv](../inventory/dag_evidence.tsv) | Columns include path, git_blob, ids_printed_in_file. |
| [dag_nodes.tsv](../inventory/dag_nodes.tsv) | Columns include id, bucket, recorded_status, title, holds_on, explicit_rust_paths, existing_doc_refs. |
| [lean_intake.txt](../inventory/lean_intake.txt) | lean4/AuditMub6Axioms.lean lean4/DerivationSources/Integration/ReadyIntake50/OddCharacteristic/MubPrimePowerOddCharacteristic.lean lean4/DitaTorus.lean lean4/DitaTorus/Algebra.lean lean4/DitaTorus/Arithmetic.lean |
| [rust.tsv](../inventory/rust.tsv) | Columns include path, selection, first_topic_line, matched_term, version, sha256, explicit_node_and_artifact_field, review_mentions_by_unique_basename. |
| [test_build.py](../inventory/test_build.py) | Python replay or fixture. |
