# Errata: wrong or weaker claims in the TFQM and PFP Rust sources

These were found while checking the rating-2 TFQM (`dag/`, `code/`) and PFP Rust files against exact recomputation, from 2026-11-11 to 2026-11-12. Do not build on the left-hand reading. Each entry names the source and the value that was checked.

The checking modules are not on main. They are parked unregistered on branch `claude/project-thread-0lequq`, commit `ee5bba9`, under `research/integration/tfqm_pfprust_2026-11-11/parked_t2b_t3/`, as acceptance tests for later milestones.

## Wrong values

| Source | Says | Checked value |
|---|---|---|
| PFP `wdp_joint_continuum.rs`, comment on line 13 | Neville extrapolation 99562368/35 | 20241820/7. The same file asserts this value on line 240, and DER-181 `neville_at_zero` agrees |
| PFP elementary-function `elementary.rs`, line 514 | enclosure width comment | the comment does not match the computed width |
| TFQM anomaly dossier | cubic hypercharge trace coefficient (3/4)(3 − N_c) | (3 − N_c)/4 |
| TFQM classical-6j record | 814 Biedenharn–Elliott tuples with twice-spins ≤ 3 | its own enumeration gives 1207, and all 1207 satisfy the identity |
| TFQM configuration-space summary | rank_Q d₂ = 7 for UD₂(K₅) | rank_Q 15 and rank_F2 14, so b₁ = 6 over Q and H₁ = Z⁶ ⊕ Z/2. The intake map `units/tfqm_other-0` also gives these ranks backwards |
| TFQM/PFP Rust `ising_f` (q-Racah level 2) | described as the Ising F-symbols | it differs from the catalog Ising F in 6 entries, and the unit-fixing gauge invariant d_σ F^{σσσ}_σ[0,0] is −1 against +1. Both satisfy the pentagon, but they are not gauge-equivalent |
| TFQM Mub4 notes | two commuting nonzero labels share one of the five lines | false. ZI and IX commute and lie on lines 0 and 1 |
| TFQM trace-norm notes | the trace-zero dual norm of a Hermitian M is 2‖M‖_op (6 on the fixture) | it is the spectral spread λ_max − λ_min (5 on the fixture) |
| TFQM channel notes | Bloch contraction characterises dissipation | false. Dephasing and a measure-and-prepare channel both have norm one, and a replacement channel stretches an affine distance by a factor of 100 |
| TFQM cochain test summary | δf(1,1) = 0 for all four f | true only for normalised f. In general δf(1,1) = f(0) |
| TFQM `has_y_junction_exchange_cycle` | flag for the Y graph | the flag is False on K₁,₃ itself |
| TFQM fermion notes | the single-particle basis has no alternating signs | holds for exp(−βH). The Euler transfer of the 27-path census has eigenvalue −1/3, so its sum has a negative term |

## Literals presented as computations

- **PFP `mub/odd_prime_weyl.rs`:** the "checked_identities" are string literals. The file computes only the closed-form counts p²(p−1), p³(p−1) and gcd(2, p).
- **TFQM and PFP Rust Mednykh values:** these are literal products, not counts. The genus-two counts were recounted as 2176 for Q8 and 486 for S3, and SL(2,5) gives 1080 and 3309120.
- **TFQM area-law docstring:** it says S3 is brute-forced, but only Q8 is enumerated.
- **TFQM Stone–von Neumann census** (`stone_von_neumann_census`, `verify_central_character_classification`): this is a declared formula, not a computation.
- **TFQM `Mub4GaloisFieldContextuality.lean`:** `scaled_overlap_d4` and `valuation_purity_d4` are literals.
- **TFQM pentachoron fields:** the area, action and Cayley trace fields are literals.

## Weaker than stated

- **PFP `cabello_obstruction.rs` gcd test:** the test is one-sided. A gcd of 1 does not imply that a valuation exists.
- **PFP Čech F2 decision:** the reported dimension is the cokernel of δ₀ on the overlap space of a degree-two cover. It is not H¹.
- **Legacy Fine-converse code:** it checks only that disjoint separator intervals come with a violated facet. The extension direction is built at run time and is not a stated result.
- **TFQM `gleason.rs` `verify_pseudo_state_diagonal_witness`:** diag(1/2, 1/2, 1/2, −1/2) is negative on a Cabello ray, so it is a weaker witness than ρ₂.
- **TFQM Weyl commutant:** the hypothesis covers the diagonal only, not the shift commutation the title names. The characteristic-p statements carry an unneeded primality hypothesis.
- **PFP `pfp_u1_selector_segment.rs`:** it searches orders up to 12 and reports order 0 as "infinite". The TFQM Lean `u345_infinite_order` does state infinite order.
- **FrontierClassical6j docstring:** it claims P and the full 24-element group are invariant, but the record says this was not checked. Recomputation finds S and P invariant under all 24 symmetries.
- **TFQM Ising check:** it uses float quantum dimensions with a 1e-12 tolerance.
- **Census prose:** it cites an independent Python implementation that is not in the sources at the pinned revisions.

## Errors in the intake specification (not in the sources)

- **Path-separation floor:** "entrywise max ≥ η/(‖l‖_∞‖d‖_∞)" is false. The source, PFP `loss_curvature.rs`, states and computes the entrywise l1 floor.
- **Sphere lemma:** it needs squares modulo 4, not modulo 8.
