# Tetron homology classifier — claim ledger

Date: 2026-08-05
Scope: `carriers/surface_carrier.py`, `engines/harmonic.py`, `engines/classifier.py`
AuthorityEffect: **None** on every certificate. Nothing below is a GTLA/GTOC
authority terminal, and nothing below is a physical claim.

Evidence: `artifacts/tetron_homology_report.json`,
`artifacts/tetron_certificate_ledger.jsonl` (10 rows, replay-verified),
and 172 tests under `tests/`.

---

## A. Finite-exact — computed, and the computation is checked

| # | Claim | Evidence |
|---|---|---|
| A1 | The tetron-array carrier is a cochain complex: `d1 . d0 = 0` for every topology and size built. | `test_surface_carrier.py::test_cochain_relation_holds`; killed by mutation M7 (drop one edge from an island 2-cell → 43 failures). |
| A2 | `dim H^1 = 0, 1, 2` for `disk`, `cylinder`, `torus`, measured as `(E - rank d1) - rank d0`, and equal to `(2 if closed else 1) - chi`. | `test_dim_h1_matches_topology`, `test_dim_h1_agrees_with_euler_characteristic`; killed by mutation M6 (drop torus row periodicity → 48 failures). |
| A3 | The **old** `carriers/tetron_carrier.py` has `dim H^1 = 0` at every array size `T = 1..4`, despite graph cycle rank `T - 1`. Every closed residual there is `Exact` by construction. | `test_the_old_carrier_is_homologically_trivial`; measured table in `tetron_homology_design.md` §1. |
| A4 | `Phi_1([r]) = min_alpha weight(r + d0 alpha)` as implemented equals the true minimum over **all** `alpha in C^0`. | `test_harmonic.py::test_matches_brute_force_over_all_alpha` — an independent oracle enumerating `C^0`, not a basis of `im d0`. |
| A5 | `Phi_1` is constant on a cohomology class, and the reported representative is canonical (smallest bitmask among minimisers). | `test_phi1_is_constant_on_a_cohomology_class`; killed by mutation M2 (drop the tie-break). |
| A6 | The reported witness is real: `representative = residual + d0 . alpha`, re-verified inside every certificate as `phi1_verified`. | `test_representative_lies_in_the_coset`; killed by mutation C4 (stop accumulating `alpha`). |
| A7 | Class coordinates are a homomorphism `[r1 + r2] = [r1] + [r2]`, constant on a class, and `None` exactly when `r` is outside `ker d1`. | `test_class_coordinates_are_a_homomorphism`, `test_class_coordinates_are_constant_on_a_class`; killed by mutation C5. |
| A8 | Torus code distance `= min(rows, cols)`; cylinder code distance `= rows + 1`; disk has none. | `test_torus_code_distance_is_min_of_the_two_extents` and siblings; killed by mutation M4 (min → max). |
| A9 | Per-class minimum weights on a `3x4` torus are `w(h1:10) = 3`, `w(h1:01) = 4`, `w(h1:11) = 7 = 3 + 4`. A logical string must cross every lattice row **and** every column, so the diagonal class costs both. | `artifacts/tetron_homology_report.json` §census. |
| A10 | The closed-residual census is analytic and correct: each class is a coset of `im d0`, so it holds exactly `2 ** rank d0` residuals, and there are `2 ** dim H^1` classes. | `test_tetron_benchmark.py::test_analytic_census_matches_brute_force` — the formula is checked against full enumeration of `ker d1`. |
| A11 | `TypedHarmonic` is emitted **only** with an exactly-searched coset and a determined class; a capped search degrades to `ClosedResidual`. | `test_capped_search_falls_back_and_never_claims_exactness`; killed by mutations C1 and C2. |
| A12 | Certificates replay: recomputing from `(D0, D1, residual, budget)` reproduces every field and the `replay_hash`. Tampering with `terminal_status` or `phi1_weight` is detected. | `test_ledger_rows_cover_every_terminal_and_replay`, `test_ledger_replay_detects_a_tampered_*`. |
| A13 | Uniform-random residuals on a torus are ~100% `OpenObstruction` (400/400 measured), because closedness is `rank d1` independent conditions. Any census that samples uniformly and reports "all terminals occur" is wrong. | Measured during development; the benchmark therefore declares its residual families instead of sampling uniformly. |

## B. Conditional — measured but not established

| # | Statement | Status |
|---|---|---|
| B1 | **On closed residuals, the RREF normal form already attains `Phi_1`.** Exhaustively true over every closed coset of `cylinder 2x2`, `torus 2x2`, `torus 2x3`, `torus 3x3` — 16 closed cosets across 4 carriers, zero gap. | **Conjecture, weak sample.** Held as a tripwire test (`test_rref_already_attains_phi1_on_closed_residuals`) so a counterexample surfaces as a failure rather than silently. A genus-2 carrier (`dim H^1 = 4`, 16 classes) would be the first real test. Not claimed as a theorem. |
| B2 | On **non-closed** residuals the RREF normal form is strictly worse than `Phi_1` on 36–54% of cosets, max gap 4 (measured on `disk 2x2`, `cylinder 2x2`, `torus 2x2`, `torus 2x3`, and 6 random graphs). | Measured on small carriers only. This is what justifies running the search at all; B1 says it buys a *certificate* and a *label*, not a smaller number, on the closed side. |
| B3 | The corner-shared MZM idealization (adjacent islands share the MZM their coupler acts through) has the same `H^1` as a private-MZM model with explicit coupler plaquettes. | **Not verified.** Asserted in the design as assumption A2; the private-MZM variant was not built. |

## C. Complexity — stated, not benchmarked away

| # | Statement |
|---|---|
| C1 | The three-way split (`Exact` / `OpenObstruction` / `ClosedResidual`) is **polynomial** in the channel count: Gaussian elimination over GF(2). Measured 17 ms/residual at `torus 6x6` (V=36, E=72). |
| C2 | The `Phi_1` certification is **exponential in `rank d0`** as implemented: `2 ** rank d0` Gray-code steps. This is not an implementation defect that a better coder removes — minimum-weight coset representative over GF(2) is syndrome decoding, NP-hard in general, and for the graph case it is MAX-CUT on the signed channel graph. The budget makes the cost explicit and the `phi1_exact` flag makes the degradation visible. |
| C3 | At `torus 6x6` the coset has `2 ** 35` elements, so `Phi_1` is budget-capped and reports `exact=False`; the split still runs. At the same size the dense Hilbert baseline needs a `262,144 x 262,144` complex matrix (1024 GiB) and is not run at all. |

## D. Explicit non-claims

| # | Non-claim |
|---|---|
| D1 | **No `l1` vs `l2` separation.** Over GF(2) with 0/1 entries, `||v||_p^p = weight(v)` for every `p`, so `l1` and `l2` minimisation coincide *identically*, at every Betti number. What `dim H^1 >= 2` buys is **typing** — several distinct nonzero classes — not a norm gap. The real-valued `l1`-vs-`l2` Hodge comparison lives elsewhere (`ooutwire_docs/universe_anomalonica/code/hodge_l1_l2_comparison_benchmark.py`) and is a different object. |
| D2 | **No physical claim.** No physical Majorana zero modes, no topological qubit, no hardware, no NISQ compatibility, no quantum speedup. The complex is a declared finite GF(2) carrier; the tetron reading is an interpretation of that carrier, not evidence about devices. |
| D3 | **The timing comparison is not a capability comparison.** The dense Hilbert baseline computes a spectrum; the classifier computes a parity class. They answer different questions. The comparison bounds the cost of the question the classifier actually answers, at matched MZM count. |
| D4 | **`AuthorityEffect = None`.** These are diagnostic schedule classes, not FOC `ExactRepair`, not `PROVED`, not `GlobalGreen`. No certificate here mints authority. |
| D5 | **Not a decoder.** `Phi_1` on an `OpenObstruction` is the gauge-minimal residual weight, *not* the minimum-weight error consistent with the observed syndrome. Syndrome decoding is a different problem and is not implemented. |

## E. Known gaps

- Genus-2 (`dim H^1 = 4`) is not built; it is the natural next carrier and the one that would test B1.
- The private-MZM coupler-plaquette variant (B3) is not built.
- `Phi_1` uses exhaustive Gray-code search. A branch-and-bound or a planar-dual matching method would raise the exact ceiling considerably; neither is implemented.
- The Rust face has **no benchmark harness**: `crates/omega_majorana` carries the carrier, the projection and the classifier, but the timing sweep and the dense Hilbert baseline exist only in Python.
- Parity between the two faces is pinned by **static golden fixtures**, not by a live cross-language run. If the Python numbers are regenerated, `harmonic::tests::{structure,per_class_weights}_match_the_python_face` must be updated by hand.

## F. Rust face (`crates/omega_majorana`)

The same three units exist in Rust and are parity-checked against the Python numbers.

| Unit | Contents |
|---|---|
| `tetron.rs` | `Topology::{Disk, Cylinder, Torus}`, `build_tetron_array`, `TetronReport` (measured), `logical_class_representative` |
| `harmonic.rs` | `l1_harmonic_projection` (Gray code over a `Vec<u64>` bitset), `h1_basis`, `class_coordinates`, `class_representative`, `code_distance` |
| `classify.rs` | `Terminal` (5 variants), `ClassifiedReceipt`, `classify`, `classify_default` |

Reuse, not duplication: `GF2Matrix`, `Gf2CocycleClassifier::verify_boundary`, `apply_d0`,
`apply_d1`, `in_image_d0`, `gf2_add` are the crate's existing surfaces.

| # | Claim | Evidence |
|---|---|---|
| F1 | The Rust carrier reproduces the Python structure table exactly (V, E, F, `rank d0`, `rank d1`, `dim H^1`) for all 7 benchmark instances. | `harmonic::tests::structure_matches_the_python_face` — golden fixture. |
| F2 | The Rust `Phi_1` reproduces the Python per-class weights on `torus 3x4`: `h1:00 -> 0`, `h1:10 -> 3`, `h1:01 -> 4`, `h1:11 -> 7`. | `harmonic::tests::per_class_weights_match_the_python_face` — golden fixture. |
| F3 | The Rust `Phi_1` agrees with an independent brute force over all `alpha in C^0`. | `harmonic::tests::matches_brute_force_over_all_alpha`. |
| F4 | `TypedHarmonic` degrades to `ClosedResidual` under a capped budget on the Rust face too. | `classify::tests::capped_search_falls_back_and_never_claims_exactness`. |
| F5 | 79 tests pass; 8 mutations applied to the new Rust code, all 8 killed. `cargo fmt` clean; `cargo clippy` clean in the three new files. | `cargo test -j 1 -p omega_majorana`. |
