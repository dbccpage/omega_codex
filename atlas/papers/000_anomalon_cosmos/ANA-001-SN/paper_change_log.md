# ANA-001-SN Change Log

**AuthorityEffect:** None.

---

## 2026-12-11 — Aleph ownership

- Active arithmetic and grammar minima point at `fm/lean/Aleph`.
- The suite zip stays historical. `Q-01` through `Q-07` stay open.
- The `SnArithmetic.lean` header no longer defers the `S(n)` assignment. Proofs were not changed.
- Repair is not identified with minimality. The bounded three-and-five class count was not replayed.



## 2026-12-07 — Suite Ingestion & Paper Scaffold (`ANA-001-SN`)

- **Created folder structure:** `atlas/papers/000_anomalon_cosmos/ANA-001-SN/` with [`lean4/`](lean4/lakefile.lean), [`code/`](code/.gitkeep), [`code/test/`](code/test/.gitkeep), and `docs/`.
- **Moved/copied supplied attachments into [`docs/`](docs/ANA-001_Sn.md):**
  - [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) (`32,358` bytes, SHA-256 `f2e72a40e803fd8d1b8d6882e8b4b969b3f9ccc559841dd9a812ee3a481a22c1`) — byte-identical to upload `ANA-001_Sn.md`.
  - [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) (`170,237` bytes, SHA-256 `eb188849b466544b8af88ed2df9122caf16a42ff530210002ac19311bb5a5a4b`) — byte-identical to upload `ANA-001_Sn_Suite.zip`.
- **Authored suite paper, claim ledger, and changelog:**
  - [`paper.md`](paper.md) — incorporates suite summary, 12+2 module map, separation of commitments, five substantive fixes, archive Lean `4.33.0` receipt metrics (`14` modules, `416` explicit public theorems, `908` total audited constants, `7` Python check groups, `0` custom/`sorryAx`/`Classical.choice`), and top follow-up priorities.
  - [`paper_claim_ledger.md`](paper_claim_ledger.md) — registers `ANA001-PRE` through `ANA001-OPT`, renamed theorems, and open questions `Q-01..Q-07`.
  - [`paper_change_log.md`](paper_change_log.md) — this log.
- **Recorded upstream corrections carried inside `ANA-001_Sn_Suite.zip` (prior to local unpacking):**
  1. Excluded duplicate `SnTower_legacy.lean` and incomplete stub `PrimitiveDifference(4).lean`; added direct self-contained proofs in `ReportBoundary.lean`.
  2. Repaired first-report independence witness (`cm_fa_drop_report_only_singleton`).
  3. Replaced vacuous starting-stage example with `empty_expr_no_lawful_lift_to_unit`.
  4. Renamed three image-absence theorems (`neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image`).
  5. Clarified `witness_carrying_image_has_decoder` and paired `heron_step_residual` with the `x = 1/10` residual-growth finite control.
- **Pending next step:** Decide whether to extract `ANA-001_Sn_Suite.zip` modules directly into `lean4/` & `code/` (and run local `verify.py`) or refactor into compressed single-file targets, and resolve open questions `Q-01`..`Q-03`.

## 2026-12-07 — Relocate `education/002_sn/` to `ANA-001-SN/education/`

- **Moved educational `S(n)` strand (`166` files) via `git mv`:** `education/002_sn/` -> [`education/`](education/README.md).
- **Updated depth-sensitive Python repo-root lookup after moving from depth 2 to depth 5:**
  - [`education/code/check_sn.py`](education/code/check_sn.py) — replaced fixed `HERE.parents[2]` with `_find_repo_root` scanning ancestor directories for `atlas/papers/000_genesis/code/grammar`.
  - [`education/code/tests/test_sn_audit.py`](education/code/tests/test_sn_audit.py) — replaced fixed `HERE.parents[3]` with `_find_repo_root` scanning ancestor directories for `atlas/papers/000_genesis`.
  - [`education/code/README.md`](education/code/README.md) — updated example commands to `atlas/papers/000_anomalon_cosmos/ANA-001-SN/education/...`.
- **Updated active navigation links:** [`../README.md`](../README.md), [`paper.md`](paper.md), and [`../../../../education/README.md`](../../../../education/README.md), leaving historical provenance manifests, `dag/`, `000_genesis/`, and experimental logs untouched.
- **Local verification after move:** Checked `education/code/check_sn.py`, `education/code/check_mirror_witnesses.py`, and `education/code/tests/` (`pytest -q`).

## 2026-12-07 — Review of the signed prime-sum derivation

Integrated the submitted sharp dyadic argument with the modulus-one Gaussian derivation in the existing ANA-001 paper. The review records multiplicities in both residue formulas, proves the Gaussian endpoint exponent, and gives counterexamples to the shortened Vaughan identity and prime-only positivity. All three arguments are in prose. [Reviewed appendix and original submission](docs/signed_sum_audit.md)

## 2026-12-07 — Apply the checked critical-line theorem

Section 7 credits the Alpöge–Sernau proof and derives the uniform modulus-one Gaussian bound. The appendix carries it through the unit-window identity and both range estimates. [Modulus-one corollary](paper.md#7-a-signed-prime-sum-at-modulus-one) · [Rust kernel receipt](../../../../experiments/riemann_hypo/docs/grh-rust-replay.json)

Fugu’s final review enlarged the short-shift cutoff. The appendix now derives the leading diagonal coefficient from the prime number theorem and states the corresponding signed cancellation on every sufficiently large window. [Diagonal and shift estimates](../../../../experiments/riemann_hypo/docs/grh-fugu-attempt2/signed_shift_ranges.md)

## 2026-12-07 — Integrate `education/lean4` and `SnArithmetic.lean` into `ANA-001-SN/lean4`

- Moved all 8 files from `ANA-001-SN/education/lean4/` (`SnSyntax.lean`, `SnCarrier.lean`, `SnTheorems.lean`, `SnOffImage.lean`, `MirrorWitnessTransport.lean`, `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`) into [`lean4/`](lean4/lakefile.lean) via `git mv`, removed `lean4/.gitkeep`, and deleted the now-empty `education/lean4/` directory.
- Moved `experiments/anomalon_cosmos/sn_arithmetic/SnArithmetic.lean` into [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean), registered `` `SnArithmetic `` in [`lean4/lakefile.lean`](lean4/lakefile.lean), and deleted `experiments/anomalon_cosmos/sn_arithmetic/`.
- Verified `lake build` inside `atlas/papers/000_anomalon_cosmos/ANA-001-SN/lean4/` (`leanprover/lean4:v4.35.0`, all 6 roots built, exit 0, zero `sorryAx`, zero `Classical.choice`, zero custom axioms) and updated active links across `education/README.md`, `education/code/README.md`, `education/docs/mirror_witnesses_20261204/README.md`, `../README.md`, `paper.md`, `paper_claim_ledger.md`, and `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/README.md`.

## 2026-12-11 — First-admission alignment with `Aleph.ANA001`

- The integrated module [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean) now assigns `ANA-001` to `S(n)` on `leanprover/lean4:v4.35.0`.
- `first_four_terms_force_second_distinct_report` forces two distinct reports `r1 ≠ r0`, with the retained report still labelled `cZero` and the renewed report labelled `cOne`.
- `cm_fa_drop_report_only_singleton` is the one-element repair: that carrier fails only the report term, while retain, distinct, and renew hold.
- `cm_fa_drop_report_empty` is the empty-carrier boundary: report and renew both fail, and retain and distinct hold.
- `cm_fa_drop_retain_external` fails only retain. It does not state that `T_report` of the empty carrier equals itself. `cm_fa_drop_distinct_rebind` and `cm_fa_drop_renew_one_shot` each fail only that one term on a one-element carrier.
- [`paper.md`](paper.md), [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md), [`docs/sn_definition_and_review_notes.md`](docs/sn_definition_and_review_notes.md), and [`paper_claim_ledger.md`](paper_claim_ledger.md) cite those live theorems. Gaussian integers, Gaussian rationals, `heron_step_residual` at `x = 1/10`, `SubsetSchedule`, the signed prime-sum appendix, and the cost-one `LawfulLift` / `HasCapacity` step are unchanged.

## 2026-12-07 — `S(n)` Definition, Review Corrections & Applications Notes (`ANA-001-SN`)

- Added [`docs/sn_definition_and_review_notes.md`](docs/sn_definition_and_review_notes.md) recording the obstruction-guided presentation formulation $(P_n, g_n, \delta_n, m_{\mathcal A, c})$, the five corrections to the earlier `S(n)` review (`g3_binary_width_lower_bound`, single-step `ch03_counting_forces_minimal_lift`, fixed-start `a/b/c` control, `zeroCost_can_gain_report_information`, and `TFQ-0510` parameter fixing), graph-coloring / canonical-refinement / arithmetic / physics (`TFQ-0526` E20) / agentic (`TFQ-0519`) applications, source-version drift across `paper.md` / `docs/ANA-001_Sn.md` / `lean4/SnArithmetic.lean`, the §7 vs. `MirrorWitnessTransport.lean` analytic boundary, and the four-part next mathematical slice.
- Updated [`paper.md`](paper.md) (header artifacts list, §1 obstruction-guided presentation summary, §4 bounds table, and §6 next-slice priorities) and [`paper_claim_ledger.md`](paper_claim_ledger.md) (§3 header-drift note and §3a review-note bindings), leaving preserved archive files [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) and [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) untouched.
