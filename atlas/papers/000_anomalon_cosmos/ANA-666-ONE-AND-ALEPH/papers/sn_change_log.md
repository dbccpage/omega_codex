# ANA-001-SN Change Log

**AuthorityEffect:** None.

---

## 2026-12-15 — Manuscript reconciliation: abstract costs, two contracts, Q-01, Q-06, located owners, absent suite paths (`ANA-001-SN`)

- **Quantities:** Near the `S(n)` convention, `P_n`, `S^n = g(P_n)`, `Lambda_n`, `E_n`, `k_n`, and `m` are named. `S^{n+1} = S^n` does not imply `P_{n+1} = P_n`. `same_repair_different_rule` stays one `Bool` readout.
- **`Q-10`:** `Response.fresh` and the stage index `g` are abstract response costs, not a witnessed glyph collection. No third accounting system was added. `SnKernel.lean` was not edited.
- **Contracts:** `SnKernel` feasibility preserves old report distinctions. `Aleph.ReportCapacity.LawfulLift` additionally asks for glyph embed, retract, forget, and the other fields in `0.1.5.0.0.ReportCapacity.lean`. The contracts are not identified. No converse theorem was found.
- **`Q-08`:** On a `Tower`, `NovelSummary` only needs the current summary to differ from the prefix summaries given by `tower_mem_prefix`. `LengthSeparating` remains the hypothesis of `tower_novel`. No new Lean theorem was added.
- **`Q-03`:** Stays open. The compiled bound remains `history_advances_le_image_gap`.
- **`Q-01`:** Two questions. A weaker-map extension of an empty carrier can be expressed with supplied host structure. Whether `<>` itself generates the initial admission stays open.
- **`Q-06`:** Names `realized_fiber_decode_iff`, `subtype_decoder_of_section`, `subtype_decoder_iff_fiber_constant`, both `listed_factor_exists` declarations, and `witness_carrying_image_has_decoder`. Constructive representative selection without a supplied section, listing, or source witness remains. The band is not closed.
- **Owners:** The listed Aleph files are located owners, not declaration-by-declaration equivalence. The `SnCarrier` and `SnPresentation` namespace bodies match the Aleph copies compared. Paper-local `old_image_base` uses `decide_eq_true`. `fm/lean/Aleph/0.4.4.0.125.SnTheorems.lean` still uses `beq_self_eq_true`. The proof was not ported.
- **Paths:** `docs/ANA-001_Sn_Suite.zip`, `docs/ANA-001_Sn.md`, `docs/sn_definition_and_review_notes.md`, `docs/signed_sum_audit.md`, `docs/sn.md`, and `education/README.md` are absent. Live manuscript links no longer tell the reader to unpack the zip. Present code entry points are `code/sn_single.py` and `code/test/test_sn_single.py`.
- **§7:** The Gaussian-smoothed signed prime sum is not derived from `S(n)`. It is a downstream application. The section was not deleted.
- **Not done:** No Lean edit, no new theorem, no build in this pass.

## 2026-12-15 — One `S(n)`, Rule I admission, image-gap bound, renewal sufficiency, Heron docstring, `old_image_base` (`ANA-001-SN`)

- **`S(n)`:** §1.4's meaning is used in §6.1. `P_n` is the presentation, `S^n = g(P_n)` is glyph stock, and `k_n` is the fresh-glyph increment when `F` is nonempty. Established infeasibility sets `m_{A,c} = +∞` and does not supply a `k_n`. §1.7 adds `g_readmitted`. `readmit_live` already states `live' = surviving (live) 1 0` and `fresh' = fresh`. `SnAntiAdmission.lean` was not edited.
- **Rule I:** `same_repair_different_rule` in [`lean4/SnKernel.lean`](lean4/SnKernel.lean). One `Bool` identity readout at `fresh = 0` is internal under `identityAdmittedPolicy` and not under `newOperationPolicy`. `EvolutionStep.minimalLift` requires `0 < k`. `EvolutionStep.eliminate` remains the zero-cost constructor and does not test prior admission.
- **Image gap:** `history_advances_le_image_gap` compiled (`[propext]`). With `ReportDec`, an initially separated list, and a nodup card, `History.advances h + reps.length ≤ card`, including zero-glyph advances. This is not a bare `|X| - |im r_0|` on every `History`. `History` was not extended. The bridge from repertoire growth to the next stage's cases or obligations is not proved. `Q-03` stays open.
- **`Q-08`:** `(Tower, LengthSeparating, TowerExpressible)` stays a sufficient package with the existing omission countermodels. `consecutive_prefix_renews_without_pairwise_length_separation` (`[propext, Quot.sound]`) shows pairwise `LengthSeparating` is not necessary for the `List.range` tower in `prefixSummaryRegime`. `tower_novel`'s hypothesis was not changed.
- **Heron:** the `heron_step_residual` docstring states the identity and the `x = 1/10` growth from `199/100` to `39601/400`. It does not claim contraction or convergence.
- **Axioms:** `SnTheorems.old_image_base` is proved by `decide_eq_true` and `#print axioms` reports `[propext]`. `lake build SnKernel` exit `0` (`30` prints: `23` `[]`, `6` `[propext]`, `1` `[propext, Quot.sound]`; `0 sorryAx`; no `Classical.choice` in the log, which replays `SnArithmetic`). `lake build SnRenewal` exit `0` (`16` prints: `2` `[]`, `1` `[propext]`, `13` `[propext, Quot.sound]`; `0 sorryAx`; no `Classical.choice` in that log). The `SnOffImage` prints in the same toolchain show no `Classical.choice`. No package-wide zero is claimed. `SnAntiAdmission.lean` was not rebuilt.

## 2026-12-12 — Compile & Axiom-Audit `Q-08` Renewal Package (`SnRenewal.lean`) & `Q-09` Anti-Admission Calculus (`SnAntiAdmission.lean`) (`ANA-001-SN`)

- **Added [`lean4/SnRenewal.lean`](lean4/SnRenewal.lean) (`Q-08`):**
  - Formalized the 3-term renewal package (`Tower`, `LengthSeparating`, `TowerExpressible`), showing `tower_novel`, `renewal_package_forces_novel_and_renew`, `tower_extends`, `renewal_unbounded`, and `package_supplies_first_admission` (bridging to `SnArithmetic.FirstAdmission`).
  - Checked that `Unit` / subsingleton carriers block `LengthSeparating ∧ TowerExpressible` (`subsingleton_blocks_renewal`, `mark_carrier_blocks_renewal`) and that each of the three terms can fail while the other two hold (`mark_sustains_first_step_only`, `mark_const_renews_without_novelty`, `cm_drop_tower`). `Q-08` remains `OPEN` from bare `<>`.
- **Added [`lean4/SnAntiAdmission.lean`](lean4/SnAntiAdmission.lean) (`Q-09`):**
  - Formalized a declared finite-universe four-status (`absent`, `admitted`, `withdrawn`, `prohibited`) / four-event (`admit`, `withdraw`, `prohibit`, `readmit`) calculus with typed refusals, showing `withdrawal_reversible_prohibition_permanent`, `readmit_zero_fresh`, `run_preserves_closed`, `run_keeps_protected`, per-event `surviving` laws (`admit_live`, `withdraw_live`, `readmit_live`, `prohibit_live`), `run_accounting` (`live + retired ≤ fresh`), `demand_erasure_is_not_satisfaction`, `satisfaction_needs_admitted_witness`, and finite witness `bool_run_receipt` / `bool_refusals`.
- **Registered & compiled (`lakefile.lean`, `lake build SnRenewal SnAntiAdmission`, `leanprover/lean4:v4.35.0`, `Init`-only, exit `0`, zero warnings on both new files):**
  - `SnRenewal.lean`: `15` audited declarations (`2` `[]`, `1` `[propext]`, `12` `[propext, Quot.sound]`; `0 sorryAx`, `0 Classical.choice`, `0` custom axioms).
  - `SnAntiAdmission.lean`: `29` audited declarations (`22` `[]`, `7` `[propext, Quot.sound]`; `0 sorryAx`, `0 Classical.choice`, `0` custom axioms).
- **Updated [`paper.md`](paper.md) and [`paper_claim_ledger.md`](paper_claim_ledger.md)** with the observed compilation receipts, `Unit`-mark obstruction, and scope boundaries.

---

## 2026-12-12 — Compile & Axiom-Audit `(C, S)` Kernel (`SnKernel.lean`, `Q-10` Discharged) & `Q-08` Narrowing (`ANA-001-SN`)

- **Added [`lean4/SnKernel.lean`](lean4/SnKernel.lean) and registered `` `SnKernel `` in [`lean4/lakefile.lean`](lean4/lakefile.lean):**
  - Implemented the `(C, S)` comparison/sameness kernel (`Same`, `distinct_of_receipts`, `apart_without_diagonal_no_distinct`), general and equality obstructions (`RelO`, `relO_blocks_respecting_factor`, `EqO`, `eqO_blocks_factor`), certified step kernel (`Stage`, `Demand`, `O`, `Response`, `Preserves`, `Resolves`, `Policy`, `Feasible`, `Step`, `History`, `S_hist`, `S_additive`, `rule_one_blocks_unnecessary_fresh_glyph`), concrete step witnesses (`first_minimal_lift_step`, `zero_glyph_growth_step`, `zero_glyph_growth_gains_distinction`), continuation countermodel (`separated`, `separated_no_obstruction`, `separated_no_step`, `self_containing_repertoire_halts`), `Q-08` renewal investigation against `SnArithmetic.FirstAdmission` (`first_admission_forces_eqO_on_constant_report`, `EndogenousRegime`, `NovelSummary`, `RenewAt`, `minimal_renewal_forces_fresh_report`, `minimal_renewal_forces_obstruction_on_collapse`, `cm_drop_novel_summary_self_containing`, `first_admission_four_term_independence_bundle`), and `Q-09` boundary checks (`surviving`, `retention_branch_additive`, `erasure_breaks_monotonicity`).
  - Compiled via `lake build SnKernel` under pinned `leanprover/lean4:v4.35.0` (`Init`-only, exit `0`): `18` audited declarations report `does not depend on any axioms` (`[]`) and `first_minimal_lift_step` reports `[propext]` (`0 sorryAx`, `0 Classical.choice`, `0` custom axioms).
- **Updated [`paper.md`](paper.md) and [`paper_claim_ledger.md`](paper_claim_ledger.md):**
  - Recorded the `SnKernel.lean` compilation and `#print axioms` receipts, marked `Q-10` as `DISCHARGED`, and recorded the narrowed `Q-08` boundary (`NovelSummary ∧ RenewAt` forces `r_new ∉ L`, while deriving those terms from bare `<>` stays `OPEN`).

---

## 2026-12-12 — Canonical $S^n$ Definition, `(C, S)` Notation, and Continuation Obstruction (`ANA-001-SN`)

- **Updated [`paper.md`](paper.md):**
  - Integrated the canonical, structure-independent definition of $S^n := g(P_n)$ across §1.1–§1.7 using `(C, S)` comparison-and-sameness notation (replacing `(D, Z)`, with `Pol` for `Policy P` in `Step` and explicit disambiguation between bare `S` / `S_R` / `S_Q` sameness predicates and `S^n` / `S(n)` / `S(h)` / `S_hist` glyph stock).
  - Added the 7-row foundational commitment table, opaque-inscription and first-admission `(C, S)` non-sameness section (§1.2), first obstruction $O(a, b) := S_R(C_R(r_a, r_b)) \land \neg S_Q(C_Q(q_a, q_b))$ and Rule I / Rule II sufficiency-and-necessity commitments (§1.3), additive law $S^{n+1} = S^n + k_n$ under retention alongside $m_{\mathcal A, c}(P, \nu)$ (§1.4), $\Gamma = \{A\}$ zero-glyph-cost structural growth table and symbol disambiguation (§1.5), proposed certified-step kernel (`Step`, `History`, `S_additive`) marked explicitly as an **uncompiled specification candidate** (§1.6), and the `separated_no_obstruction` two-case countermodel, candidate retained-repertoire renewal, anti-admission erasure equation $g_{\mathrm{surviving}}'$, and complete generative cycle (§1.7).
  - Added Five-Field Claim Card `ANA001-DEF-01` in §4, added `ANA001-DEF-01` (`SPECIFICATION_CANDIDATE (UNCOMPILED)`) and `Q-08..Q-10` (`OPEN`) in §5, appended priority 5 in §6, and updated §8's Claim-Hygiene Summary while leaving `Q-01..Q-07`, `MSS-2 != S(2)`, §6.1, §7, and archived suite receipt metrics intact.
- **Updated [`paper_claim_ledger.md`](paper_claim_ledger.md):**
  - Added the `(C, S)` Notation Fence, §1a (`ANA001-DEF` inventory cross-linking compiled `Aleph` / `SnPresentation` counterparts vs. uncompiled kernel items and metatheoretic modeling notes), and open frontier obligations `Q-08` (endogenous renewal), `Q-09` (general anti-admission / erasure calculus), and `Q-10` (kernel compilation and axiom audit).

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
- Verified `lake build` inside `atlas/papers/000_anomalon_cosmos/ANA-001-SN/lean4/` (`leanprover/lean4:v4.35.0`, all 6 roots built, exit 0). The package-wide zero-`Classical.choice` reading of this sentence is withdrawn; see the 2026-12-15 entry. `SnTheorems.old_image_base` is now proved without `beq_self_eq_true`, and `#print axioms` reports `[propext]`. Active links were updated across `education/README.md`, `education/code/README.md`, `education/docs/mirror_witnesses_20261204/README.md`, `../README.md`, `paper.md`, `paper_claim_ledger.md`, and `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/README.md`.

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
