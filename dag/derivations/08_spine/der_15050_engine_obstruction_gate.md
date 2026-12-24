---
id: "DER-15050"
code: "SPINE-TEST4-ENGINE-OBSTRUCTION-GATE"
title: "Wave 2 Test 4 Lean Adapter & Provenance Link: Image-Scoped Factor/MinResidue Decision, Stage A/B Separation, F_2 Dual-Mask Soundness, and anomalon#1715 Binding"
stage: "08_spine"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.EngineObstructionGate"
lean_file: "fm/lean/WitnessedDifference/EngineObstructionGate.lean"
parents:
  - "DER-13000"
  - "DER-13002"
  - "DER-13004"
  - "DER-14502"
  - "OWE-11000"
rust_checks:
  - "code/rust/math/information_theory/information/engine_obstruction_gate.rs"
  - "code/rust/checks/checks_g07/tests/test_engine_obstruction_gate.rs"
  - "code/rust/checks/checks_g09/tests/test_engine_obstruction_gate_mutations.rs"
holds_on:
  - "S0_lean_core_host"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-15050: Engine Obstruction Gate Lean Adapter and Cross-Repository Link (`H_transfer`, `OWE-11000`)

Review addendum (2026-11-19): [the Hypothesis H review](hypothesis_h_review/README.md)
distinguishes pinned foreign test reports from independently performed replay.
The local provenance comparator checks recorded metadata, and the local
Stage A adapter receives a supplied refusal option. Neither verifies the
foreign runtime's disk checks or activation policy. [DER-15051](der_15051_engine_certificate_boundary.md)
repairs capacity enforcement in the independent Rust certificate verifiers
without changing this module's Lean source or historical receipts. OWE-11000
remains open; merge alone is not evidence of deployment or fulfilment of every
operational obligation. The earlier pinned execution claims below retain their
source attribution and were not re-executed in Anomalon by this review.

Wave 2 Test 4 (`H_transfer`) adapter and provenance link on pinned post-#337 base `17dab78b`,
connecting the live Woland + Hella obstruction gate implemented in `anomalon` PR
`https://github.com/dbccpage/anomalon/pull/1715` (`bf2add110785df7065f454e35776774e0c5346c9`)
back to `omega_codex` derivations `DER-14502` (`WitnessedDifference.LocalGlobalObstructionSchema`)
and `DER-13002..13004` (`Reasoning.ReportDescent`, `Reasoning.ReportClosure`) with zero new terms
(`S0_lean_core_host` only).

## 1. Mathematical Statement

**Claim label: DERIVED.** Layer: formal constructive decision adapter and structural soundness
link over decidable finite carriers.

Let `n : Nat` and let `Q, A : Type` carry `[DecidableEq Q]` and `[DecidableEq A]` (with no
`Inhabited A` requirement). Given `q : Fin n -> Q` and `a : Fin n -> A`:

1. **Image-scoped `Factor q a` and lex-first `MinResidue q a`:**
   - `Factor q a` stores deduplicated observed rows `rows : List (Q x A)` (`(rows.map Prod.fst).Nodup`),
     satisfying `lookupRow rows (q i) = some (a i)` for every `i : Fin n` and
     `lookupRow rows rho = none` for every unseen report `rho` outside the observed image
     (`factor_unseen_none`). At `n = 0`, `factorEmpty` produces `rows = []` even when `A = Empty`
     (`factor_empty_over_empty_carrier`).
   - `MinResidue q a` carries a colliding pair `(i, j)` (`i < j`, `q i = q j`, `a i != a j`) that
     is lexicographically smallest among all colliding pairs.
   - `factor_minResidue_exclusive`: `Factor q a -> MinResidue q a -> False` on the same validated table.
   - `minResidue_unique_pair`: any two `MinResidue q a` witnesses have identical index pairs `(i, j)`.
2. **Constructive total Stage B decision and Stage A / Stage B separation:**
   - `decideTable n q a : Sum (Factor q a) (MinResidue q a)` computes either a first-occurrence
     `Factor q a` or the unique lex-first `MinResidue q a` constructively without quotient choice.
   - `nonempty_factor_iff_fibre_constant`: `Nonempty (Factor q a) <-> forall i j, q i = q j -> a i = a j`.
   - `nonempty_minResidue_iff_not_fibre_constant`:
     `Nonempty (MinResidue q a) <-> exists i j, q i = q j /\ a i != a j`.
   - `evaluateGate stageA q a` models 3-way precedence (`stageARefused` vs `stageBFactor` vs
     `stageBResidue`): `stageA_refusal_never_emits_stageB` establishes that any Stage A refusal
     (`missingScope`, `digestMismatch`, `slotTransplant`, `invalidTerms`, `capacityExceeded`)
     returns `stageARefused err` and never emits a Stage B `Factor` or fabricates a Stage B
     `MinResidue`; `stageB_total_when_stageA_ok` establishes exact Stage B completeness when
     Stage A succeeds.
3. **Adapters to `DER-14502` and `DER-13002..13004`:**
   - Whenever `F : Fin f -> Fin n -> Fin r`, `a : Fin n -> Int`, and `q : Fin n -> Q` satisfy
     `forall i j, Same F i j <-> q i = q j`:
     - `factor_iff_recoverable_and_descends`: `Nonempty (Factor q a) <-> Recoverable F a`,
       `Nonempty (Factor q a) <-> Descends q a`, and `Nonempty (MinResidue q a) <-> ¬ Recoverable F a`.
     - `adapter_to_localGlobalObstructionSchema` (with constructive maps `factorToSchemaGlobalSec`
       and `minResidueToSchemaObstruction`): links `Factor q a` to
       `(reasoningClosureInstance F a).GlobalExists` and `MinResidue q a` to
       `Nonempty (reasoningClosureInstance F a).ObstructionWitness`.
     - `adapter_r12_decideTable`: on `ReportClosure.r12` vs `a3`, singleton `r12 0` yields lex-first
       `MinResidue` `(0, 1)` and `¬ Recoverable`, whereas joint `(r12 0, r12 1)` yields a 3-row
       `Factor` returning `none` on the unseen report `(1, 0)`.
4. **`F_2` parity solution / dual-mask soundness and declared conjunction soundness:**
   - `dotF2_transpose` establishes `w^T (A x) = (w^T A) x` over `Bool` (`xor` / `&&`), yielding
     `parity_dual_mask_sound` (`(w^T A = 0 /\ w^T b = 1) -> forall x, A x != b`) and
     `parity_solution_dual_mask_exclusive`.
   - Concrete parity witnesses: `cycle3_parity_dual_mask_witness` (`x + y = 0, y + z = 0, z + x = 1`,
     dual mask `(1, 1, 1)`) and `mermin_peres_parity_separation` (6x9 Mermin-Peres odd target
     refuted by dual mask `(1,1,1,1,1,1)` vs even target solved by `x = 0`).
   - `conjunction_witness_obstruction_exclusive` and `conjunction_requires_both_positive` establish
     that declared conjunction requires both positive witnesses (`Factor` and `ParitySolution`) and
     is refuted by either obstruction (`MinResidue` or `ParityDualMask`).

## 2. Lean 4 Correspondence and Dependencies

Module: `WitnessedDifference.EngineObstructionGate`
(`fm/lean/WitnessedDifference/EngineObstructionGate.lean`).
Dependencies verified via `#print axioms` on all 35 exported theorems: strictly within
`{propext, Quot.sound}` (zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `admit`,
zero `native_decide`).

## 3. Pinned Cross-Repository `anomalon#1715` Provenance and Rust Replay

| Provenance Field | Pinned Value |
|---|---|
| `anomalon` PR | `https://github.com/dbccpage/anomalon/pull/1715` (`state: OPEN`, `isDraft: false`, NOT merged) |
| `anomalon` Commit SHA | `bf2add110785df7065f454e35776774e0c5346c9` (merged against `origin/main` `2d332c0b21`, `23` files: `21` Test 4 incl. embedded `pinned_derivation_dag_17dab78b.json` + `2` Stage 8 `omega_solvers`) |
| Pinned `omega_codex@17dab78b` `dag/derivation_dag.json` SHA-256 | `ad9b0b08a0c6b45d9cd47a03ab0bfe4577712a1827e242fbb05373707484a640` (re-verified against pinned git blob `17dab78b:dag/derivation_dag.json` in `test_engine_obstruction_gate.rs`) |
| Frozen 60-case benchmark manifest (`benchmark_inputs.json`) SHA-256 | `984ead269fb5079c8a9cf7d0fb97592c8a5e11de8512239185ab28f308f222a8` |
| Frozen held-out benchmark confusion matrix | `Total = 60`, `TP = 21`, `TN = 39`, `FP = 0`, `FN = 0` (exact `(outcome_bit, reason_variant, exact_certificate)` in Rust memory+disk and Python `hella.py` -> `omega_symbol_game`) |
| `anomalon` verified test suites on `bf2add1107` | Rust: `544 passed; 0 failed` (across 14 targets incl. `bout_claim_terms_gate`, `swarm_learning_stage9`, `claim_terms_gate_conformance`); Python `pytest`: `72 passed; 0 failed`; `AuthorityEffect: None`; zero floats/panics/unchecked indexing in production gate modules |

Local `omega_codex` Rust verification:
- Kernel mirror: `code/rust/math/information_theory/information/engine_obstruction_gate.rs` (zero floats, zero
  `unwrap`/`expect`/`panic!`, total equivalence `Eq` bounds on generic `Q, A` verified by a
  `compile_fail` doctest, `validate_provenance_metadata` separated from strict pinned
  `verify_provenance_receipt`, and 100% checked arithmetic and bounds-checked slice lookups
  returning typed `Refused`).
- Finite check suite: `code/rust/checks/checks_g07/tests/test_engine_obstruction_gate.rs` (4 tests
  covering `decide_table`, Stage A precedence, `F_2` parity & conjunction, pinned git blob SHA-256
  check of `17dab78b:dag/derivation_dag.json`, pinned `anomalon#1715` provenance, and typed
  `Refused` paths).
- Lean statement mutations: `code/rust/checks/checks_g09/tests/test_engine_obstruction_gate_mutations.rs`
  (`6/6` genuinely false statement mutations `M01..M06` rejected under `OMEGA_TEST_LEAN_MUTATIONS=1`).

## 4. Honest Assessment of `OWE-11000` (Against `der_13000_claim_terms.md`)

In `dag/derivations/12_reasoning/der_13000_claim_terms.md` and `dag/derivation_dag.json`,
`OWE-11000` (`ENGINE-CLAIM-TERMS-PORT`) owes:
1. Porting `Terms`, `Receipt`, `Claim`, and the one-claim terms check (preserving the rule that an
   `IMAGINED` provider owes no `supplies_terms` link) into `anomalon`'s `omega_engine`.
2. Running on actual Woland output where each reported result carries its terms and a receipt
   re-read from disk before reporting.
3. A local benchmark of refusals on missing, changed, or transplanted receipts and unresolved terms.

**Status of `OWE-11000`: STAYS OPEN (narrowed to merge and main-branch deployment of
`anomalon#1715`).**
All three technical obligations (plus Stage B report-descent and `F_2` parity obstruction gating)
are implemented and independently audited PASS in `anomalon` PR `#1715` (`bf2add1107`,
`Total = 60, TP = 21, TN = 39, FP = 0, FN = 0`, `544/544` Rust, `72/72` Python pytest). However,
because `anomalon#1715` is currently an **unmerged open PR** rather than merged and deployed on
`anomalon` `main`, `OWE-11000` is NOT marked discharged here; discharging `OWE-11000` awaits merge
of `anomalon#1715` onto `anomalon` `main` and a subsequent ledger pin commit.

## 5. Terms and Claim Hygiene Summary

Terms: `S0_lean_core_host` only (`0` new terms; `$0.00` external API spend).

1. **What it supports:** In Lean 4.33.0 core, `decideTable` constructively separates image-scoped
   `Factor q a` (total at `n = 0` even for `A = Empty`, `none` outside observed image) from the
   unique lex-first `MinResidue q a`, connects both directly to `DER-14502` and `DER-13002..13004`,
   keeps Stage A refusals strictly separated from Stage B residues, establishes `F_2` dual-mask and
   conjunction soundness, and binds the pinned `omega_codex@17dab78b` DAG blob SHA-256 to audited
   `anomalon` PR `#1715` (`bf2add1107`, `FP = 0`, `FN = 0` on 60 frozen held-out cases).
2. **What it does not support:** It does not establish that `anomalon#1715` is already merged or
   deployed on `anomalon` `main`, does not discharge `OWE-11000` prior to merge, does not verify
   the truth of arbitrary natural-language statements outside declared finite tables/parity systems,
   and does not grant operational authority (`AuthorityEffect: None`).
3. **Narrowest defensible claim:** Under `S0_lean_core_host` with zero new terms, the formal
   obstruction-gate contract of `DER-14502` / `DER-13002..13004` and `F_2` dual-mask soundness
   transfers without semantic weakening to `anomalon` PR `#1715` (`bf2add1107`), achieving
   `TP = 21, TN = 39, FP = 0, FN = 0` on the frozen 60-case benchmark.
4. **Next test needed:** Review and merge `anomalon#1715` onto `anomalon` `main` (per user
   authorization), run the live post-merge CI/regression suite on `anomalon` `main`, and pin the
   merged commit SHA in a follow-up `omega_codex` ledger update to discharge `OWE-11000`.
