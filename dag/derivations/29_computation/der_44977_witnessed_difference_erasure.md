---
id: "DER-44977"
code: "COMP-WITNESSED-DIFFERENCE-ERASURE"
title: "witnessed_difference_erasure"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-155"
  - "DER-192"
  - "DER-16200"
  - "DER-16210"
children:
  - "DER-44978"
  - "DER-44979"
  - "DER-44980"
  - "DER-44982"
  - "DER-44983"
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.WitnessedDifferenceErasure"
lean_theorems:
  - "choose_mark"
  - "drop_mark"
  - "forget_marks"
  - "mixedBit_iff"
  - "mixedBit_eq_nae"
  - "six_forces_agreement"
  - "six_realizes_agreement"
  - "boundary_iff"
  - "replace_in_context"
  - "seven_impossible"
  - "extension_count"
  - "allMixed_append"
  - "fanoPatch_iff_six"
  - "fanoComplete_unsat"
  - "mergePort_eq_of_agree"
  - "replace_fano_in_reports"
  - "flatMap_filter_length"
  - "allBits_add_four"
  - "allBits_length"
  - "getD_append_left"
  - "getD_append_four"
  - "checkAllMixed_append_lt"
  - "block_count_eq"
  - "sum_if_five"
  - "filter_length_eq_of_eq"
  - "countModels_fano_compression"
  - "xor_eq_true_iff_ne"
  - "marked_iff_gauge"
  - "marked_sat_iff_two_colourable"
  - "marked_sat_implies_even_closed"
  - "negGadget_length"
  - "negGadget_forces_opposite"
  - "negGadget_satisfied_by_lift"
  - "tripleToMonotone_length"
  - "signedToMonotone_length"
  - "liftAssignment_lit"
  - "val_from_opposite"
  - "signed_nae_iff_monotone_mixed"
  - "local_machine_iff_monotone_mixed"
  - "negGadget_eq_ofFn"
  - "negGadgetAt_distinct"
  - "negGadgetAt_linear"
  - "negGadget_uniform_and_linear"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44977: Witnessed-Difference Erasure Threshold, Punctured-Fano ×5 Context Compression, and Clocked Machine Reduction

- **Statement** Over two fixed readout poles (`Bool`), erasing one witness bit per 3-occurrence difference report separates bipartite parity checking (`DER-155`, `DER-192`) from clocked nondeterministic computation (`DER-16200`, `DER-16210`). Six punctured Fano difference reports force boundary agreement `a = b = c` with interior multiplicity 5 on boundary-agreeing ambient assignments in arbitrary contexts (`countModels_fano_compression`), while all seven Fano reports are unsatisfiable; a 7-report linear punctured-Fano negation gadget (`negGadget_uniform_and_linear`) compiles signed NAE-3-SAT and clocked `LocalTableau.Machine` acceptance to 3-occurrence pure monotone `AllMixed` reports of length `22 * nClauses` (`signedToMonotone_length`, `local_machine_iff_monotone_mixed`).
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-155`, `DER-192`, `DER-16200`, and `DER-16210` feed this derivation. It motivates a bridge to `OWE-51` without settling it, and feeds `DER-44978`, `DER-44979`, `DER-44980`, `DER-44982`, and `DER-44983`.
- **Counterexamples / Excluded Scope** countermodel: The seven-triple Fano hypergraph `fanoComplete` admits zero two-pole readouts (`seven_impossible`, `fanoComplete_unsat`); on an empty context (`countModels 3 [] = 8`), unfiltered ambient counting overcounts legal boundary readings (`countModels 7 fanoPatch = 10 = 5 × 2`, not `5 × 8`), so the exact `×5` law requires the boundary-equality filter `ρ a = ρ b ∧ ρ b = ρ c` (or a quotiented boundary coordinate); the machine compiler `signedToMonotone` emits 3-occurrence reports that inherit repeated ports such as `(flag, bot, bot)` from `SATGraphGadgets.cnf_to_nae`, so strict 3-uniform linearity is established here only for the individual `negGadget` (`negGadget_uniform_and_linear`). obstructs: No lower bound on general polynomial-time algorithms is established, and `OWE-51` remains open.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/WitnessedDifferenceErasure.lean) · [Lean receipt](evidence/lean_receipts/computation_witnessed_difference_erasure_verification.json) · [Working paper](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Mathematical Statement and Seed Custody

This derivation preserves verbatim the author's seed theorems (`forget_marks`, `six_forces_agreement`, `six_realizes_agreement`, `boundary_iff`, `replace_in_context`, `seven_impossible`, `extension_count`, all 0 axioms) inside `lean4/Computation/WitnessedDifferenceErasure.lean` (27 public theorems, 10 with 0 axioms, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`).

1. **One-bit witness erasure (`forget_marks`, `mixedBit_iff`, `mixedBit_eq_nae`):** `Mixed a b c ↔ ∃ w : Bool, Marked w a b c`.
2. **Retained witness bit = $\mathbb{Z}/2$ gauge balance (`marked_iff_gauge`, `marked_sat_iff_two_colourable`, `marked_sat_implies_even_closed`):** A list of marked reports is satisfiable iff its induced edge graph is 2-colourable in `Computation.TagColouring` (`DER-192`), which implies every closed walk has even length via `WitnessedDifference.SignedGraphBalance` (`DER-155`).
3. **Punctured-Fano exact compression (`replace_fano_in_reports`, `countModels_fano_compression`):** Merging the three boundary ports of any punctured Fano subpatch in an arbitrary context `ctx` preserves satisfiability and scales the exact count of boundary-agreeing ambient assignments (`countModelsFiltered` with `ρ a = ρ b ∧ ρ b = ρ c`, equivalently quotienting the three boundary ports to one coordinate) by `5`. On an empty context (`ctx = []`), `countModels 7 fanoPatch = 10 = 5 × 2`.
4. **Monotone 3-occurrence machine reduction (`negGadget_forces_opposite`, `negGadget_uniform_and_linear`, `signedToMonotone_length`, `signed_nae_iff_monotone_mixed`, `local_machine_iff_monotone_mixed`):** Each individual 7-report punctured-Fano negation gadget `negGadget` is strictly 3-uniform and linear; `signedToMonotone` compiles signed NAE-3-SAT and clocked `LocalTableau.Machine` acceptance into pure monotone 3-occurrence `AllMixed` reports of length `22 * nClauses` (retaining repeated-port triples such as `(flag, bot, bot)` from `SATGraphGadgets.cnf_to_nae`).

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.WitnessedDifferenceErasure` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_witnessed_difference_erasure_verification.json` (27 theorems, `[propext, Quot.sound]`).
- **Exact integer census:** `atlas/archive/007_computation_and_information/000_from_u0_to_computation/code/erasure_census.py` -> `evidence/erasure_census.json`.
- **Open:** `OWE-51` (`COMP-P-VERSUS-NP-OPEN`) stays `OPEN_PROOF_OBLIGATION`.
