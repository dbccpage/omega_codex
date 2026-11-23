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
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.WitnessedDifferenceErasure"
lean_theorems:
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
  - "countModels_fano_compression"
  - "marked_iff_gauge"
  - "marked_sat_iff_two_colourable"
  - "marked_sat_implies_even_closed"
  - "negGadget_length"
  - "negGadget_forces_opposite"
  - "negGadget_satisfied_by_lift"
  - "tripleToMonotone_length"
  - "signedToMonotone_length"
  - "signed_nae_iff_monotone_mixed"
  - "local_machine_iff_monotone_mixed"
  - "negGadget_eq_ofFn"
  - "negGadget_uniform_and_linear"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44977: Witnessed-Difference Erasure Threshold, Punctured-Fano ×5 Context Compression, and Clocked Machine Reduction

- **Statement** Over two fixed readout poles (`Bool`), erasing one witness bit per 3-occurrence difference report separates bipartite parity checking (`DER-155`, `DER-192`) from clocked nondeterministic computation (`DER-16200`, `DER-16210`). Six punctured Fano difference reports force boundary agreement `a = b = c` with interior multiplicity 5 in arbitrary contexts, while all seven Fano reports are unsatisfiable; a 7-report linear punctured-Fano negation gadget reduces `LocalTableau.Machine` acceptance to pure monotone `AllMixed`.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-155`, `DER-192`, `DER-16200`, and `DER-16210` feed this derivation. It motivates a bridge to `OWE-51` without settling it, and feeds `DER-44978`, `DER-44979`, and `DER-44980`.
- **Counterexamples / Excluded Scope** countermodel: The seven-triple Fano hypergraph `fanoComplete` admits zero two-pole readouts (`seven_impossible`, `fanoComplete_unsat`). obstructs: No lower bound on general polynomial-time algorithms is established, and `OWE-51` remains open.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../lean4/Computation/WitnessedDifferenceErasure.lean) · [Lean receipt](evidence/lean_receipts/computation_witnessed_difference_erasure_verification.json) · [Working paper](../../../experiments/computation/witnessed_difference_erasure/paper.md)

## §1. Mathematical Statement and Seed Custody

This derivation preserves verbatim the author's seed theorems (`forget_marks`, `six_forces_agreement`, `six_realizes_agreement`, `boundary_iff`, `replace_in_context`, `seven_impossible`, `extension_count`, all 0 axioms) inside `lean4/Computation/WitnessedDifferenceErasure.lean` (27 public theorems, 10 with 0 axioms, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`).

1. **One-bit witness erasure (`forget_marks`, `mixedBit_iff`, `mixedBit_eq_nae`):** `Mixed a b c ↔ ∃ w : Bool, Marked w a b c`.
2. **Retained witness bit = $\mathbb{Z}/2$ gauge balance (`marked_iff_gauge`, `marked_sat_iff_two_colourable`, `marked_sat_implies_even_closed`):** A list of marked reports is satisfiable iff its induced edge graph is 2-colourable in `Computation.TagColouring` (`DER-192`), which implies every closed walk has even length via `WitnessedDifference.SignedGraphBalance` (`DER-155`).
3. **Punctured-Fano exact compression (`replace_fano_in_reports`, `countModels_fano_compression`):** Merging the three boundary ports of any punctured Fano subpatch in an arbitrary hypergraph `ctx` preserves satisfiability and scales exact finite model counts by `5`.
4. **Linear monotone reduction (`negGadget_forces_opposite`, `negGadget_uniform_and_linear`, `signed_nae_iff_monotone_mixed`, `local_machine_iff_monotone_mixed`):** Using the 7-report strictly linear punctured-Fano negation gadget `negGadget`, signed NAE-3-SAT and clocked `LocalTableau.Machine` acceptance reduce directly to pure monotone `AllMixed`.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.WitnessedDifferenceErasure` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_witnessed_difference_erasure_verification.json` (27 theorems, `[propext, Quot.sound]`).
- **Exact integer census:** `experiments/computation/witnessed_difference_erasure/code/erasure_census.py` -> `evidence/erasure_census.json`.
- **Open:** `OWE-51` (`COMP-P-VERSUS-NP-OPEN`) stays `OPEN_PROOF_OBLIGATION`.
