---
id: "DER-44978"
code: "COMP-DIFFERENCE-PATCH-ALGEBRA"
title: "difference_patch_algebra"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-44977"
children:
  - "DER-44979"
  - "DER-44980"
  - "DER-44982"
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.DifferencePatchAlgebra"
lean_theorems:
  - "mixed_flip"
  - "allMixed_flip"
  - "boundaryRealized_poleFlip_invariant"
  - "splitNae_nil"
  - "splitNae_one"
  - "splitNae_two"
  - "splitNae_three"
  - "splitNae_cons4"
  - "splitNae_mono"
  - "splitNae_vars_lt"
  - "val_congr_lt"
  - "holds_nae_iff"
  - "holds_nae_pair_iff"
  - "splitNae_spec"
  - "antipodalLits_maxVarLt"
  - "litMixed_antipodalLits_iff"
  - "chainSplits_spec"
  - "decode_encodeMonoPort"
  - "vec_mem_allBits"
  - "evalFin_list"
  - "allBits_len_eq"
  - "poleFlip_invariant_boundaryRealized"
  - "boundary_relation_classification"
  - "eq2NonLinear_boundary_iff"
  - "eq2NonLinear_count"
  - "twoEdgeTree_boundary_iff"
  - "twoEdgeTree_count_histogram"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44978: Exact Classification of Boundary Relations Realized by Witnessed-Difference Patches

- **Statement** A decidable $k$-ary Boolean relation `R : (Fin k → Bool) → Bool` is boundary-realizable by a finite monotone 3-occurrence witnessed-difference patch (`BoundaryRealized`, permitting repeated ports) if and only if `R` is invariant under global pole flip `b ↦ !b`. Concrete patches exhibit distinct interior multiplicities: a 5-vertex non-linear patch forces binary equality `EQ_2` with multiplicity 4, and a 2-edge tree on 4 boundary ports forbids `(0,0,1,1)` and `(1,1,0,0)` with non-uniform multiplicity histogram `0:2, 1:10, 2:4`.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-44977` feeds this derivation via `negGadget`. It feeds `DER-44979`, `DER-44980`, and `DER-44982` (which upgrades this to strictly 3-uniform linear `×1` parsimonious realization), and motivates a bridge to `OWE-51`.
- **Counterexamples / Excluded Scope** countermodel: Any relation breaking pole-flip symmetry (`R (!b) ≠ R b`) is excluded from `BoundaryRealized` (`boundaryRealized_poleFlip_invariant`); `twoEdgeTree` shows that even a 2-edge acyclic patch on 4 boundary ports yields non-uniform interior counts (`0`, `1`, and `2`); `BoundaryRealized` here permits repeated ports and non-unit multiplicities (strict linearity and `×1` parsimony are established separately in `DER-44982`). obstructs: Uniform constant-factor counting compression does not hold across arbitrary boundary patches, and realizing arbitrary pole-flip-invariant relations does not fix minimum patch size.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/DifferencePatchAlgebra.lean) · [Lean receipt](evidence/lean_receipts/computation_difference_patch_algebra_verification.json) · [Working paper](../../../atlas/papers/007_computation_and_information/000_aleph_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Formal Content

Checked in `lean4/Computation/DifferencePatchAlgebra.lean` (15 public theorems, 4 with 0 axioms, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

- **Necessity (`mixed_flip`, `allMixed_flip`, `boundaryRealized_poleFlip_invariant`):** Global pole negation preserves every `Mixed` report, so every projected boundary relation is pole-flip-invariant.
- **Sufficiency (`splitNae_spec`, `chainSplits_spec`, `decode_encodeMonoPort`, `poleFlip_invariant_boundaryRealized`, `boundary_relation_classification`):** Any decidable pole-flip-invariant $k$-ary Boolean relation is realized by splitting antipodal forbidden-pair clauses into width-3 signed NAE clauses and compiling signed literals with `negGadget` from `DER-44977`.
- **Concrete multiplicity witnesses (`eq2NonLinear_boundary_iff`, `eq2NonLinear_count`, `twoEdgeTree_boundary_iff`, `twoEdgeTree_count_histogram`):** Non-linear 5-vertex `EQ_2` has interior multiplicity `4` on `00`/`11` (0 axioms), and the 2-edge tree on 4 boundary ports has multiplicity histogram `0:2, 1:10, 2:4` (0 axioms).

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.DifferencePatchAlgebra` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_difference_patch_algebra_verification.json` (15 theorems, `[propext, Quot.sound]`).
- **Exact integer census:** All 16 ternary pole-flip-invariant relations verified in `atlas/papers/007_computation_and_information/000_aleph_to_computation/witnessed_difference_erasure/evidence_packets_sources.md (`evidence/erasure_census.json`)` (`9` linear and `7` non-linear in the baseline Fano-gadget census; upgraded to all `16` strictly linear and `×1` parsimonious in `DER-44982`).
- **Open:** Minimality of patch vertex/edge counts across general arities is not claimed; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
