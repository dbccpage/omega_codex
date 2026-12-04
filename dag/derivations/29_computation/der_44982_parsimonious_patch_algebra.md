---
id: "DER-44982"
code: "COMP-PARSIMONIOUS-PATCH-ALGEBRA"
title: "parsimonious_patch_algebra"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-44977"
  - "DER-44978"
  - "DER-44979"
children: []
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.ParsimoniousPatchAlgebra"
lean_theorems:
  - "shareAtMostOne_of_subset_singleton"
  - "shareAtMostOne_of_disjoint"
  - "strictlyLinear_of_bool"
  - "ag23TenFin_strictlyLinear"
  - "uniform3_mapReport"
  - "mem_reportPorts_map"
  - "shareAtMostOne_mapReport"
  - "strictlyLinear_map"
  - "ag23TenFin_allMixed_iff"
  - "ternaryPatch27_strictlyLinear_all16"
  - "extraRowCheck_iff"
  - "ternaryPatch27_exact_one"
  - "relOr3_flip"
  - "relOr3_eq_anchor_iff"
  - "detGate_iff"
  - "chainPortMap_injective"
  - "liftChainVal_chainPortMap"
  - "liftChainVal_clauseLitPort"
  - "mem_chainBlockReports_portVar"
  - "compileLinear_strictlyLinear"
  - "compileLinear_allMixed_iff"
  - "mem_allSplitVars"
  - "auxTarget_eq_u0_iff"
  - "evalSignedLit_repPol"
  - "antipodalSplitClauses_distinct"
  - "evalSignedLit_not"
  - "antipodalSplitClauses_iff"
  - "mem_allVecs"
  - "nodup_map_inj"
  - "nodup_flatMap_disj"
  - "allSumPorts_nodup"
  - "mem_allSumPorts"
  - "allSplitVars_nodup"
  - "allChainPorts_nodup"
  - "mem_allChainPorts"
  - "arbitrary_arity_linear_parsimonious"
  - "nodup_filter_local"
  - "get_indexInList"
  - "indexInList_get_of_nodup"
  - "get_append_left_local"
  - "get_finRange_local"
  - "linearParsimoniousRealized_iff_fin"
  - "arbitrary_arity_linear_parsimonious_fin"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44982: Arbitrary-Arity Finite Strictly Linear Parsimonious (`×1`) Witnessed-Difference Patch Algebra

- **Statement** Every decidable $k$-ary Boolean relation `R : (Fin k → Bool) → Bool` (for every arity `k : Nat`) is realized by an explicitly finite (`allPorts : List P` duplicate-free and exhaustive, equivalently indexed over `Fin (k + m)` via `LinearParsimoniousRealizedFin`) strictly 3-uniform, strictly linear monotone witnessed-difference patch (`StrictlyLinear`: 3 distinct ports per report and at most 1 shared port between any two distinct reports) with exact `×1` parsimonious interior extension (a unique interior realization on every allowed boundary tuple and zero on every forbidden tuple) if and only if `R` is invariant under global pole flip `b ↦ !b` (`arbitrary_arity_linear_parsimonious`, `linearParsimoniousRealized_iff_fin`, `arbitrary_arity_linear_parsimonious_fin`). At arity 3, all 16 pole-flip-invariant masks are explicitly realized on 27 vertices with 30–34 strictly linear triples (`ternaryPatch27_strictlyLinear_all16`, `ternaryPatch27_exact_one`), mechanizing the PR #526 companion census.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-44977`, `DER-44978`, and `DER-44979` feed this derivation (upgrading `DER-44978`'s repeated-port Boolean-support realization to explicit finite-carrier strict 3-uniform linearity and exact `×1` parsimony via `ag23TenPatch` from `DER-44979`), and feeds `DER-44986`, `DER-44990`, and `DER-44991`. It motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: Any relation failing global pole-flip symmetry (`R (!b) ≠ R b`) has no linear parsimonious realization (`arbitrary_arity_linear_parsimonious`); standard Tseitin NAE splitting fails `×1` parsimony (multiplicity 2 when both halves are already mixed), which is why the 3-clause deterministic self-dual gate `relOr3` (`detGate_iff`) is required. obstructs: Exact `×1` finite strictly linear realization characterizes expressible boundary signatures for all arities `k` without claiming minimum patch size or resolving `OWE-51`.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../fm/lean/Math/Computation/ParsimoniousPatchAlgebra.lean) · [Lean receipt](evidence/lean_receipts/computation_parsimonious_patch_algebra_verification.json) · [Working paper](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/witnessed_difference_erasure_paper.md)

## §1. Formal Content

Checked in `lean4/Computation/ParsimoniousPatchAlgebra.lean` (27 public theorems, 4 with 0 axioms, 43 total receipt-checked theorems, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

1. **Exact 27-vertex, 30–34-triple strictly linear `×1` ternary census (`ternaryPatch27_strictlyLinear_all16`, `ternaryPatch27_exact_one`):** Three disjoint `ag23TenPatch` copies (one per boundary coordinate, 27 ports, 30 base triples) plus one fresh-port extra NAE triple per forbidden antipodal pair (0–4 extra triples) realize all 16 ternary pole-flip-invariant relations with strict 3-uniform linearity and unique (`×1`) interior realization.
2. **Deterministic self-dual 3-to-1 gate (`relOr3`, `relOr3_flip`, `relOr3_eq_anchor_iff`, `detGate_iff`, all 0 axioms):** Defining `relOr3 u₁ u₂ u₃ := if (u₂ == u₁) && (u₃ == u₁) then u₁ else !u₁`, three distinct-variable width-3 signed NAE clauses `NAE(u₂, u₃, !t) ∧ NAE(u₁, !u₂, t) ∧ NAE(u₁, !u₃, t)` uniquely force `t = relOr3 u₁ u₂ u₃` across all 16 Boolean inputs. Chaining `m = k - 3` gates splits any width-`k` (`k ≥ 3`) antipodal-pair exclusion into `3(k - 3) + 1` distinct-variable width-3 signed NAE clauses with every auxiliary uniquely fixed by the boundary (`antipodalSplitClauses_distinct`, `antipodalSplitClauses_iff`).
3. **Variable-chain linear parsimonious compiler & explicit finite carriers (`compileLinear`, `compileLinear_strictlyLinear`, `compileLinear_allMixed_iff`, `allSumPorts_nodup`, `allSplitVars_nodup`, `allChainPorts_nodup`):** Expanding every variable into an `ag23TenPatch` chain (`ChainPort V L`) over an explicit duplicate-free exhaustive carrier `allChainPorts` compiles any distinct-variable signed NAE-3 system into a finite strictly 3-uniform, strictly linear monotone patch with exact `×1` unique lift.
4. **Arbitrary-arity finite carrier characterization (`arbitrary_arity_linear_parsimonious`, `linearParsimoniousRealized_iff_fin`, `arbitrary_arity_linear_parsimonious_fin`):** Covers `k = 0, 1, 2` and all `k = m + 3`, reindexing any `allPorts`-equipped carrier onto canonical `Fin (k + m)` with injective boundary embedding `Fin.castAdd m`.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.ParsimoniousPatchAlgebra` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_parsimonious_patch_algebra_verification.json` (`43` theorems checked, `[propext, Quot.sound]`).
- **Companion finite check:** Matches `atlas/archive/007_computation_and_information/000_from_u0_to_computation/code/check_526.py` (all 16 ternary masks on 27 vertices, 30–34 triples, `×1` exact counts).
- **Open:** Minimality of vertex/triple count for general `k`-ary relations is not claimed; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
