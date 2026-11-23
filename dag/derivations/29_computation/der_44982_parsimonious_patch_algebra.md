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
  - "ag23TenFin_strictlyLinear"
  - "uniform3_mapReport"
  - "shareAtMostOne_mapReport"
  - "strictlyLinear_map"
  - "ag23TenFin_allMixed_iff"
  - "ternaryPatch27_strictlyLinear_all16"
  - "ternaryPatch27_exact_one"
  - "relOr3_flip"
  - "relOr3_eq_anchor_iff"
  - "detGate_iff"
  - "chainPortMap_injective"
  - "compileLinear_strictlyLinear"
  - "compileLinear_allMixed_iff"
  - "mem_allSplitVars"
  - "antipodalSplitClauses_distinct"
  - "antipodalSplitClauses_iff"
  - "mem_allVecs"
  - "arbitrary_arity_linear_parsimonious"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44982: Arbitrary-Arity Strictly Linear Parsimonious (`×1`) Witnessed-Difference Patch Algebra

- **Statement** Every decidable $k$-ary Boolean relation `R : (Fin k → Bool) → Bool` (for every arity `k : Nat`) is realized by a finite strictly 3-uniform, strictly linear monotone witnessed-difference patch (`StrictlyLinear`: 3 distinct ports per report and at most 1 shared port between any two distinct reports) with exact `×1` parsimonious interior extension (a unique interior realization on every allowed boundary tuple and zero on every forbidden tuple) if and only if `R` is invariant under global pole flip `b ↦ !b` (`arbitrary_arity_linear_parsimonious`). At arity 3, all 16 pole-flip-invariant masks are explicitly realized on 27 vertices with 30–34 strictly linear triples (`ternaryPatch27_strictlyLinear_all16`, `ternaryPatch27_exact_one`), mechanizing the PR #526 companion census.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** `DER-44977`, `DER-44978`, and `DER-44979` feed this derivation (upgrading `DER-44978`'s repeated-port Boolean-support realization to strict 3-uniform linearity and exact `×1` parsimony via `ag23TenPatch` from `DER-44979`). It motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: Any relation failing global pole-flip symmetry (`R (!b) ≠ R b`) has no linear parsimonious realization (`arbitrary_arity_linear_parsimonious`); standard Tseitin NAE splitting fails `×1` parsimony (multiplicity 2 when both halves are already mixed), which is why the 3-clause deterministic self-dual gate `relOr3` (`detGate_iff`) is required. obstructs: Exact `×1` strictly linear realization characterizes expressible boundary signatures for all arities `k` without claiming minimum patch size or resolving `OWE-51`.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../lean4/Computation/ParsimoniousPatchAlgebra.lean) · [Lean receipt](evidence/lean_receipts/computation_parsimonious_patch_algebra_verification.json) · [Working paper](../../../experiments/computation/witnessed_difference_erasure/paper.md)

## §1. Formal Content

Checked in `lean4/Computation/ParsimoniousPatchAlgebra.lean` (20 public theorems, 4 with 0 axioms, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

1. **Exact 27-vertex, 30–34-triple strictly linear `×1` ternary census (`ternaryPatch27_strictlyLinear_all16`, `ternaryPatch27_exact_one`):** Three disjoint `ag23TenPatch` copies (one per boundary coordinate, 27 ports, 30 base triples) plus one fresh-port extra NAE triple per forbidden antipodal pair (0–4 extra triples) realize all 16 ternary pole-flip-invariant relations with strict 3-uniform linearity and unique (`×1`) interior realization.
2. **Deterministic self-dual 3-to-1 gate (`relOr3`, `relOr3_flip`, `relOr3_eq_anchor_iff`, `detGate_iff`, all 0 axioms):** Defining `relOr3 u₁ u₂ u₃ := if (u₂ == u₁) && (u₃ == u₁) then u₁ else !u₁`, three distinct-variable width-3 signed NAE clauses `NAE(u₂, u₃, !t) ∧ NAE(u₁, !u₂, t) ∧ NAE(u₁, !u₃, t)` uniquely force `t = relOr3 u₁ u₂ u₃` across all 16 Boolean inputs. Chaining `m = k - 3` gates splits any width-`k` (`k ≥ 3`) antipodal-pair exclusion into `3(k - 3) + 1` distinct-variable width-3 signed NAE clauses with every auxiliary uniquely fixed by the boundary (`antipodalSplitClauses_distinct`, `antipodalSplitClauses_iff`).
3. **Variable-chain linear parsimonious compiler (`compileLinear`, `compileLinear_strictlyLinear`, `compileLinear_allMixed_iff`):** Expanding every variable into an `ag23TenPatch` chain (`ChainPort V L`) and attaching each clause literal to a fresh never-reused non-junction port (`slot 1` = port `2` for positive, `slot 3` = port `4` for negated) compiles any distinct-variable signed NAE-3 system into a strictly 3-uniform, strictly linear monotone patch with exact `×1` unique lift.
4. **Arbitrary-arity theorem (`arbitrary_arity_linear_parsimonious`):** Covers `k = 0, 1, 2` (with `EQ_2` and `NEQ_2` each realized by one `ag23TenFin` on ports `(0, 1)` and `(0, 4)`) and all `k = m + 3` via `antipodalSplitClauses` + `compileLinear`.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.ParsimoniousPatchAlgebra` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_parsimonious_patch_algebra_verification.json` (20 theorems, `[propext, Quot.sound]`).
- **Companion finite check:** Matches `experiments/computation/witnessed_difference_erasure/sources/review_526_witnesses/check_526.py` (all 16 ternary masks on 27 vertices, 30–34 triples, `×1` exact counts).
- **Open:** Minimality of vertex/triple count for general `k`-ary relations is not claimed; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
