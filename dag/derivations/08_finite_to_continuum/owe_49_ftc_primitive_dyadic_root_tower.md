---
id: "OWE-49"
code: "FTC-PRIMITIVE-DYADIC-ROOT-TOWER"
title: "ftc_primitive_dyadic_root_tower"
stage: "08_finite_to_continuum"
status: "OWED"
uuid: "8bac6ac1-6abc-52bb-881a-e046dfd1834d"
parents:
  - "DER-176"
children:
  - "OWE-48"
ledger_rows:
  - "N23"
  - "OQ-05"
lean_module: "NONE"
lean_theorems: []
rust_oracle: null
test_tiers:
  unit: null
  integration: null
  e2e: null
  mutation: null
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-49: A Scalar Ring with a Primitive 2^n-th Root of Unity for Every n

## §1. Mathematical Statement

**Reading for presentations.** DER-176 presents a frequency at level `n` by a character built from a primitive `2^n`-th root of unity, and states that the presentations at different levels agree on the normalized sum. Every one of those statements takes the root at each level as a hypothesis. This node records that the hypothesis has no model in the repository: over the integers no level `n ≥ 2` has a primitive `2^n`-th root. What is owed is one exact scalar ring without zero divisors that carries a root at every level, with consecutive roots related by squaring, so that the levels are presentations inside one ring. Until it is supplied, the agreement of levels in DER-176 is a conditional statement, and the price is `primitive_dyadic_root_tower_terms`.

### 1.1 Context & Scope
This manuscript records an open obligation, not a result. Node `OWE-49` (`FTC-PRIMITIVE-DYADIC-ROOT-TOWER`) has bucket `OWED`, status detail `OPEN_PROOF_OBLIGATION`, DAG layer `6_OWED_BRIDGES`, and no Lean module. It belongs to rung 5 (Presentation) of `../08_spine/codex_spine.md`, which lists it under "Admitted: ... completions and limits". The `DyadicRoots` structure of DER-176 asks for one primitive root per level and assumes no compatibility between levels. This node asks for more: a compatible family with `zeta_(n+1)^2 = zeta_n`.

### 1.2 Formal Mathematical Statement
The node statement, as recorded in `dag/derivation_dag.json`:

> OWED: DER-176 takes a primitive 2^n-th root at each level as a hypothesis, and over the integers no level n >= 2 has one (no_integer_dyadic_root). Owed: one exact scalar ring without zero divisors carrying a compatible family zeta_n with zeta_(n+1)^2 = zeta_n, primitive at every level. A constructive route: the cyclotomic quotients Z[x]/(x^(2^(n-1)) + 1) with x as zeta_n, and their direct limit, with the absence of zero divisors shown for each quotient. Discharge: a core-only Lean construction meeting the PrimitiveRoot structure of DER-176 at every n. Admission: primitive_dyadic_root_tower_terms.

### 1.3 Admitted Structural Imports
- **Admissions this node defines and carries**: `primitive_dyadic_root_tower_terms` (unpriced inputs of the node: `primitive_dyadic_root_tower_terms`). In `admissions_catalog` each of them resolves to `OWE-49`.
- **Other nodes that list one of these admissions among their inputs**: no other node.
- **Carrier Domain**: Not constructed. The node statement suggests, as a constructive route, the cyclotomic quotients `Z[x]/(x^(2^(n-1)) + 1)` with `x` as `zeta_n`, and their direct limit, with the absence of zero divisors shown for each quotient. That route is a suggestion in the record; the DAG binds no module to it.

### 1.4 Governing Obligation
**What is owed.** One exact scalar ring without zero divisors carrying a compatible family `zeta_n` with `zeta_(n+1)^2 = zeta_n`, primitive at every level.

**What would discharge it.** As written in the node statement: a core-only Lean construction meeting the `PrimitiveRoot` structure of DER-176 at every `n`. To serve DER-176 the ring must also be a `Scalars` instance with `NoZeroDivisors`, and the normalized statements further need an inverse of `2^n` ones at each level; the node statement does not list that inverse among what is owed.

**What the nearest derived nodes give.** DER-176 gives the structures to be met (`PrimitiveRoot`, `DyadicRoots`), the level-1 instance over the integers (`neg_one_primitive`), the reduction `fourth_root_of_dyadic`, and the obstruction `no_integer_fourth_root`, `no_integer_dyadic_root`. DER-175 gives `gaussian_z4_sums`, a direct computation on Gaussian-integer pairs in which the characters `x ↦ i^(k x)` of Z/4 sum to 4, 0, 0, 0; the Lean header says this computation is not an instance of `Scalars`, so it does not supply a `PrimitiveRoot` at level 2.

**What it would cost.** It prices `primitive_dyadic_root_tower_terms`, resolved to this node in `admissions_catalog`; no other node lists it among its inputs, because DER-176 takes the roots as explicit hypotheses of each theorem. Discharging it would give DER-176 a model. The DAG records one outgoing bridge, to OWE-48 ("a primitive root tower is the algebraic side of the circle characters"); a root tower alone does not give the circle or its integral.

### 1.5 Claim Hygiene Scope
- **Kind of claim**: An open obligation. Its derived neighbour carries a structural obstruction on the integers (`no_integer_dyadic_root`); the owed ring has no construction, no operational specification and no performed witnessing in the repository.
- **What it supports**: That the root hypotheses of DER-176 are unmet by any scalar ring of the repository beyond level 1, and that a ring meeting them is recorded as admitted.
- **What it does not support**: That the suggested cyclotomic route works in the core-only host; no part of it is checked. Any statement about the complex roots of unity or the circle.
- **Minimum or bound**: none is claimed.
- **Narrowest defensible claim**: Over `Int`, `-1` is a primitive square root of unity and no primitive `2^(m+2)`-th root exists (DER-176); the DER-176 node statement records that no scalar ring of the repository instantiates `DyadicRoots`.
- **Next test needed**: Level 2 alone: a `Scalars` instance without zero divisors with a `PrimitiveRoot` of order 4. It would be the first model of the DER-176 hypotheses past level 1 and a test of the suggested route.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: none (`lean_module: null` in the DAG record; no receipt).
- **Documents bound to the node**: `dag/derivations/08_finite_to_continuum/integration_2026-11-11/ftc_owed.md`
- The summary table is row G3 of `dag/derivations/08_finite_to_continuum/integration_2026-11-11/ftc_owed.md`.

### 2.2 Primary Declarations & Theorems
This node binds no theorem. The statements below belong to neighbouring derived nodes and are quoted (theorem statements with line breaks collapsed and without their proofs, structures as written) to mark where the derived part stops.

From `../../../fm/lean/Math/FiniteToContinuum/DyadicCharacterStabilization.lean` (DER-176), inside `variable {R : Type} (S : Scalars R)`:

```lean
structure PrimitiveRoot (N : Nat) (ζ : R) : Prop where
  pos : 0 < N
  period : pow S ζ N = S.one
  primitive : ∀ j, 0 < j → j < N → pow S ζ j ≠ S.one
structure DyadicRoots (ζ : Nat → R) : Prop where
  root : ∀ n, PrimitiveRoot S (2 ^ n) (ζ n)
theorem neg_one_primitive : PrimitiveRoot intScalars 2 (-1)
theorem no_integer_fourth_root (z : Int) : ¬ PrimitiveRoot intScalars 4 z
theorem fourth_root_of_dyadic {ζ : R} (m : Nat) (h : PrimitiveRoot S (2 ^ (m + 2)) ζ) : PrimitiveRoot S 4 (pow S ζ (2 ^ m))
theorem no_integer_dyadic_root (m : Nat) (z : Int) : ¬ PrimitiveRoot intScalars (2 ^ (m + 2)) z
```

### 2.3 Axiom Audit & Proof Tactics
There is nothing to audit for this node. The quoted neighbours are audited in their own receipts. No statement of this manuscript is checked by Lean as a statement about the owed object.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Rust Oracle / Check Program**: none (`rust_checks` is empty in the DAG record)
- No script exercises the owed construction.

### 3.2 Algorithmic Complexity
No procedure is specified for the owed object, so no cost is stated. No lower bound or minimum is claimed.

### 3.3 Exact Arithmetic & Refusal Semantics
Nothing is computed for the owed object. The neighbouring statements use exact scalar and `Int` arithmetic.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
An obligation is not falsified; it is discharged or withdrawn. A claimed discharge would be refuted by a level at which the supplied element fails `period` or `primitive`, or by a zero divisor in the supplied ring.

### 4.2 Concrete Negative Controls & Countermodels
- `no_integer_dyadic_root` (DER-176): for every `m` and integer `z`, `¬ PrimitiveRoot intScalars (2 ^ (m + 2)) z`. The integers are a countermodel to the hypothesis being free.
- `group_ring_cancellation_fails` (DER-175): a ring with zero divisors breaks the cancellation that DER-176 relies on, so the absence of zero divisors is part of what is owed.
- No control exists for the suggested cyclotomic quotients.

### 4.3 Test Suite Integration
- **Unit Tier**: none.
- **Integration Tier**: none.
- **End-to-End Tier**: none.
- **Mutation Tier**: none.

No test is bound to this node. The tests of the neighbouring derived nodes are listed in their own manuscripts.

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `DER-176`
- **Downstream Children**: `OWE-48`

Edges as recorded in `dag/derivation_dag.json`:

- from `DER-176` (motivates_bridge; DERIVED; Normalized Character Sums Equal [k = 0] at Every Level Above the Frequency, Given Primitive Roots of Unity): the primitive root at each level is a hypothesis of every statement
- to `OWE-48` (motivates_bridge; OWED; Circle Dual U(1) and the Haar Integral of Characters, Integral of e_k Equal to [k = 0]): a primitive root tower is the algebraic side of the circle characters
