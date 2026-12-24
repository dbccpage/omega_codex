---
id: "OWE-48"
code: "FTC-CIRCLE-DUAL-AND-HAAR-INTEGRAL"
title: "ftc_circle_dual_and_haar_integral"
stage: "08_finite_to_continuum"
status: "OWED"
uuid: "3213660d-9da1-58e6-a073-2b5b9ae88de5"
parents:
  - "DER-175"
  - "DER-176"
  - "OWE-49"
  - "OWE-47"
children: []
ledger_rows:
  - "N23"
  - "N30"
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

# OWE-48: Circle Dual U(1) and the Haar Integral of Characters, Integral of e_k Equal to [k = 0]

## §1. Mathematical Statement

**Reading for presentations.** The finite nodes present a frequency `k` by a character of Z/N and read it by a normalized sum, and DER-176 states that this readout is `[k = 0]` at every dyadic level above the frequency. This node records the object those finite presentations are meant to present: the circle U(1), its characters `e_k`, its normalized Haar measure, and the integral of `e_k`, equal to 1 for `k = 0` and 0 otherwise. Whether the finite readout and that integral are the same number is not decided in the repository's core-only Lean, because the circle and its measure are not there. The price is `circle_haar_integral_terms`: the circle and the integral supplied by a declared analysis host, plus the identification with the finite sums.

### 1.1 Context & Scope
This manuscript records an open obligation, not a result. Node `OWE-48` (`FTC-CIRCLE-DUAL-AND-HAAR-INTEGRAL`) has bucket `OWED`, status detail `OPEN_PROOF_OBLIGATION`, DAG layer `6_OWED_BRIDGES`, and no Lean module. It belongs to rung 5 (Presentation) of `../08_spine/codex_spine.md`, which lists it under "Admitted: ... completions and limits". The node statement says the owed result is carried today only in the Mathlib-dependent legacy file `atlas/archive/030_finite_to_continuum/lean4/circle_haar.lean` (`finiteCircleAverage_eq_haar`, `dyadic_character_haar_limit`), which the repository's core-only Lean cannot import. That file is present in this checkout and declares both names; it was not built for this manuscript.

### 1.2 Formal Mathematical Statement
The node statement, as recorded in `dag/derivation_dag.json`:

> OWED: The circle group U(1), its characters e_k, the normalized Haar measure, and the integral of e_k equal to 1 for k = 0 and 0 otherwise, as the value that the normalized dyadic sums of DER-176 and the normalized finite sums of DER-175 take. Carried today only in the Mathlib-dependent legacy file atlas/archive/030_finite_to_continuum/lean4/circle_haar.lean (finiteCircleAverage_eq_haar, dyadic_character_haar_limit), which this repository's core-only Lean cannot import. Discharge: a statement over a declared analysis host with the circle and its measure supplied, plus the identification with the finite sums of DER-176. Admission: circle_haar_integral_terms.

### 1.3 Admitted Structural Imports
- **Admissions this node defines and carries**: `circle_haar_integral_terms` (unpriced inputs of the node: `circle_haar_integral_terms`). In `admissions_catalog` each of them resolves to `OWE-48`.
- **Other nodes that list one of these admissions among their inputs**: no other node.
- **Carrier Domain**: Not constructed: the circle group, a measure on it, and an integral. The carried neighbours work over an abstract `Scalars R` and over `Int`.

### 1.4 Governing Obligation
**What is owed.** The circle group U(1), its characters `e_k`, the normalized Haar measure, and the integral of `e_k` equal to 1 for `k = 0` and 0 otherwise, as the value that the normalized dyadic sums of DER-176 and the normalized finite sums of DER-175 take.

**What would discharge it.** As written in the node statement: a statement over a declared analysis host with the circle and its measure supplied, plus the identification with the finite sums of DER-176. Two parts, then: the integral in a host that has one, and an equality between that integral and the stable value of the finite sums. The DAG binds neither to this node, and the node statement says the core-only Lean cannot import the legacy file that carries the integral.

**What the nearest derived nodes give.** DER-175 gives the finite sums for one cyclic group: `normalized_trivial` (value 1) and `normalized_nontrivial` (value 0). DER-176 gives the same value `[k = 0]` at every dyadic level with `2^n > |k|` (`dyadic_normalized_stabilization`) and for finite Laurent polynomials the constant coefficient (`dyadic_polynomial_normalized`), all under supplied primitive roots and inverses. DER-174 gives characters with values in residues `j < N`, standing for the turns `j/N`, with the circle not constructed. These are finite identities; none of the three constructs a measure, an integral or a limit object.

**What it would cost.** It prices `circle_haar_integral_terms`, resolved to this node in `admissions_catalog`; no other node lists it among its inputs. The DAG records two incoming owed bridges, so the cost is not independent of them: from OWE-49 ("a primitive root tower is the algebraic side of the circle characters") and from OWE-47 (the selected integers with the discrete topology "have the circle as their dual"). A declared analysis host is itself an input beyond `S0_lean_core_host`; the node statement does not name one.

### 1.5 Claim Hygiene Scope
- **Kind of claim**: An open obligation. Its derived neighbours are formal distinctions over declared scalars; the owed integral has no operational specification and no performed witnessing in the repository.
- **What it supports**: That the finite readout `[k = 0]` is carried and that its reading as a Haar integral on the circle is admitted, not derived, in the core-only host.
- **What it does not support**: Any statement about the circle, a measure, an integral or a limit as a checked result of this repository's Lean; any claim that the legacy Mathlib file has been rebuilt or audited here.
- **Minimum or bound**: none is claimed.
- **Narrowest defensible claim**: The repository's core-only Lean carries normalized finite character sums equal to `[k = 0]` under stated hypotheses; the circle integral with the same value is carried only in a Mathlib-dependent legacy file outside the build.
- **Next test needed**: A choice of analysis host and a statement of the identification with `dyadic_normalized_stabilization`. Both are design choices to be agreed before any implementation.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: none (`lean_module: null` in the DAG record; no receipt).
- **Documents bound to the node**: `dag/derivations/08_finite_to_continuum/integration_2026-11-11/ftc_owed.md`
- Legacy file named by the node: `atlas/archive/030_finite_to_continuum/lean4/circle_haar.lean` (Mathlib; present, not built here). The summary table is row G2 of `dag/derivations/08_finite_to_continuum/integration_2026-11-11/ftc_owed.md`.

### 2.2 Primary Declarations & Theorems
This node binds no theorem. The statements below belong to neighbouring derived nodes and are quoted (theorem statements with line breaks collapsed and without their proofs, structures as written) to mark where the derived part stops.

From `../../../fm/lean/Math/FiniteToContinuum/CharacterOrthogonality.lean` (DER-175), inside `variable {R : Type} (S : Scalars R)`:

```lean
theorem normalized_trivial (N : Nat) (c : Character S N) (h : ∀ x, c.χ x = S.one) (inv : R) (hinv : S.mul inv (sumTo S (fun _ => S.one) N) = S.one) : S.mul inv (sumTo S c.χ N) = S.one
theorem normalized_nontrivial (hz : NoZeroDivisors S) (N : Nat) (c : Character S N) (y : Nat) (hy : c.χ y ≠ S.one) (inv : R) : S.mul inv (sumTo S c.χ N) = S.zero
```

From `../../../fm/lean/Math/FiniteToContinuum/DyadicCharacterStabilization.lean` (DER-176), same context:

```lean
theorem dyadic_normalized_stabilization (hz : NoZeroDivisors S) {ζ : Nat → R} (hr : DyadicRoots S ζ) (k : Int) (n : Nat) (hb : k.natAbs < 2 ^ n) (inv : R) (hinv : S.mul inv (sumTo S (fun _ => S.one) (2 ^ n)) = S.one) : S.mul inv (sumTo S (freqChar S (hr.root n) k).χ (2 ^ n)) = (if k = 0 then S.one else S.zero)
theorem dyadic_polynomial_normalized (hz : NoZeroDivisors S) {ζ : Nat → R} (hr : DyadicRoots S ζ) (ts : List (Int × R)) (n : Nat) (hb : ∀ t ∈ ts, t.1.natAbs < 2 ^ n) (inv : R) (hinv : S.mul inv (sumTo S (fun _ => S.one) (2 ^ n)) = S.one) : S.mul inv (sumTo S (polyAt S (hr.root n) ts) (2 ^ n)) = constCoeff S ts
```

### 2.3 Axiom Audit & Proof Tactics
There is nothing to audit for this node. The quoted neighbours are audited in their own receipts. No statement of this manuscript is checked by Lean as a statement about the owed object.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Rust Oracle / Check Program**: none (`rust_checks` is empty in the DAG record)
- No script exercises the owed integral.

### 3.2 Algorithmic Complexity
No procedure is specified for the owed object, so no cost is stated. No lower bound or minimum is claimed.

### 3.3 Exact Arithmetic & Refusal Semantics
Nothing is computed for the owed object. The neighbouring statements use exact scalar arithmetic and take no limit.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
An obligation is not falsified; it is discharged or withdrawn. A discharge would be refuted if the supplied integral of `e_k` differed from the stable finite value `[k = 0]` for some `k`.

### 4.2 Concrete Negative Controls & Countermodels
- `group_ring_cancellation_fails` (DER-175) and `no_integer_dyadic_root` (DER-176) bound the finite side: the finite value needs scalars without zero divisors and primitive roots that the integers do not have beyond level 1.
- No control exists for the circle, the measure or the integral in this repository's checks.

### 4.3 Test Suite Integration
- **Unit Tier**: none.
- **Integration Tier**: none.
- **End-to-End Tier**: none.
- **Mutation Tier**: none.

No test is bound to this node. The tests of the neighbouring derived nodes are listed in their own manuscripts.

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `DER-175`, `DER-176`, `OWE-49`, `OWE-47`
- **Downstream Children**: none

Edges as recorded in `dag/derivation_dag.json`:

- from `DER-175` (motivates_bridge; DERIVED; Exact Character Orthogonality over Scalars without Zero Divisors, with a Group-Ring Negative Control): the normalized finite sums are the finite side of the Haar integral of characters
- from `DER-176` (motivates_bridge; DERIVED; Normalized Character Sums Equal [k = 0] at Every Level Above the Frequency, Given Primitive Roots of Unity): the normalized dyadic sums take the value [k = 0] owed as the Haar integral
- from `OWE-49` (motivates_bridge; OWED; A Scalar Ring with a Primitive 2^n-th Root of Unity for Every n): a primitive root tower is the algebraic side of the circle characters
- from `OWE-47` (motivates_bridge; OWED; Integer Threads on the Dyadic Dual: Selecting the Subgroup Z of Z_2 and Giving It the Discrete Topology Are Two Admissions; the Topological Route (Circle Topology, Completion U(1)) Is a Third Construction): the integers selected by OWE-47 and given the discrete topology (OWE-47 a2) have the circle as their dual
