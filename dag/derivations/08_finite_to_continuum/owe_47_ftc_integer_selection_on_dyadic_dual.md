---
id: "OWE-47"
code: "FTC-INTEGER-SELECTION-ON-DYADIC-DUAL"
title: "ftc_integer_selection_on_dyadic_dual"
stage: "08_finite_to_continuum"
status: "OWED"
uuid: "7230638e-0252-52b8-80a8-8a88971ac63a"
parents:
  - "DER-177"
children:
  - "OWE-10"
  - "OWE-48"
ledger_rows:
  - "N23"
  - "N26"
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

# OWE-47: Integer Threads on the Dyadic Dual: Selecting the Subgroup Z of Z_2 and Giving It the Discrete Topology Are Two Admissions; the Topological Route (Circle Topology, Completion U(1)) Is a Third Construction

## §1. Mathematical Statement

**Reading for presentations.** The dyadic tower presents a dual object by threads, one finite index per level. DER-177 states that these finite presentations do not tell an integer's thread from any other: the inverse-of-three thread is no integer's, and each of its finite prefixes is a natural number's. This node records what must be admitted before the dual may be read as the integers and its own dual as the circle. On the discrete route two separate admissions are needed, first selecting the integer threads and then giving them the discrete topology; the node statement says the selection alone changes no dual. A second, topological route is a different construction with its own owed parts. So the sameness of "the dual of the tower" and "the integers" is not decided by the finite presentations; its price is the two named admissions.

### 1.1 Context & Scope
This manuscript records an open obligation, not a result. Node `OWE-47` (`FTC-INTEGER-SELECTION-ON-DYADIC-DUAL`) has bucket `OWED`, status detail `OPEN_PROOF_OBLIGATION`, DAG layer `6_OWED_BRIDGES`, and no Lean module. It belongs to rung 5 (Presentation) of `docs/codex_spine.md`, which lists it under "Admitted: ... completions and limits". The mathematical content of the three constructions (a1), (a2), (b) is a written argument, recorded in the node statement and in the two notes it cites. None of it is mechanized. In particular the statements that the threads form the 2-adic integers Z_2, that the dual of Z_2 is Z[1/2]/Z, and the characterization of the 2-adically continuous characters of Z are prose here, not Lean.

### 1.2 Formal Mathematical Statement
The node statement, as recorded in `dag/derivation_dag.json`:

> OWED: Three constructions must be kept apart. (a) Discrete route. For the discrete Pruefer group A = Z[1/2]/Z, the direct limit of the dyadic tower, the dual is the compact group of compatible character threads, the 2-adic integers Z_2, and the dual of Z_2 is A again, not U(1). The integer threads form a proper subgroup Z of Z_2; DER-177 carries that the inverse-of-three thread is a thread of no integer while every finite prefix of it agrees with a natural number, so the finite tower alone does not pick out Z. Reaching U(1) from here takes two separate admissions. (a1) Selection (dyadic_integer_thread_selection_admission): choose the subgroup Z of Z_2. Selected, Z carries the 2-adic topology it inherits, in which the subgroups 2^n Z are the neighbourhoods of 0 and Z is dense in Z_2. A character chi of Z is continuous there exactly when chi(2^n) = chi(1)^(2^n) tends to 1, that is, when chi(1) is a root of unity of order a power of 2 (write chi(1) = exp(2 pi i t): for t = m / 2^k, chi is trivial on 2^k Z; for t not a dyadic rational the binary digits of t change infinitely often, and at each change, digits n + 1 and n + 2 differing, the fractional part of 2^n t lies in [1/4, 3/4], so chi(2^n) stays away from 1); so the continuous dual of the selected Z is A again, and selection alone changes no dual. (a2) Retopologization (integer_thread_discrete_topology_admission): give the selected Z the discrete topology. Every character is then continuous, and the dual is U(1). This step, not the selection, produces the circle, and it does not follow from (a1). (b) Topological route. Give A the topology it inherits as the dyadic roots of unity inside the circle. A continuous character of A is uniformly continuous on a dense subgroup and extends to the completion U(1), so the continuous characters are indexed by Z. But A with this topology is not locally compact, so the reflexivity of locally compact Pontryagin duality does not apply to A: the dual of the discrete Z is the completion U(1), not A. Owed for (b): the topology, the characterization of the continuous characters as Z, and the completion of A to U(1) with its relation to the dual of Z. Reading the dual as Z and its dual as U(1) is therefore a priced input on either route, and on the discrete route it costs both (a1) and (a2). Written argument: atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md sections 3-4 and lane_e_character_duality_completion.md. Discharge: for (a1), a Lean statement naming the integer selection as a hypothesis, with the inverse-of-three thread as the countermodel; for (a2), a statement that the characters of Z continuous for the 2-adic topology are those trivial on some 2^n Z (finite at each n), with the discrete topology as a separately named hypothesis under which the dual is U(1); for (b), the topology, the continuous dual and the completion as named hypotheses or constructions. Admissions: dyadic_integer_thread_selection_admission and integer_thread_discrete_topology_admission.

### 1.3 Admitted Structural Imports
- **Admissions this node defines and carries**: `dyadic_integer_thread_selection_admission`, `integer_thread_discrete_topology_admission` (unpriced inputs of the node: `dyadic_integer_thread_selection_admission`, `integer_thread_discrete_topology_admission`). In `admissions_catalog` each of them resolves to `OWE-47`.
- **Other nodes that list one of these admissions among their inputs**: no other node.
- **Carrier Domain**: Not constructed: the 2-adic integers Z_2, the group A = Z[1/2]/Z with either topology, and the circle U(1). The carried neighbour works with `Nat` residues below `2^n` and `Int`.

### 1.4 Governing Obligation
**What is owed.** Three constructions, kept apart as the node statement requires. (a1) Selection, `dyadic_integer_thread_selection_admission`: choosing the subgroup Z inside the threads. (a2) Retopologization, `integer_thread_discrete_topology_admission`: giving the selected Z the discrete topology, the step under which, per the statement, the dual is U(1); it does not follow from (a1). (b) The topological route: the topology A inherits as the dyadic roots of unity inside the circle, the characterization of its continuous characters as Z, and the completion of A to U(1) with its relation to the dual of Z. The statement notes that A with this topology is not locally compact, so the reflexivity of locally compact duality does not apply to A.

**What would discharge it.** As written in the node statement. For (a1): a Lean statement naming the integer selection as a hypothesis, with the inverse-of-three thread as the countermodel. For (a2): a statement that the characters of Z continuous for the 2-adic topology are those trivial on some `2^n Z` (finite at each `n`), with the discrete topology as a separately named hypothesis under which the dual is U(1). For (b): the topology, the continuous dual and the completion as named hypotheses or constructions. The DAG binds no Lean statement of any of the three to this node.

**What the nearest derived nodes give.** DER-177 gives the countermodel half of (a1): `third_not_integer` and `third_thread_not_integer` (the inverse-of-three thread is no integer's) and `prefix_agrees_with_natural`, `third_prefix_is_natural` (no finite prefix shows it). It also gives `intThread`, the thread of each integer. DER-67 gives the tower along which threads are compatible. That is where DER-177 stops: it does not state that the threads form a group, a completed object or a topological space, and it has no notion of a continuous character.

**What it would cost.** It prices two admissions, `dyadic_integer_thread_selection_admission` and `integer_thread_discrete_topology_admission`, both resolved to this node in `admissions_catalog`. No other node lists either among its inputs. The DAG records two outgoing bridges: to OWE-10 ("integer selection on the dyadic dual is one face of the continuum completion admission") and to OWE-48 ("the integers selected by OWE-47 and given the discrete topology (OWE-47 a2) have the circle as their dual"). So the circle of OWE-48 is reached on the discrete route only after both admissions here are paid.

### 1.5 Claim Hygiene Scope
- **Kind of claim**: An open obligation. Its derived neighbour DER-177 is a formal distinction with a structural obstruction; the three owed constructions have no operational specification and no performed witnessing in the repository.
- **What it supports**: That reading the dual as Z and its dual as U(1) is a priced input on either route, and that on the discrete route it costs both (a1) and (a2), as the node statement records.
- **What it does not support**: Any of the topological or duality statements as checked results; the identification of the threads with Z_2; the circle as a constructed object.
- **Minimum or bound**: none is claimed.
- **Narrowest defensible claim**: The repository carries, in Lean, one thread that is no integer's and whose finite prefixes are all natural numbers'; everything beyond that in this node is a written argument and two named admissions.
- **Next test needed**: The (a1) statement, which needs no topology: integer selection as a named hypothesis over the `Thread` structure of DER-177, with `thirdThread` as the countermodel to selection being automatic.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: none (`lean_module: null` in the DAG record; no receipt).
- **Documents bound to the node**: `dag/derivations/08_finite_to_continuum/integration_2026-11-11/FTC_OWED.md`
- Written arguments cited by the node: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md` (sections 3 and 4) and `lane_e_character_duality_completion.md` in the same folder. Both files are present in this checkout. The summary table is row G1 of `dag/derivations/08_finite_to_continuum/integration_2026-11-11/FTC_OWED.md`.

### 2.2 Primary Declarations & Theorems
This node binds no theorem. The statements below belong to neighbouring derived nodes and are quoted (theorem statements with line breaks collapsed and without their proofs, structures as written) to mark where the derived part stops.

From `lean4/FiniteToContinuum/DyadicDualThreads.lean` (DER-177):

```lean
structure Thread where
  t : Nat → Nat
  lt : ∀ n, t n < 2 ^ n
  compat : ∀ n, t (n + 1) % 2 ^ n = t n
theorem third_spec (n : Nat) : third n < 2 ^ n ∧ (3 * third n) % 2 ^ n = 1 % 2 ^ n
theorem third_not_integer : ¬ ∃ m : Int, ∀ n : Nat, m % ((2 : Int) ^ n) = ((third n : Nat) : Int)
theorem third_thread_not_integer (m : Int) : (intThread m).t ≠ thirdThread.t
theorem prefix_agrees_with_natural (T : Thread) (n : Nat) : ∀ j, j ≤ n → T.t n % 2 ^ j = T.t j
theorem third_prefix_is_natural (n : Nat) : ∀ j, j ≤ n → ((third n : Nat) : Int) % ((2 : Int) ^ j) = ((third j : Nat) : Int)
```

### 2.3 Axiom Audit & Proof Tactics
There is nothing to audit for this node. The quoted neighbours are audited in their own receipts. No statement of this manuscript is checked by Lean as a statement about the owed object.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Rust Oracle / Check Program**: none (`rust_checks` is empty in the DAG record)
- No script exercises the owed constructions.

### 3.2 Algorithmic Complexity
No procedure is specified for the owed object, so no cost is stated. No lower bound or minimum is claimed.

### 3.3 Exact Arithmetic & Refusal Semantics
Nothing is computed for the owed objects. DER-177 uses exact `Nat` and `Int` arithmetic and takes no limit.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
An obligation is not falsified; it is discharged or withdrawn. The record's claim that the finite tower does not select the integers rests on DER-177 and would fail with it. The written claims about (a1), (a2) and (b) are unchecked here and could be wrong without any test of the repository noticing.

### 4.2 Concrete Negative Controls & Countermodels
- `third_thread_not_integer` (DER-177): for every integer `m`, `(intThread m).t ≠ thirdThread.t`. This is the countermodel to selection being automatic.
- `prefix_agrees_with_natural` (DER-177): every finite prefix of every thread agrees with a natural number's thread, so no finite test separates the two kinds.
- No control exists for (a2) or (b).

### 4.3 Test Suite Integration
- **Unit Tier**: none.
- **Integration Tier**: none.
- **End-to-End Tier**: none.
- **Mutation Tier**: none.

No test is bound to this node. The tests of the neighbouring derived nodes are listed in their own manuscripts.

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `DER-177`
- **Downstream Children**: `OWE-10`, `OWE-48`

Edges as recorded in `dag/derivation_dag.json`:

- from `DER-177` (motivates_bridge; DERIVED; Compatible Character Threads of the Dyadic Tower Include the Inverse-of-Three Thread, Which Is the Thread of No Integer): the inverse-of-three thread is a dual thread of no integer, so integer selection is a priced input
- to `OWE-10` (motivates_bridge; OWED; Profile Preorder, Unconditional Closure, and Continuum Completeness Bridge (N23, N25, N26)): integer selection on the dyadic dual is one face of the continuum completion admission
- to `OWE-48` (motivates_bridge; OWED; Circle Dual U(1) and the Haar Integral of Characters, Integral of e_k Equal to [k = 0]): the integers selected by OWE-47 and given the discrete topology (OWE-47 a2) have the circle as their dual
