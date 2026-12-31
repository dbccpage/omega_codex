---
id: "OWE-10"
code: "N23-N26-PROFILE-PREORDER-AND-CONTINUUM-ADMISSION"
title: "n23_n26_profile_preorder_and_continuum_admission"
stage: "08_finite_to_continuum"
status: "OWED"
uuid: "d7ba74d9-d5c4-53af-b0e4-72ff4f5cc5dd"
parents:
  - "OWE-08"
  - "DER-30"
  - "DER-55"
  - "DER-56"
  - "DER-58"
  - "DER-67"
  - "OWE-47"
children: []
ledger_rows:
  - "N23"
  - "N25"
  - "N26"
lean_module: "NONE"
lean_theorems: []
rust_oracle: null
legacy_audit_script: "dag/derivations/01_pregenesis/der_19_evidence_minimal_chain_5_forcing_checks.py"
test_tiers:
  unit: null
  integration: null
  e2e: null
  mutation: null
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-10: Profile Preorder, Unconditional Closure, and Continuum Completeness Bridge (N23, N25, N26)

The [finite-to-continuum monograph](https://github.com/dbccpage/omega_codex/blob/21e4f052e18252b452be3a99b63316d013d5f8e5/experiments/007_one_aleph_to_continuum/paper.md#owe-10) traces retention, exchange and refinement to the parties' terms and states the common-state test for OWE-10. Its [ledger](https://github.com/dbccpage/omega_codex/blob/21e4f052e18252b452be3a99b63316d013d5f8e5/experiments/007_one_aleph_to_continuum/paper_claim_ledger.md#p16) identifies the proofs, countermodels, and evidence. Its [edition summary](https://github.com/dbccpage/omega_codex/blob/21e4f052e18252b452be3a99b63316d013d5f8e5/experiments/007_one_aleph_to_continuum/README.md#condensed-revision--inventory-summary) records the condensed revision history.

The [OWE-08 dependency check](owe_10_finite_terms.md) tests the split lift and overlapping probes separately. It proves the set-level inverse-limit property for the specified dyadic tower in Lean's thread type and identifies the remaining carrier and continuum questions.

The [CODA paper discussion](owe_10_paper_zoom_conversation.md) records the conversation about Pontryagin, finite marks and calculus, and traces the shrinking answer gap to the original CS, CS-Q and Q terms. The [ten-turn Fugu Ultra V2 review](evidence/owe_10_fugu_ultra_v2/README.md) checks when fine-stage characters factor through a coarse reading and audits the remaining topology, realization and carrier questions.

## §1. Mathematical Statement

**Reading for presentations.** A finite truncation `x mod N` presents a number at stage `N`, and a finite vertex carrier presents a simplicial picture up to the dimension it can hold. The derived neighbours of this node state how far such finite presentations decide sameness: `x` and `x + k N` have one presentation at stage `N`, so nothing that factors through that stage separates them, and passing to modulus `2 N` separates `a` from `a + N` at the cost of one branch bit. What is owed is the object in which all stages are held at once, the infinite projective or continuum completion, and with it carrier multiplicity beyond the two- and three-point carriers. Until that is paid, sameness of two things is decided stage by stage only, and the completed object is an admission (`infinite_completion_terms`), not a result.

### 1.1 Context & Scope
This manuscript records an open obligation, not a result. Node `OWE-10` (`N23-N26-PROFILE-PREORDER-AND-CONTINUUM-ADMISSION`) has bucket `OWED`, status detail `OPEN_PROOF_OBLIGATION`, DAG layer `6_OWED_BRIDGES`, and no Lean module. It belongs to rung 5 (Presentation) of `../08_spine/codex_spine.md`, which lists it under "Admitted: ... completions and limits". The node covers research-map rows N23, N25 and N26. `docs/research_map.md` records N23 as: "L0/L1/L2, gauge, geometry and Cosmos are future research aims. The labels do not yet supply a formal hierarchy here." It records N26 as a point/edge picture that "can represent zero- and one-dimensional simplices in an admitted simplicial framework", and N25 as the question whether the first difference is its own internal support.

### 1.2 Formal Mathematical Statement
The node statement, as recorded in `dag/derivation_dag.json`:

> OWED: In fm/lean/Math/Algebra/LocalGlobalObstruction.lean (DER-13 and DER-30), fm/lean/Math/WitnessedDifference/HigherSimplicialCohomology.lean (DER-55), fm/lean/WitnessedDifference/DyadicPresentation.lean (DER-67), and fm/lean/WitnessedDifference/BridgeObligationReductions.lean (DER-56), triangle, tetrahedron, and 4-simplex pentachoron coboundaries satisfy d_{k+1} o d_k = 0, cocycles on Delta^2, Delta^3, and Delta^4 are coboundaries via explicit rooted primitives (triangle_f2_exact_iff, triangle_int_exact_iff, tet_int_exact_iff, pentachoron_3cocycle_exact_iff), primal-dual L1 minimum defect is certified on both Delta^2 and hollow dDelta^3 ~= S^2 (triangle_l1_strong_duality_attained, hollow_tet_exact_2cochain_iff_bianchi_zero, hollow_tet_l1_strong_duality), for any coarse modulus 0 < N, base residue a < N, and finer residue b < 2*N the projective fiber b % N = a splits into b = a or b = a + N with half-carrier branch selection (b < N vs. N <= b) uniquely fixing the lift (dyadic_projective_step_fiber_dichotomy_and_selection), advancing from modulus N to 2*N separates a from a + N (projective_tower_truncation_cannot_separate_subgrid_shifts), and a finite carrier of size V supports non-degenerate k-simplices up to dimension d iff d + 1 <= V (simplicial_dimension_carrier_threshold_vs_two_point_obstruction). Conversely, coarse projection modulo N collides a and a + N without the half-carrier branch bit, any observable factoring through finite truncation x % N assigns identical values to x and x + k*N for 0 < k, V = 2 (Bool) admits no pairwise-distinct vertex triple, and V = 3 (Fin 3) admits no pairwise-distinct 4-tuple, keeping multi-vertex carrier multiplicity beyond V = 2/3 and infinite projective/continuum completion explicit owed admissions.

### 1.3 Admitted Structural Imports
- **Admissions this node defines and carries**: `infinite_completion_terms` (unpriced inputs of the node: `infinite_completion_terms`). In `admissions_catalog` each of them resolves to `OWE-10`.
- **Other nodes that list one of these admissions among their inputs**: no other node.
- **Carrier Domain**: Not fixed. The derived neighbours work on `Nat` residues, `Bool`, `Fin 3` and the simplices Δ², Δ³, Δ⁴; the owed object is an infinite completion that the DAG records as admitted, not derived.

### 1.4 Governing Obligation
**What is owed.** The last sentence of the node statement names it: "multi-vertex carrier multiplicity beyond V = 2/3 and infinite projective/continuum completion" are kept as "explicit owed admissions". Two things, then. (i) A source, inside the chain, for carriers with more vertices than the two-point and three-point carriers on which the countermodels are stated. (ii) The completed object of the dyadic projective tower, or a continuum, on which the stagewise data would be one thing. Neither exists as a Lean statement. The title also names a profile preorder and an unconditional closure; the node statement does not say what is owed under those two words beyond the two items above.

**What would discharge it.** The node record states no discharge criterion, unlike OWE-47, OWE-48 and OWE-49. Read from the statement and from the edge notes, a discharge would have to remove `infinite_completion_terms`: the edge from DER-30 narrows the node "to endogenous simplicial complex emergence", the edge from DER-55 "to endogenous carrier emergence and continuum completion", and the edge from DER-56 isolates "carrier multiplicity and infinite completion". That wording is all the repository gives; this manuscript does not add a discharge statement of its own. The edge from OWE-47 records integer selection on the dyadic dual as "one face of the continuum completion admission", so the two obligations overlap; the record does not say whether discharging one discharges the other.

**What the nearest derived nodes give.** DER-56 (`WitnessedDifference.BridgeObligationReductions`) gives the stagewise facts quoted in §2.2: the fibre of reduction from `2 N` to `N` over `a` is `{a, a + N}` and the half-carrier branch fixes the lift; an observable through `x % N` takes equal values on `x` and `x + k N`; a carrier of size `V` supports non-degenerate simplices up to dimension `d` exactly when `d + 1 ≤ V`, with `Bool` admitting no pairwise-distinct triple and `Fin 3` no pairwise-distinct 4-tuple. DER-13, DER-30 and DER-55 give coboundary identities and exactness with explicit primitives on Δ², Δ³ and Δ⁴ and the L1 duality statements named in the node statement. DER-67, by its node statement, gives dyadic cell refinement towers, the two-branch extension fibres `2 k` and `2 k + 1`, and projective restriction compatibility. The statements quoted in §2.2 are at a finite stage or on a fixed finite carrier; the DAG records the completion itself as owed.

**What it would cost.** It prices `infinite_completion_terms`, which `admissions_catalog` resolves to this node. No derived node lists that admission among its inputs today, so discharging it would not change the status of an existing derived node; it would change what rung 5 lists as admitted. The spine entry for rung 5 reads: "Admitted: The carrier of each presentation and its observer; completions and limits (OWE-10, OWE-47, OWE-48, OWE-49)."

### 1.5 Claim Hygiene Scope
- **Kind of claim**: An open obligation. The neighbours it leans on are formal distinctions and structural obstructions on finite carriers; the owed completion has no operational specification and no performed witnessing in the repository.
- **What it supports**: That the completion and the larger carriers are recorded as admitted and not as derived, and that the stagewise facts quoted in §2.2 stop short of them.
- **What it does not support**: Any statement about a continuum, a projective limit, a geometry or a physical reading. Research-map row N23 says each claimed passage "needs a definition and conditional theorem"; none is supplied here.
- **Minimum or bound**: none is claimed.
- **Narrowest defensible claim**: The DAG records the infinite projective or continuum completion, and carrier multiplicity beyond the stated small carriers, as owed; the neighbouring statements quoted in §2.2 hold at finite stages.
- **Next test needed**: A statement of what exactly would count as the completed object in the core-only host, since the record gives none. Until that is written the obligation cannot be checked off by any test.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: none (`lean_module: null` in the DAG record; no receipt).
- **Documents bound to the node**: `docs/research_map.md`, `dag/derivations/01_pregenesis/der_19_evidence_minimal_chain_5_unrecognised_forcing.md`
- The node statement names Lean files of neighbouring nodes: `fm/lean/Math/Algebra/LocalGlobalObstruction.lean` (DER-13, DER-30), `fm/lean/Math/WitnessedDifference/HigherSimplicialCohomology.lean` (DER-55), `fm/lean/WitnessedDifference/DyadicPresentation.lean` (DER-67) and `fm/lean/WitnessedDifference/BridgeObligationReductions.lean` (DER-56). They are not artifacts of this node.

### 2.2 Primary Declarations & Theorems
This node binds no theorem. The statements below belong to neighbouring derived nodes and are quoted (theorem statements with line breaks collapsed and without their proofs, structures as written) to mark where the derived part stops.

From `fm/lean/WitnessedDifference/BridgeObligationReductions.lean` (DER-56):

```lean
theorem dyadic_projective_step_fiber_dichotomy_and_selection (N a b : Nat) (hN : 0 < N) (ha : a < N) (hb : b < 2 * N) : (a < 2 * N ∧ a + N < 2 * N ∧ a ≠ a + N ∧ a % N = a ∧ (a + N) % N = a) ∧ (b % N = a ↔ (b = a ∨ b = a + N)) ∧ ((b % N = a ∧ b < N) ↔ b = a) ∧ ((b % N = a ∧ N ≤ b) ↔ b = a + N)
theorem projective_tower_truncation_cannot_separate_subgrid_shifts (N k a x : Nat) (obs : Nat → Nat) (hN : 0 < N) (hk : 0 < k) (ha : a < N) : ((x % (2 * N)) % N = x % N) ∧ (a % (2 * N) = a ∧ (a + N) % (2 * N) = a + N ∧ a % (2 * N) ≠ (a + N) % (2 * N)) ∧ (x ≠ x + k * N ∧ (x + k * N) % N = x % N ∧ obs ((x + k * N) % N) = obs (x % N))
theorem simplicial_dimension_carrier_threshold_vs_two_point_obstruction (d V : Nat) (v0 v1 v2 : Bool) (u0 u1 u2 u3 : Fin 3) : (simplexMinVertices 1 = 2 ∧ simplexMinVertices 2 = 3 ∧ simplexMinVertices 3 = 4 ∧ simplexMinVertices 4 = 5) ∧ (((∀ k : Nat, k ≤ d → simplexMinVertices k ≤ V) ↔ d + 1 ≤ V) ∧ (V ≤ d → ¬ (simplexMinVertices d ≤ V))) ∧ (¬ (v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2)) ∧ (((⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ ∧ (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ ∧ (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩) ∧ ¬ (u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3))
```

### 2.3 Axiom Audit & Proof Tactics
There is nothing to audit for this node. The quoted neighbours are audited in their own receipts. No statement of this manuscript is checked by Lean as a statement about the owed object.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Rust Oracle / Check Program**: none. Legacy audit script (historical, Python, not a Rust check): `dag/derivations/01_pregenesis/der_19/evidence/minimal_chain/5_forcing_checks.py`
- The registered check `dag/derivations/01_pregenesis/der_19_evidence_minimal_chain_5_forcing_checks.py` belongs to the derivability audit of ledger rows A01 to A34 written up in `dag/derivations/01_pregenesis/der_19_evidence_minimal_chain_5_unrecognised_forcing.md`. That audit records, for row A05, that the profile equivalence of an observation family is derived once the family is given and that the choice of family is supplied. It does not exercise a completion or a carrier of more than a few points, so it is not a check of what this node owes.

### 3.2 Algorithmic Complexity
No procedure is specified for the owed object, so no cost is stated. No lower bound or minimum is claimed.

### 3.3 Exact Arithmetic & Refusal Semantics
Nothing is computed for the owed object. The neighbouring statements use exact `Nat` and `Int` arithmetic.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
An obligation is not falsified; it is discharged or withdrawn. The record would be out of date if a module of the repository already constructed the completion or derived the larger carriers. The neighbours quoted in §2.2 are stagewise statements; this manuscript did not search every module of the repository for a completion.

### 4.2 Concrete Negative Controls & Countermodels
- `projective_tower_truncation_cannot_separate_subgrid_shifts` (DER-56): a truncation at modulus `N` does not separate `x` from `x + k N`.
- `simplicial_dimension_carrier_threshold_vs_two_point_obstruction` (DER-56): `Bool` admits no pairwise-distinct vertex triple and `Fin 3` no pairwise-distinct 4-tuple.
- These are countermodels to getting the owed objects for free from a finite stage; they are not controls on a discharge, since none is specified.

### 4.3 Test Suite Integration
- **Unit Tier**: none.
- **Integration Tier**: none.
- **End-to-End Tier**: none.
- **Mutation Tier**: none.

No test is bound to this node. The tests of the neighbouring derived nodes are listed in their own manuscripts.

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-08`, `DER-30`, `DER-55`, `DER-56`, `DER-58`, `DER-67`, `OWE-47`
- **Downstream Children**: none

Edges as recorded in `dag/derivation_dag.json`:

- from `OWE-08` (motivates_bridge; OWED; Endogenous Sheet-Flip Holonomy Forcing and Ten-Stick Carrier Selection Beyond Minimal n = 3 (N19-N20)): Additive/archimedean magnitudes motivate the continuum completeness admission.
- from `DER-30` (motivates_bridge; DERIVED; Triangle and Tetrahedron Simplicial Cochain Exactness (ker d1 = im d0 on Δ², ker d2 = im d1 on Δ³) and Primal-Dual L1 Minimum Defect Theorem): Explicit rooted cochain primitives and L1 strong duality on Delta^2/Delta^3 narrow OWE-10 to endogenous simplicial complex emergence
- from `DER-55` (motivates_bridge; DERIVED; Hollow-Tetrahedron H^2(S^2; Z) Monopole Obstruction and Primal-Dual L1 Duality, 4-Simplex Pentachoron Exactness, and Discrete Cayley Orthogonality): Exactness on Delta^4 and L1 strong duality on dDelta^3 ~= S^2 narrow OWE-10 to endogenous carrier emergence and continuum completion.
- from `DER-56` (motivates_bridge; DERIVED; Constructive Five-Obligation Ledger Algebra and Minimal-Premise Reductions for OWE-05 through OWE-10, OWE-12, and OWE-13): Projective dyadic step fiber selection, sub-grid truncation indistinguishability, and simplicial vertex carrier thresholds isolate carrier multiplicity and infinite completion for OWE-10.
- from `DER-58` (motivates_bridge; DERIVED; Formal Substrate Admission Certificates, Strict Refinement Height Bounds, and Endogenous Orbit-Weight Forcing): DER-58 formalizes constructive reductions and boundary certificates motivating OWE-10.
- from `DER-67` (motivates_bridge; DERIVED; Constructive Dyadic Refinement Towers, Binary Restriction Fibers, and Compatible Projective Cochains): DER-67 formalizes constructive reductions and boundary certificates motivating OWE-10.
- from `OWE-47` (motivates_bridge; OWED; Integer Threads on the Dyadic Dual: Selecting the Subgroup Z of Z_2 and Giving It the Discrete Topology Are Two Admissions; the Topological Route (Circle Topology, Completion U(1)) Is a Third Construction): integer selection on the dyadic dual is one face of the continuum completion admission
