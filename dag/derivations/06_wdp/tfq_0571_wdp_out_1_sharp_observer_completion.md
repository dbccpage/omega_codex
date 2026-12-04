---
id: "TFQ-0571"
code: "PGW-WDP-OUT-1-SHARP-OBSERVER-COMPLETION"
title: "wdp-out-1-sharp-observer-completion"
stage: "06_wdp"
status: "PROVED_LEAN"
uuid: "0442f530-cf75-5f3b-b45a-d96d89376edc"
parents:
  - "TFQ-0553"
  - "TFQ-0544"
children:
  - "TFQ-0572"
  - "TFQ-0573"
ledger_rows:
  - "WDP-CH02-O01"
lean_module: "WitnessedDifference.WdpBatch2"
lean_theorems:
  - "WitnessedDifference.WdpBatch2.raw_completion_lower_bound"
  - "WitnessedDifference.WdpBatch2.quotient_completion_lower_bound"
  - "WitnessedDifference.WdpBatch2.sharp_joint_completion_lower_bound"
  - "WitnessedDifference.WdpBatch2.sharp_joint_gap_identity"
  - "WitnessedDifference.WdpBatch2.sharp_observer_completion_formula_gen_wdp_70"
rust_oracle: "code/rust/src/wdp/observer_completion.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# [TFQ-0571] wdp-out-1-sharp-observer-completion

> **Stage**: `06_wdp` | **Status**: `PROVED_LEAN`  
> **UUID**: `0442f530-cf75-5f3b-b45a-d96d89376edc`  
> **Parent Derivation(s)**: TFQ-0553, TFQ-0544  
> **Lean 4 Correspondence**: `WitnessedDifference.WdpBatch2` (`fm/lean/Math/WitnessedDifference/WdpBatch2.lean`)  
> **Python Mechanization**: `code/python/src/wdp/observer_completion.py` (`sharp_observer_completion_dim`)  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
Observer completion measures the dimensional expansion required when an observer must simultaneously reconstruct realization states and quotient repair classes.

### 1.2 Formal Mathematical Statement
In `fm/lean/Math/WitnessedDifference/WdpBatch2.lean` the results are stated over a supplied package of natural-number dimensions, `CompletionDimensionPackage` (`dimK`, `dimKB`, `dimRK`, `dimRKB`, `dimKL`, `dimRKL` and the row count `m`). It carries inclusion hypotheses and the rank bounds `dimRK - dimRKL ≤ m` and `dimK - dimKL ≤ m`. Here $K = \ker O_0$, $B$ is the repair subspace and $L$ is the kernel of a candidate completion. No subspace is constructed.

- `raw_completion_lower_bound`: if `dimRKL = 0`, then `dimRK ≤ m`.
- `quotient_completion_lower_bound`: if `dimKL ≤ dimKB`, then `dimK - dimKB ≤ m`.
- `sharp_joint_completion_lower_bound`: if `dimKL + dimRKB ≤ dimKB`, then `dimK - dimKB + dimRKB ≤ m`.
- `sharp_joint_gap_identity`: the separate bounds exceed the joint bound by `dimRK - dimRKB`.
- `sharp_observer_completion_formula_gen_wdp_70`: for $O_0$ on $R \cap B_1$, from `dimRB1K ≤ dimRB1`, the rank bound `dimRB1 - dimRB1K ≤ m` and the attainment hypothesis `hAttained : m = dimRB1 - dimRB1K`, it returns $m = \dim(R \cap B_1) - \dim((R \cap B_1) \cap \ker O_0)$ and `m + dimRB1K = dimRB1`. It assumes attainment. It does not establish that an optimal completion exists.

### 1.2a Discrepancy record (2026-11-13)
The previous version of this section and of the DAG statement read: "The joint completion dimension satisfies the sharp formula: $\mathrm{rank}(O_{\mathrm{joint}}) = \dim(R + B_1) - \dim((R \cap B_1) \cap \ker O_0)$. The exact completion gap is given by $\dim(R \cap B_1) - \dim((R \cap B_1) \cap \ker O_0)$." The $\dim(R + B_1)$ formula is not the conclusion of any cited theorem. It is kept here as an unsupported claim. The second formula matches `sharp_observer_completion_formula_gen_wdp_70` only under its attainment hypothesis. The historical dimension theory is not repaired here. The Rust in `code/rust/src/presentation/observers/histories.rs` mirrors the Lean statements above, not the previous formula.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite-dimensional vector spaces and linear observation maps over $\mathbb{Q}$.

### 1.4 Governing Obligation
Lower bounds on the rows of a completion, and an attained formula, over a supplied dimension package.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Natural-number inequalities and one attained identity over a supplied dimension package with stated hypotheses.
2. **What it does not support**: Nonlinear manifold completion or asymptotic infinite-dimensional observer algebras.
3. **The narrowest defensible claim**: Under its hypotheses, `sharp_joint_completion_lower_bound` gives `dimK - dimKB + dimRKB ≤ m`, and under `hAttained` the observer formula gives $m = \dim(R \cap B_1) - \dim((R \cap B_1) \cap \ker O_0)$. No existence of an optimal completion is shown.
4. **The next test needed**: Evaluate completion dimension across degenerate subspace overlaps and orthogonal kernels.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.WdpBatch2`
- **Source File**: `fm/lean/Math/WitnessedDifference/WdpBatch2.lean`
- **Replay Receipt**: `fm/lean/ProofChecks/WitnessedDifference/WdpBatch2Rep.lean`

### 2.2 Primary Declarations & Theorems
- `WitnessedDifference.WdpBatch2.raw_completion_lower_bound`
- `WitnessedDifference.WdpBatch2.quotient_completion_lower_bound`
- `WitnessedDifference.WdpBatch2.sharp_joint_completion_lower_bound`
- `WitnessedDifference.WdpBatch2.sharp_joint_gap_identity`
- `WitnessedDifference.WdpBatch2.sharp_observer_completion_formula_gen_wdp_70`

### 2.3 Axiom Audit & Proof Tactics
All theorems in `WitnessedDifference.WdpBatch2` compile cleanly under standard classical foundations without unresolved obligations (`sorry`). Tactics rely on exact arithmetic, decision procedures (`decide`, `omega`), and structural induction over finite complexes.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `code/python/src/wdp/observer_completion.py`
- **Function**: `sharp_observer_completion_dim`

### 3.2 Algorithmic Complexity
Gaussian elimination over rational block matrices in $O((\dim R + \dim B_1)^3)$.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer combinatorics. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Exhibiting an observation matrix whose joint rank fails the dimensional intersection identity refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Testing decoupled subspaces $R \cap B_1 = \{0\}$ asserts gap equals 0.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `code/python/tests/unit/test_observer_completion_unit.py`
- **Integration Test Tier**: `code/python/tests/integration/test_lean_receipt_replay.py`
- **E2E Test Tier**: `code/python/tests/e2e/test_tier4_real_world_scenarios.py`
- **Mutation Test Tier**: `code/python/tests/mutation/test_adversarial_boundary_mutations.py`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: TFQ-0553, TFQ-0544
- **Outgoing Downstream Nodes**: TFQ-0572, TFQ-0573
