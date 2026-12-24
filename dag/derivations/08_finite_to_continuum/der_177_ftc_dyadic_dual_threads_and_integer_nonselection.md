---
id: "DER-177"
code: "FTC-DYADIC-DUAL-THREADS-AND-INTEGER-NONSELECTION"
title: "ftc_dyadic_dual_threads_and_integer_nonselection"
stage: "08_finite_to_continuum"
status: "DERIVED"
uuid: "74972a2a-3938-56dc-a6d1-fb357bd06e36"
parents:
  - "OWE-01"
  - "DER-67"
children:
  - "OWE-47"
ledger_rows:
  - "N23"
  - "N25"
  - "N26"
  - "OQ-05"
lean_module: "FiniteToContinuum.DyadicDualThreads"
lean_theorems:
  - "restriction_is_reduction"
  - "order_eq_pow"
  - "fiber"
  - "two_pow_succ"
  - "third_spec"
  - "eq_zero_of_all_pow_dvd"
  - "third_not_integer"
  - "integer_thread_compat"
  - "integer_thread_bounds"
  - "third_thread_not_integer"
  - "prefix_agrees_with_natural"
  - "third_prefix_is_natural"
rust_oracle: "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
test_tiers:
  unit: null
  integration: "code/rust/checks/checks_g02/tests/test_lean_receipts.rs"
  e2e: null
  mutation: "code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-177: Compatible Character Threads of the Dyadic Tower Include the Inverse-of-Three Thread, Which Is the Thread of No Integer

## §1. Mathematical Statement

**Reading for presentations.** A thread is a compatible family of finite presentations: one character index below `2^n` at each level `n` of the dyadic tower, each level reducing to the one below. Every integer gives a thread. This node states that the finite presentations do not decide whether a thread is an integer's. The inverse-of-three thread, with `3 t n = 1` modulo `2^n` at every level, is a thread, and it is the thread of no integer; yet every finite prefix of every thread, this one included, agrees with the thread of a natural number. So at no finite level can the integer threads be told from the others, and treating the dual of the tower as the integers is a further choice. The price is named, not paid: selecting the integer threads is owed in OWE-47, together with a second, separate admission about the topology on them.

### 1.1 Context & Scope
This derivation manuscript records the formal statement, the Lean 4.33.0 correspondence, the executable checks and the falsification boundary for node `DER-177` (`FTC-DYADIC-DUAL-THREADS-AND-INTEGER-NONSELECTION`), stage `08_finite_to_continuum`, DAG layer `6_WDP_CANONICAL_REPLAY_AND_BRIDGE`, bucket `DERIVED`, status detail `LEAN4_AND_PYTHON_VERIFIED`. It belongs to rung 5 (Presentation) of `../08_spine/codex_spine.md`. The module imports `WitnessedDifference.DyadicPresentation` (DER-67) and uses its `order`, `tower_pairing` and `pairing_restriction`. The tower is Z/2^n → Z/2^(n+1), `m ↦ 2m`.

### 1.2 Formal Mathematical Statement
The node statement, as recorded in `dag/derivation_dag.json`:

> In ../../../fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean (new statements for stage 2 of atlas/finite_to_continuum/code/pontryagin_duality.py, which records the passage to an unbounded period as a modelling choice, and for the first point of section 4 of atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md, that no finite prefix separates integer threads from the others, written there and not mechanized; section 3 there, the topology argument, and the family sum_{2r<n} 4^r of section 4, which is -1/3, are not carried). Along the dyadic tower Z/2^n -> Z/2^(n+1), m -> 2m of DER-67, restricting the character of index k at level n+1 gives the character of index k mod 2^n at level n (restriction_is_reduction, order_eq_pow, from tower_pairing and pairing_restriction of DER-67). A compatible choice of one index per level is a Thread. Every integer, negative ones included, gives a thread (integer_thread_compat, integer_thread_bounds, intThread). The inverse-of-three thread, 3 t n = 1 mod 2^n at every level, is a thread (third_spec, with the helpers fiber and two_pow_succ), and it is the thread of no integer (eq_zero_of_all_pow_dvd, third_not_integer, third_thread_not_integer); yet each finite prefix of every thread, this one included, agrees with the thread of a natural number (prefix_agrees_with_natural, third_prefix_is_natural). So the finite tower does not single out the integers among its dual threads, and reading the dual as Z, hence its dual as the circle, is a further choice. Admissions: S0_lean_core_host. OPEN/OWED, not carried: the 2-adic integers as a completed object, the topology on Z[1/2]/Z, the selection of integer threads, and the discrete topology on them, two separate admissions (OWED OWE-47).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Named hypotheses and free inputs**: A `Thread` is a structure with fields `t : Nat → Nat`, `lt : ∀ n, t n < 2 ^ n` and `compat : ∀ n, t (n + 1) % 2 ^ n = t n`. No topology and no completed object is assumed.
- **Carrier Domain**: Natural-number residues below `2^n` at each level; `Int` for the integer threads; no 2-adic integers, no topology on Z[1/2]/Z and no circle are constructed.

### 1.4 Governing Obligation
Keep the 12 theorems of `FiniteToContinuum.DyadicDualThreads` (`../../../fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean`) checked by `code/rust/checks/checks_g02/bin/check_primitive_difference.rs` against the receipt `dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_dyadic_dual_threads_verification.json`, with every axiom dependency inside the receipt's allowed set (`Quot.sound`, `propext`), no `sorry` and no `Classical.choice`.

### 1.5 Claim Hygiene Scope
- **Kind of claim**: The node record and the Lean header do not name one of the four kinds (formal distinction, structural obstruction, operational specification, performed witnessing). Read by content, and this is a reading of this manuscript and not a recorded label: formal distinction (threads and their restriction law) together with a structural obstruction, `third_not_integer`: no integer has the residues of the inverse-of-three thread at every level. It is not an operational specification and not a performed witnessing. The DAG gives it `evidence_class` `FORMALLY_CORRESPONDENT`.
- **What it supports**: Restriction of the level-`n+1` character of index `k` gives the level-`n` character of index `k mod 2^n`; every integer gives a thread; the inverse-of-three family is a thread; it is the thread of no integer; every finite prefix of every thread agrees with the thread of a natural number.
- **What it does not support**: The 2-adic integers as a completed object; the topology on Z[1/2]/Z; the selection of integer threads and the discrete topology on them, which the node statement calls two separate admissions (owed, OWE-47); the family `sum_{2r<n} 4^r` of the source note, which is `-1/3` and is not carried (the thread here is `+1/3`); the topology argument of section 3 of that note.
- **Minimum or bound**: None is claimed.
- **Narrowest defensible claim**: The quoted statements hold in Lean core 4.33.0 with axioms inside `propext` and `Quot.sound`: the restriction law for all `n k m`, the thread properties of `intThread m` for every integer `m`, `third_spec` at every level, the non-existence of an integer with the residues `third n`, and the prefix agreement for every `Thread`.
- **Next test needed**: OWE-47 (a1): a Lean statement that names the integer selection as a hypothesis, with this thread as the countermodel. That statement is not written.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `FiniteToContinuum.DyadicDualThreads`
- **Source File**: `../../../fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean`
- **Verification Receipt**: `dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_dyadic_dual_threads_verification.json` (`verified`: true; `theorems_checked`: 12; toolchain `leanprover/lean4:v4.33.0`; `source_sha256`: `1b139ffd8177a4aaf80dac3ca112f917669b527b95d28e1ecd095db6f3924ef6`)
- **Direct imports recorded in the receipt**: `fm/lean/WitnessedDifference/DyadicPresentation.lean`
- **Legacy source and differences**: Per the node statement and the Lean header, new statements for stage 2 of `atlas/finite_to_continuum/code/pontryagin_duality.py`, which records the passage to an unbounded period as a modelling choice, and for the first point of section 4 of `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md`, written there and not mechanized. The note is present in this checkout; `pontryagin_duality.py` is not.

### 2.2 Primary Declarations & Theorems
Main statements, quoted from `../../../fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean`; theorem statements have their line breaks collapsed and stop before the proof, definitions and structures are as written:

```lean
structure Thread where
  t : Nat → Nat
  lt : ∀ n, t n < 2 ^ n
  compat : ∀ n, t (n + 1) % 2 ^ n = t n
theorem restriction_is_reduction (n k m : Nat) : (k * (2 * m)) % order (n + 1) = 2 * (((k % order n) * m) % order n)
theorem order_eq_pow (n : Nat) : order n = 2 ^ n
theorem third_spec (n : Nat) : third n < 2 ^ n ∧ (3 * third n) % 2 ^ n = 1 % 2 ^ n
theorem eq_zero_of_all_pow_dvd (a : Int) (h : ∀ n : Nat, ((2 : Int) ^ n) ∣ a) : a = 0
theorem third_not_integer : ¬ ∃ m : Int, ∀ n : Nat, m % ((2 : Int) ^ n) = ((third n : Nat) : Int)
theorem integer_thread_compat (m : Int) (n : Nat) : (m % ((2 : Int) ^ (n + 1))) % ((2 : Int) ^ n) = m % ((2 : Int) ^ n)
theorem integer_thread_bounds (m : Int) (n : Nat) : 0 ≤ m % ((2 : Int) ^ n) ∧ m % ((2 : Int) ^ n) < (2 : Int) ^ n
theorem third_thread_not_integer (m : Int) : (intThread m).t ≠ thirdThread.t
theorem prefix_agrees_with_natural (T : Thread) (n : Nat) : ∀ j, j ≤ n → T.t n % 2 ^ j = T.t j
theorem third_prefix_is_natural (n : Nat) : ∀ j, j ≤ n → ((third n : Nat) : Int) % ((2 : Int) ^ j) = ((third j : Nat) : Int)
```

All 12 theorems bound to this node, with the axiom dependencies the receipt records for each:

- `restriction_is_reduction`: `propext`
- `order_eq_pow`: `propext`
- `fiber`: `Quot.sound`, `propext`
- `two_pow_succ`: no axioms
- `third_spec`: `Quot.sound`, `propext`
- `eq_zero_of_all_pow_dvd`: `propext`
- `third_not_integer`: `Quot.sound`, `propext`
- `integer_thread_compat`: `propext`
- `integer_thread_bounds`: `Quot.sound`, `propext`
- `third_thread_not_integer`: `Quot.sound`, `propext`
- `prefix_agrees_with_natural`: `Quot.sound`, `propext`
- `third_prefix_is_natural`: `Quot.sound`, `propext`

### 2.3 Axiom Audit & Proof Tactics
The receipt `dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_dyadic_dual_threads_verification.json` records the axiom dependencies of each theorem under Lean core 4.33.0, no Mathlib. Tally over the 12 theorems: Quot.sound, propext: 7; none: 1; propext: 4. Allowed set in the receipt: `Quot.sound`, `propext`. No theorem depends on `sorryAx` or `Classical.choice`. The argument recorded in `ftc_finite_to_continuum.md` for `third_not_integer`: if an integer `m` had `m mod 2^n = third n` for all `n`, then `3 m - 1` would be divisible by every `2^n`, hence zero (`eq_zero_of_all_pow_dvd`), and 3 does not divide 1.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Rust Oracle / Check Program**: `code/rust/checks/checks_g02/bin/check_primitive_difference.rs` (builds the scoped Lean module and takes the census of each theorem's axiom dependencies; it is the first entry of this node's `python_checks`)
- **Second registered check**: `code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs` (statement mutations of the Lean source that must fail to compile; gated by `OMEGA_TEST_LEAN_MUTATIONS=1`)
- **Rust Kernel Workspace**: none bound to this node in the DAG record.
- **Separate model of the mathematics**: the Rust kernels listed in the node's `artifacts.rust_modules` (finite checks only); the two checks above act on the Lean source.

### 3.2 Algorithmic Complexity
No complexity statement is made. `third` is a recursive definition of the residue at each level; the theorems are statements for every level, not runs of a procedure.

### 3.3 Exact Arithmetic & Refusal Semantics
All arithmetic is exact `Nat` and `Int` arithmetic with `%`. No limit is taken and no floating point enters. There is no refusal path.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
The node would be falsified by a Lean core derivation of `False` from the stated hypotheses, by a receipt whose `source_sha256` no longer matches `../../../fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean`, by an axiom outside `propext` and `Quot.sound` appearing in the census, or by one of the mutations of §4.2 compiling. An integer `m` with `m % 2^n = third n` at every level would contradict `third_not_integer`.

### 4.2 Concrete Negative Controls & Countermodels
- `third_not_integer` and `third_thread_not_integer` are the countermodel to reading every thread as an integer; `prefix_agrees_with_natural` and `third_prefix_is_natural` are the matching positive statements at finite levels.
- Statement mutations in `code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs` for this module, each of which must fail to compile: `T1_restriction_without_inclusion`, `T2_third_wrong_lift`, `T3_third_is_integer`, `T4_integer_thread_one_level_up`, `T5_prefix_past_the_level`, `T6_third_is_an_integer_thread`, `T7_integer_thread_bound_too_small`.

### 4.3 Test Suite Integration
- **Unit Tier**: none bound to this node.
- **Integration Tier**: `code/rust/checks/checks_g02/tests/test_lean_receipts.rs` (every registered receipt matches its Lean source hash and schema; this module is registered in `code/rust/checks/checks_g02/bin/check_primitive_difference.rs`).
- **End-to-End Tier**: none bound to this node.
- **Mutation Tier**: `code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `DER-67`
- **Downstream Children**: `OWE-47`

Edges as recorded in `dag/derivation_dag.json`:

- from `OWE-01` (requires_admission; OWED; Constructive Type-Theoretic Host Substrate (S0)): Lean 4.33 core is the host logic (S0_lean_core_host).
- from `DER-67` (derives; DERIVED; Constructive Dyadic Refinement Towers, Binary Restriction Fibers, and Compatible Projective Cochains): imports DyadicPresentation and uses order, tower_pairing and pairing_restriction
- to `OWE-47` (motivates_bridge; OWED; Integer Threads on the Dyadic Dual: Selecting the Subgroup Z of Z_2 and Giving It the Discrete Topology Are Two Admissions; the Topological Route (Circle Topology, Completion U(1)) Is a Third Construction): the inverse-of-three thread is a dual thread of no integer, so integer selection is a priced input
