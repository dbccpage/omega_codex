---
id: "DER-600"
code: "CODEX-PRESENTATION-SAMENESS-DECIDED-AND-PRICED"
title: "codex_presentation_sameness_decided_and_priced"
stage: "06_wdp"
status: "DERIVED"
uuid: "1bd83953-a785-563b-8849-fe15e4aa5c37"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-34"
  - "DER-39"
  - "DER-89"
children: []
ledger_rows:
  - "N14"
  - "N15"
  - "N16"
lean_module: "OmegaCodex.Presentation"
lean_theorems:
  - "emit_nil"
  - "emit_cons"
  - "same_iff"
  - "Same.refl"
  - "Same.symm"
  - "Same.trans"
  - "same_iff_behavioralEq"
  - "map_run"
  - "emit_eq"
  - "same"
  - "preserves_same"
  - "ext"
  - "kernel_le_behavioral"
  - "quotient_same_iff_eq"
  - "factor_spec"
  - "factor_unique"
  - "quotient_coarsest_of_section"
  - "kernelComparison_unique"
  - "rewrite_emit"
  - "rewrite_same_iff_nf_eq"
  - "rewrite_same_iff_eqv"
  - "sameOn_iff_same"
  - "countTrue_le_length"
  - "countTrue_mono"
  - "eq_of_countTrue_eq"
  - "all_false_of_countTrue_zero"
  - "length_flatMap_const"
  - "mem_allPairs"
  - "allPairs_length"
  - "bool_not_inj"
  - "rel_true_iff"
  - "exists_word_of_rel_false"
  - "rel_succ_eq_of_stable"
  - "stable_succ"
  - "stable_add"
  - "rel_add_eq_of_stable"
  - "rel_true_iff_of_stable"
  - "falseCount_le"
  - "rel_succ_imp"
  - "falseCount_step_imp"
  - "falseCount_mono"
  - "stable_of_falseCount_eq"
  - "stable_zero_of_falseCount_zero"
  - "stable_or_count"
  - "price_rounds"
  - "rounds_lt"
  - "strict_run_length_le"
  - "lookup_tabulate"
  - "entries_map_const"
  - "entries_tabulate"
  - "lookup_tables"
  - "decideSame_eq_rel"
  - "decideSame_correct"
  - "decideSame_iff_same"
  - "distinguishing_word_lt"
  - "not_sameOn_iff_short_word"
  - "readoutComparisons_eq"
  - "entries_tables"
  - "price_arith"
  - "price_total"
  - "unit_mem_singleton"
  - "parity2_parity4_decided"
  - "parity2_same_parity4"
  - "parity2_isThree4_decided"
  - "parity2_isThree4_word"
  - "parity2_not_same_isThree4"
python_oracle: "scripts/check_primitive_difference.py"
test_tiers:
  unit: "code/rust/tests/presentation/observers.rs"
  integration: "tests/test_lean_receipts.py"
  e2e: null
  mutation: "code/rust/tests/presentation/observers.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-600: One Definition of Presentation, Compression and Emission, with Sameness of Finite Presentations Decided and Priced

## §1. Mathematical Statement

### 1.0 Reading for presentations
Rung 5 asks: given two presentations of one thing, is their sameness decided, or is the price of deciding it stated? Before this node each rung-5 result carried its own notion of presentation. DER-600 fixes one: a presentation is a carrier with an action of declared contexts and an observer; its emission is the map from finite context words to readouts; two pointed presentations are the same exactly when their emissions agree. Compression is a surjective map that respects action and observer, and it never changes sameness. For finite presentations the question is decided by a stated procedure with a stated cost.

### 1.1 Context & Scope
Lean 4.33.0 core only, no Mathlib, no `sorry`, no `Classical.choice`. Module `lean4/OmegaCodex/Presentation.lean`, imports `WitnessedDifference.BehavioralQuotient` (DER-39), `WitnessedDifference.LocalToGlobalConfluence` (DER-89) and `WitnessedDifference.FiniteDistinction` (DER-34).

### 1.2 Formal Mathematical Statement
In lean4/OmegaCodex/Presentation.lean, gives rung 5 one shared vocabulary: a Presentation over declared contexts and readouts is a carrier with an action and an observer; emission emit P x sends a finite context word to the readout after running it; two pointed presentations are Same when their emissions are equal (same_iff), which on one carrier is DER-39's behavioural equivalence (same_iff_behavioralEq). A Compression is a surjective carrier map commuting with action and observer; it preserves emission and sameness (Compression.emit_eq, Compression.preserves_same), compressions compose, and DER-39's behavioural quotient is a compression whose points are Same only when equal (quotient_same_iff_eq) and through which every compression factors uniquely when a section is supplied (quotient_coarsest_of_section, Compression.factor_unique, kernelComparison_unique); without a section the factor map needs Classical.choice and is not stated. A terminating, locally confluent rewrite system with a supplied normaliser presents its equivalence classes: two terms are Same iff their normal forms agree iff they are equivalent (rewrite_same_iff_nf_eq, rewrite_same_iff_eqv, via DER-89). Exit test: for presentations on Fin n and Fin m over a finite context list cs with decidable readout equality, Moore refinement on the n*m product table decides SameOn cs (decideSame_correct, decideSame_iff_same when cs lists every context), is stable after n*m - 1 rounds (price_rounds, rounds_lt), so any difference shows on a word of length < n*m (distinguishing_word_lt, not_sameOn_iff_short_word); the procedure makes n*m readout comparisons (readoutComparisons_eq) and at most (n*m-1)*n*m*(1+|cs|) table lookups (price_total). The n*m bound is an upper bound for this procedure only; no lower bound or optimality over other procedures is claimed. Parity on 2 and 4 states is decided Same; parity against is-three on 4 states is decided not Same with the one-letter word exhibited.

### 1.3 Admitted Structural Imports
- S0 Lean core host (OWE-01): structures, `Quot`, `propext`.
- M3 step dynamics (OWE-04): a declared context action and its word closure.
- For the rewrite adapter: termination, local confluence and a normaliser are supplied hypotheses, not derived.
- For the decision procedure: carriers `Fin n` and `Fin m`, a finite context list `cs`, decidable readout equality.

### 1.4 Governing Obligation
Rung 5's recorded gap, "a single definition of presentation, compressed presentation and emission that these nodes share", and its exit test.

### 1.5 Claim Hygiene Scope
Kept separate, as AGENTS.md asks:
- Formal distinction: `Presentation`, `emit`, `Same`, `Compression`, the quotient and its factorisation.
- Structural obstruction: `distinguishing_word_lt`, `not_sameOn_iff_short_word` (a difference is witnessed by a word shorter than n*m).
- Operational specification: `decideSame` (Moore refinement on the product table) with `decideSame_correct`.
- Performed witnessing: the `decide` examples on 2- and 4-state parity presentations only.
The price is an upper bound. Task: decide `SameOn cs` for two pointed finite presentations. Comparison class: this one refinement procedure. Cost measures: rounds (at most n*m - 1), readout comparisons (exactly n*m), table lookups (at most (n*m-1)*n*m*(1+|cs|)). No lower bound and no optimality over other procedures is stated. The coarsest-compression theorem takes a section as data; the version without a section needs choice and is not in the module.

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
`OmegaCodex.Presentation`, lake target `OmegaCodexPresentation`, receipt `docs/omega_codex_presentation_verification.json` (66 theorems, allowed axioms `propext`, `Quot.sound`).

### 2.2 Primary Declarations & Theorems
- Definitions: `Presentation`, `Pointed`, `run`, `emit`, `Same`, `Compression`, `quotient`, `quotientMap`, `Normaliser`, `rewritePresentation`, `FinPresentation`, `rel`, `refineRel`, `decideSame`, `rounds`, `readoutComparisons`, `lookupBudget`.
- Shared vocabulary: `same_iff`, `same_iff_behavioralEq`.
- Compression: `Compression.emit_eq`, `Compression.preserves_same`, `Compression.kernel_le_behavioral`, `Compression.factor_unique`, `quotient_same_iff_eq`, `quotient_coarsest_of_section`, `kernelComparison_unique`.
- Rewriting: `rewrite_same_iff_nf_eq`, `rewrite_same_iff_eqv`.
- Decision and price: `rel_true_iff`, `decideSame_correct`, `decideSame_iff_same`, `price_rounds`, `rounds_lt`, `distinguishing_word_lt`, `not_sameOn_iff_short_word`, `readoutComparisons_eq`, `price_total`, `strict_run_length_le`.
- Examples: `parity2_parity4_decided`, `parity2_same_parity4`, `parity2_isThree4_decided`, `parity2_not_same_isThree4`.

### 2.3 Axiom Audit & Proof Tactics
From the receipt:
- Quot.sound, propext: 25 theorems
- Quot.sound: 17 theorems
- propext: 14 theorems
- no axioms: 10 theorems

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
Lean: the procedure itself (`decideSame`), evaluated by `decide` on the examples. Rust: `code/rust/src/presentation/observers/behavioral.rs` (finite behavioural refinement, DER-39) and `rewriting.rs` (normal forms, DER-89) implement the same two routes on finite carriers.

### 3.2 Algorithmic Complexity
At most n*m - 1 refinement rounds; n*m readout comparisons; at most (n*m-1)*n*m*(1+|cs|) table lookups (`price_total`). These are upper bounds checked in Lean for this procedure.

### 3.3 Exact Arithmetic & Refusal Semantics
All quantities are natural numbers and Booleans; no floating point.

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
The node fails if a pair of finite pointed presentations is found where `decideSame` disagrees with equality of emissions on words over `cs`, or where two presentations differ only on words of length at least n*m.

### 4.2 Concrete Negative Controls & Countermodels
Parity on 2 states against is-three on 4 states: decided not Same, distinguished by the one-letter word. The Kleene fixture of DER-89 shows the termination hypothesis of the rewrite adapter cannot be dropped.

### 4.3 Test Suite Integration
`python scripts/check_primitive_difference.py --module OmegaCodex.Presentation --verify-receipt`; `tests/test_lean_receipts.py`; `cargo test --test presentation_observers`.

### 4.4 DAG Dependency Linkages
Parents: OWE-01, OWE-04 (admissions); DER-39, DER-89, DER-34 (derives). Spine placement: rung 5.
