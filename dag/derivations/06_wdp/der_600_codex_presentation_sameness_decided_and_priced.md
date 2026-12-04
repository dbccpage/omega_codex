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
rust_oracle: "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
test_tiers:
  unit: "code/rust/tests/presentation/observers.rs"
  integration: "code/rust/checks/checks_g02/tests/test_lean_receipts.rs"
  e2e: null
  mutation: "code/rust/tests/presentation/observers.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-600: One Definition of Presentation, Compression and Emission, with Sameness of Finite Presentations Decided and Priced

## §1. Mathematical Statement

### 1.0 Reading for presentations
Rung 5 asks: given two presentations of one thing, is their sameness decided, or is the price of deciding it stated? Before this node each rung-5 result carried its own notion of presentation. DER-600 fixes one: a presentation is a carrier with an action of declared contexts and an observer; its emission is the map from finite context words to readouts; two pointed presentations are the same exactly when their emissions agree. Compression is a surjective map that respects action and observer, and it never changes sameness. For finite presentations over a finite context list, with decidable readout equality, the question is decided by a stated procedure, and its rounds, comparisons and a supplied lookup budget are stated.

### 1.1 Context & Scope
Lean 4.33.0 core only, no Mathlib, no `sorry`, no `Classical.choice`. Module `fm/lean/Math/OmegaCodex/Presentation.lean`, imports `WitnessedDifference.BehavioralQuotient` (DER-39), `WitnessedDifference.LocalToGlobalConfluence` (DER-89) and `WitnessedDifference.FiniteDistinction` (DER-34).

### 1.2 Formal Mathematical Statement
In fm/lean/Math/OmegaCodex/Presentation.lean, gives rung 5 one shared vocabulary: a Presentation over declared contexts and readouts is a carrier with an action and an observer; emission emit P x sends a finite context word to the readout after running it; two pointed presentations are Same when their emissions are equal (same_iff), which on one carrier is DER-39's behavioural equivalence (same_iff_behavioralEq). A Compression is a surjective carrier map commuting with action and observer; it preserves emission and sameness (Compression.emit_eq, Compression.preserves_same), compressions compose, and DER-39's behavioural quotient is a compression whose points are Same only when equal (quotient_same_iff_eq). Given a section of a compression's map as data, the compression factors the quotient map uniquely (quotient_coarsest_of_section, Compression.factor_unique); kernelComparison_unique is the kernel form. The current construction assumes the section; an attempted sectionless proof used Classical.choice and is not in the module, and no theorem states that a section or choice is necessary. A terminating, locally confluent rewrite system with a supplied normaliser presents its equivalence classes: two terms are Same iff their normal forms agree iff they are equivalent (rewrite_same_iff_nf_eq, rewrite_same_iff_eqv, via DER-89). Exit test, for presentations on Fin n and Fin m, a finite context list cs and decidable readout equality: Moore refinement on the n*m product table decides SameOn cs (decideSame_correct), and decides Same when cs lists every context (decideSame_iff_same). Three kinds of result are kept apart. On the refinement relation: it is stable after n*m - 1 rounds (price_rounds, rounds_lt), so any difference shows on a word over cs of length < n*m (distinguishing_word_lt, not_sameOn_iff_short_word). On the tables: the round-0 table has n*m entries, one readout comparison each (readoutComparisons_eq). On a supplied accounting model: lookupBudget is a stated expression and price_total is an inequality about it; it is not an instrumented count of an execution and not a runtime or optimality result. The comparison class is this one procedure; no lower bound is stated. Parity on 2 and 4 states is decided Same; parity against is-three on 4 states is decided not Same with the one-letter word exhibited.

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
The price has three kinds of result, kept apart. Task: decide `SameOn cs` for two pointed finite presentations over the finite context list `cs` (it is `Same` when `cs` lists every context), with decidable readout equality. Comparison class: this one refinement procedure. (1) Theorems about the refinement relation: stable after at most n*m - 1 rounds (`price_rounds`), and any difference shows on a word shorter than n*m (`distinguishing_word_lt`). (2) A theorem about the tables: exactly n*m readout comparisons, one per entry of the round-0 table (`readoutComparisons_eq`). (3) Arithmetic on a supplied accounting model: `lookupBudget` is an expression written down in the module, and `price_total` is an inequality about that expression. It is not an instrumented count of lookups in any execution, and not a runtime or optimality result. No lower bound and no optimality over other procedures is stated. The coarsest-compression theorem takes a section of the compression map as data. An attempted sectionless proof used `Classical.choice` and is not in the module. No theorem states that a section or a choice principle is necessary.

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
`OmegaCodex.Presentation`, lake target `OmegaCodexPresentation`, receipt `dag/derivations/06_wdp/evidence/lean_receipts/omega_codex_presentation_verification.json` (66 theorems, allowed axioms `propext`, `Quot.sound`).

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
Lean: the procedure itself (`decideSame`), evaluated by `decide` on the examples.

Rust, new procedure: `code/rust/src/presentation/sameness.rs` mirrors `rel`, `refineRel`, `rounds`, `decideSame`, `readoutComparisons` and `lookupBudget`. It is tested in `code/rust/tests/presentation/observers.rs` (`der_600_*`, 7 tests) on finite instances only: parity on 2 and 4 states (Same); parity against is-three on 4 states (not Same, with the one-letter word); carriers of sizes 3 and 6; and refusal of malformed tables. It is also tested on a declared enumeration: every presentation and start pair for (n, m) = (1, 1), (1, 2), (2, 2) over 2 contexts, and with n = 3, m = 2 over 1 context, with Bool readouts and every start pair (37380 cases). The enumeration compares the result with literal comparison of all words up to length n*m, and checks that a shortest difference is shorter than n*m. A mutation test shows that the round-0 table alone is not a sameness test. The Rust counts (rounds executed, readout comparisons, table lookups with no short-circuit) are counts of this Rust code on these instances. They are compared with the Lean expressions; they are not Lean theorems.

Rust, adapters only: `code/rust/src/presentation/observers/behavioral.rs` (DER-39) and `rewriting.rs` (DER-89) are the routes the Lean adapters reuse; they do not implement the two-presentation procedure.

### 3.2 Algorithmic Complexity
Lean: at most n*m - 1 refinement rounds until stable (`price_rounds`) and exactly n*m readout comparisons (`readoutComparisons_eq`). The lookup figure (n*m-1)*n*m*(1+|cs|) is the supplied `lookupBudget` expression, with `price_total` an inequality about it, not a measured count.

### 3.3 Exact Arithmetic & Refusal Semantics
All quantities are natural numbers and Booleans; no floating point.

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
The node fails if a pair of finite pointed presentations is found where `decideSame` disagrees with equality of emissions on words over `cs`, or where two presentations differ only on words of length at least n*m.

### 4.2 Concrete Negative Controls & Countermodels
Parity on 2 states against is-three on 4 states: decided not Same, distinguished by the one-letter word. The Kleene fixture of DER-89 shows the termination hypothesis of the rewrite adapter cannot be dropped.

### 4.3 Test Suite Integration
`cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module OmegaCodex.Presentation --verify-receipt`; `code/rust/checks/checks_g02/tests/test_lean_receipts.rs`; `cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test presentation_observers` (debug and `--release`).

### 4.4 DAG Dependency Linkages
Parents: OWE-01, OWE-04 (admissions); DER-39, DER-89, DER-34 (derives). Spine placement: rung 5.
