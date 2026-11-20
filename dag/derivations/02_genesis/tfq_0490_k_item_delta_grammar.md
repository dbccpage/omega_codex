# [TFQ-0490] k-item-delta-grammar

> **Stage**: `GENESIS` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `c06b7aeb-a75f-538e-ad42-b19e32eb4eee`  
> **Parent Derivation**: [TFQ-0488](tfq_0488_declared_challenge_import_per_level.md)

---

## 1. Abstract & Formal Statement

The sealed candidate space is enumerated to cost two (at most two items, arity at most two), with pruning lemmas certified against the unpruned space: unreferenced fresh data and forms never matter, an instance-only delta changes the target pair's profiles only if an instance mentions a target datum, and a delta holding a uniform-rule item is never a minimum valid response (rule_item_never_minimal). The second derivation's rung one enumerated three-item deltas (min_responses_three) under a node guard, but no k-item delta grammar with pruning lemmas proved beyond cost two exists, and the distance bound of two is not known to be the grammar's (S-4). The education audit lists k-item delta grammars with pruning lemmas as a missing prerequisite of the S(n) bridge.

### Governing Obligation
Define the k-item delta grammar for k ≥ 3, state and prove the pruning lemmas it relies on, and certify the pruned enumeration against the unpruned space at each declared k before using any k-item minimum. This file checks one empty base with two data and arity one: 9 well-formed deltas of at most two items, 2 of them with unequal target bits. The 3-item rule extension equalizes those bits, and an instance of argument 2 keeps them false. Arity two, a grammar for 3 or more items, and the sealed cost-two minimum stay open.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Open: the cost-two minimum (CL-3-MIN-TWO) is relative to the sealed grammar and bounds, and nothing here establishes a k-item minimum or a bound on response size. This file checks one empty base with two data and arity one: 9 well-formed deltas of at most two items, 2 of them with unequal target bits. The 3-item rule extension equalizes those bits, and an instance of argument 2 keeps them false. Arity two, a grammar for 3 or more items, and the sealed cost-two minimum stay open. Checked slice, status unchanged. Narrowed in Lean 4 to one empty base with two data and arity one. Over a 10-atom universe, the well-formed admissions of one item are a fresh datum and one unary form, and the well-formed admissions of two items are datum-then-datum, datum-then-form, form-then-datum, form-then-form, form-then-rule, form-then-instance of argument 0, and form-then-instance of argument 1. That census has 9 well-formed deltas, and 7 of them leave the two target profile bits equal. The two form-then-instance deltas leave those bits unequal. The form-then-rule delta sets both bits true. Extending the argument-0 instance by the uniform rule makes a 3-item delta whose bits are equal, while the 2-item prefix has unequal bits. A fresh datum, then a form, then an instance of argument 2, keeps both target bits false and records that fresh argument. Arity two, a grammar for 3 or more items, and the sealed cost-two minimum on the full unpruned space stay open. The mention file and the rule-bridge file are not rechecked. AuthorityEffect is None.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/Imported/GenesisDerivation/Derivation/Mention.lean::collapsed_fresh_datum`](../../../lean4/Imported/GenesisDerivation/Derivation/Mention.lean)
- [`lean4/Imported/GenesisDerivation/Derivation/RuleBridge.lean::rule_item_never_minimal`](../../../lean4/Imported/GenesisDerivation/Derivation/RuleBridge.lean)
- [`lean4/PregenesisKItemDeltaGrammar.lean::form_rule_both_true`](../../../lean4/PregenesisKItemDeltaGrammar.lean)
- [`lean4/PregenesisKItemDeltaGrammar.lean::fresh_datum_pairs_do_not_separate`](../../../lean4/PregenesisKItemDeltaGrammar.lean)
- [`lean4/PregenesisKItemDeltaGrammar.lean::nine_well_formed`](../../../lean4/PregenesisKItemDeltaGrammar.lean)
- [`lean4/PregenesisKItemDeltaGrammar.lean::no_single_item_separates`](../../../lean4/PregenesisKItemDeltaGrammar.lean)
- [`lean4/PregenesisKItemDeltaGrammar.lean::off_target_instance_keeps_bits`](../../../lean4/PregenesisKItemDeltaGrammar.lean)
- [`lean4/PregenesisKItemDeltaGrammar.lean::one_hundred_pairs`](../../../lean4/PregenesisKItemDeltaGrammar.lean)
- [`lean4/PregenesisKItemDeltaGrammar.lean::rule_extension_equalizes`](../../../lean4/PregenesisKItemDeltaGrammar.lean)
- [`lean4/PregenesisKItemDeltaGrammar.lean::rule_extension_is_longer`](../../../lean4/PregenesisKItemDeltaGrammar.lean)
- [`lean4/PregenesisKItemDeltaGrammar.lean::separating_pairs_are_two`](../../../lean4/PregenesisKItemDeltaGrammar.lean)
- [`lean4/PregenesisKItemDeltaGrammar.lean::seven_leave_bits_equal`](../../../lean4/PregenesisKItemDeltaGrammar.lean)
- [`lean4/PregenesisKItemDeltaGrammar.lean::ten_atoms`](../../../lean4/PregenesisKItemDeltaGrammar.lean)
- [`lean4/PregenesisKItemDeltaGrammar.lean::well_formed_pairs_are`](../../../lean4/PregenesisKItemDeltaGrammar.lean)
- [`lean4/PregenesisKItemDeltaGrammar.lean::well_formed_singles_are`](../../../lean4/PregenesisKItemDeltaGrammar.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`atlas/finite_obstruction_calculus/genesis/code/rust/src/enumeration.rs::iter_cost2_deltas`](../../../atlas/finite_obstruction_calculus/genesis/code/rust/src/enumeration.rs)

---

## 4. Downstream Derivations (Outgoing DAG Links)

*None (Leaf or Terminal derivation in current tree)*

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/finite_obstruction_calculus/genesis/docs/sources/continuation.txt:1081-1084`
  - `atlas/finite_obstruction_calculus/genesis/docs/sources/genesis_source.txt:414-433`
  - `external:sha256:0d098004a566c40656af6035d6e66ff13f7e873b11966677df080686a1b29cf9:1101`
