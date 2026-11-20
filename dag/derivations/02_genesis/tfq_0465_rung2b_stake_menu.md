# [TFQ-0465] rung2b-stake-menu

> **Stage**: `GENESIS` | **Status**: `PROVED_LEAN`  
> **UUID**: `5c1d3782-fb74-553e-94c5-a52bd8537678`  
> **Parent Derivation**: [TFQ-0464](tfq_0464_rung2a_stake_declared_label.md)

---

## 1. Abstract & Formal Statement

Rung two track two (pull request 135) answers Challenge 2, the stake read off the state, within a declared menu and rectangle and by finite computation only. The menu has nine rules E1 to E9 reading six observables (profile equality, profile emptiness, profile size, pair-orbit membership, class count, requirement pattern). On both readings, both measures, two items, arity two, four held data, fifteen rounds and guard 250 (847 reached regimes), six rules commute with every renaming over 1,345,706 cases, while E3, E4 and E6, which read pair orbits, are OPEN at transport replay. E4 alone generates demands of both kinds and its invariance is among the OPEN three, so no member is both checked invariant and two-kinded; all nine are retained.

### Governing Obligation
Compute each menu rule's labels under every datum and form renaming on the reached regimes and its generation of both demand kinds under growth, and list the members that are both.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Declared nine-rule stake menu over six observables, frozen before computation (assumption)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Within this menu and rectangle only, with no Lean; that no other rule qualifies is not claimed, and E3 and E4 invariance is answered later only in continuation attempt one's Lean mirror, whose orbit is not checked against the Python orbit the rules read (G-9).

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch9.lean::WitnessedDifference.WdpBatch9.profile_equality_renaming_invariant`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch9.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch9.lean::WitnessedDifference.WdpBatch9.rung2b_stake_menu_no_member_both_invariant_and_two_kinded`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch9.lean)
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch9Rep.lean::WitnessedDifference.WdpBatch9Rep.rep_rung2b_stake_menu`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch9Rep.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `missing obligation: the second-derivation rung trees hold no Rust`

---

## 4. Downstream Derivations (Outgoing DAG Links)

*None (Leaf or Terminal derivation in current tree)*

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/finite_obstruction_calculus/genesis/docs/sources/continuation.txt:260`
  - `atlas/finite_obstruction_calculus/genesis/docs/sources/continuation.txt:381-385`
  - `github:dbccpage/19L57G1@85a83ae7c/research/second/claim_ledger.md:149`
