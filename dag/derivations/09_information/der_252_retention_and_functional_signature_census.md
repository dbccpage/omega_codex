---
id: "DER-252"
code: "TFQM-RETENTION-AND-FUNCTIONAL-SIGNATURE-CENSUS"
title: "Retention and Functional Signature Census: 19 of 64 and 20 of 32 Realisable, with Witnesses and Necessity"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.SignatureCensus"
lean_file: "fm/lean/WitnessedDifference/SignatureCensus.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_signature_census_verification.json"
parents:
  - "OWE-01"
  - "DER-69"
  - "DER-39"
children:
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g06/src/bin/check_signature_census.rs"
  - "code/rust/checks/checks_g06/tests/test_signature_census.rs"
  - "code/rust/checks/checks_g09/tests/test_signature_census_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-252: Retention and Functional Signature Census: 19 of 64 and 20 of 32 Realisable, with Witnesses and Necessity

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction (a finite census of which predicate combinations occur), with a structural obstruction for each excluded combination. It is not an operational specification and not a performed witnessing. No phenomenology is read into the predicates.

**Retention class.** A retention system is a state type `X` with decidable equality, an input type `I`, a raw report `raw : X → O`, a recognition map `recog : O → P` and a total action `act : I → X → X`. Six predicates give a `Bool` tuple `b = (N, V, O, T, K, A)`:

- `N` Nontrivial: two distinct states.
- `V` Reversible: every input acts injectively.
- `O` Observable: the raw report is injective.
- `T` Tolerance: two different raw reports have the same recognition.
- `K` Minimal: behavioural equivalence for the recognized report is equality.
- `A` Active: some input moves some state.

Criterion `rcrit`: if `N = 0` then `(V, O, T, K, A) = (1, 1, 0, 1, 0)`; if `N = 1` then `O ∧ ¬T → K`, and `¬A → V ∧ (K ↔ O ∧ ¬T)`.

**Functional class.** A functional system is a type `X` with decidable equality, a presentation `q`, a report `s`, a context map `t : X → X` and a target `b`. Five predicates give a tuple `(F, P, S, C, B)`: `F` = `Linked q s`, `P` = `Stable q t`, `S` = `Stable s t`, `C` = `s = b` pointwise, `B` = `BlindSpot q`. Criterion `fcrit`: `(B ∨ F) ∧ ¬(F ∧ P ∧ ¬S)`.

**What is derived.**

1. Necessity. Every retention system, over any carrier, input type and label types, has a tuple satisfying `rcrit`. Every functional system has a tuple satisfying `fcrit`.
2. Sufficiency. Every tuple accepted by `rcrit` has a witness on `Fin n` with `n ≤ 4`, one input and `Nat` labels. Every tuple accepted by `fcrit` has a witness on `Fin n` with `n ≤ 3`.
3. Census. A tuple is accepted iff some system realises it, for both classes.
4. Counts. 19 of the 64 retention tuples are accepted: 1 with `N = 0`, 4 with `N = 1, A = 0`, 14 with `N = 1, A = 1`. 20 of the 32 functional tuples are accepted; the two excluded families have sizes 8 and 4 and are disjoint.

**No minimum.** The witness sizes 4 and 3 are what the chosen constructions use. No claim is made that fewer states fail.

## §2. Derivation

Step 1 (retention, necessity). Four lemmas, each for arbitrary `raw`, `recog`, `act`:

- `trivial_signature`: `¬ Nontrivial X` gives `Reversible act ∧ Observable raw ∧ ¬ Tolerance raw recog ∧ Minimal raw recog act ∧ ¬ Active act`.
- `minimal_of_observable`: `Observable raw` and `¬ Tolerance raw recog` give `Minimal raw recog act`.
- `reversible_of_inactive`: `¬ Active act → Reversible act`.
- `inactive_minimal_iff`: for `¬ Active act`, `Minimal raw recog act ↔ Observable raw ∧ ¬ Tolerance raw recog`.

They reuse `injective_report_behavioral_minimal`, `inactive_behavior_iff_report` and `singleton_identity` of DER-69 (`FunctionalClassification`). `retention_necessary`: `RMatches raw recog act b → rcrit b = true`.

Step 2 (retention, sufficiency). `retention_witness_matches`: for `rcrit b = true`, the witness `rwit b` satisfies `RMatches (rwit b).rawF (rwit b).recog (rwit b).act b` and `(rwit b).n ≤ 4`. The successor of a witness is the identity, the cycle, the saturating step or the constant 0. For `K = 1` minimality is certified by distinguishing words of length below `n`; for `K = 0` it is refuted by a constant recognized report, through `greatest_invariant_relation` of DER-39.

Step 3 (retention, census and count). `retention_census`: `rcrit b = true ↔ RRealisable b`. `retention_count`: `allRSigs.length = 64`, 19 accepted, split 1, 4, 14. `retention_trivial_unique`: the one accepted tuple with `N = 0` is `(false, true, true, false, true, false)`.

Step 4 (functional). `functional_necessary`: `FMatches q s t target b → fcrit b = true`, from `no_blind_spot_linked` and `linked_stability` of DER-69. `functional_witness_matches`: a witness `fwit b` with `(fwit b).n ≤ 3`. `functional_census`: `fcrit b = true ↔ FRealisable b`. `functional_count`: `allFSigs.length = 32`, 20 accepted, 8 excluded by `¬B ∧ ¬F`, 4 by `F ∧ P ∧ ¬S`. `functional_exclusions_disjoint`: no tuple is in both excluded families.

**Check script run for this paper.** `scripts/check_signature_census.py` was run once from the clone with the repository's Python environment. It ended with `FINITE_COMPUTATION OK`, every listed check `PASS`, among them: Lean retention witnesses 0 mismatches, Lean functional witnesses 0 mismatches, 20 functional signatures seen in a search over models of at most 3 states with 0 rejected, and two negative checks (a looser retention criterion accepts 50 where the search finds 19; a tighter functional criterion accepts 12 where the search finds 20). The Lean module was not rebuilt and the test files were not run.

## §3. Lean Correspondence

Module `WitnessedDifference.SignatureCensus` in `fm/lean/WitnessedDifference/SignatureCensus.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_signature_census_verification.json`: the receipt records 29 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 8; none: 18; propext: 3. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 29 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `retention_necessary`
- `trivial_signature`
- `minimal_of_observable`
- `reversible_of_inactive`
- `inactive_minimal_iff`
- `retention_witness_matches`
- `retention_census`
- `retention_count`
- `retention_trivial_unique`
- `functional_necessary`
- `functional_witness_matches`
- `functional_census`
- `functional_count`
- `functional_exclusions_disjoint`

Supporting statements bound to the node: `retention_witness_check`, `rcrit_of_constraints`, `false_of_iff`, `eq_false_of_iff`, `all_eq_of_trivial`, `identity_of_inactive`, `recognized_injective`, `observable_of_recognized`, `minimal_of_distinguishing`, `not_minimal_of_const`, `bool_iff_of_beq`, `rmatches_of_rcheck`, `functional_witness_check`, `fcrit_of_constraints`, `fmatches_of_fcheck`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `DER-69` (derives): imports FunctionalClassification and reuses no_blind_spot_linked, linked_stability, injective_report_behavioral_minimal, inactive_behavior_iff_report and singleton_identity for the necessity side; adds the sufficiency witnesses and the census iff.
- from `DER-39` (derives): uses BehavioralEq, run and greatest_invariant_relation of BehavioralQuotient (imported through FunctionalClassification) for the minimality predicate and its certificates.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction from the statements of TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`, `code/rust/src/category_theory/finite_functional_classification.rs` (`RetentionSignature::is_realizable`, `realize_retention`, `FunctionalSignature::is_realizable`, `realize_functional`, and the two implication-countermodel functions), and its test in PFP at revision `8050c66900899771766f33e8f5fdd200b7dd9120`, `code/rust/tests/core_category_theory/finite_functional_classification.rs`. The module imports `WitnessedDifference.FunctionalClassification` (DER-69), which carries the necessity lemmas only.

Differences from the source, as recorded: necessity is a theorem over every carrier, input type and label type, where the source enumerates machines with at most three states; reversible is read as injective action per input (on finite carriers the source's permutation-column test; on infinite carriers weaker than bijectivity); the empty carrier is allowed and realises the same tuple as a singleton; recognition is a map on raw report values.

Errata: the list of PR #69 (`dag/derivations/integration/tfqm_pfprust_2026-11-11/ERRATA.md`) was searched. It has no entry naming `finite_functional_classification.rs`. It has one general item, "Census prose", saying the source cites an independent Python implementation that is not in the sources at the pinned revisions; that item does not name this file. This paper relies on no source prose: only on the Lean statements and on the repository's own check script.

Named modelling inputs (not Lean axioms): `DecidableEq` on the state type (used to turn the absence of a distinct pair into equality without classical logic); the chosen predicate readings; list-presented `Fin n` witnesses with `Nat` labels.

## §6. Limits and What Is Not Claimed

- The witness sizes are not claimed as minima.
- Report equivalences that are not induced by a map on raw reports are outside the retention class.
- The source's implication-countermodel functions are not restated in Lean. An implication between predicate literals fails exactly when an accepted tuple satisfies its premises and refutes its conclusion, which the census supplies; that sentence is a reading of the census, not a separate theorem.
- The counts 19 and 20 are counts of accepted `Bool` tuples under these particular predicate readings. A different reading of any predicate would give a different census.
- Not claimed: any interpretation of the predicates as memory, awareness or function in a physical or biological system; any information-theoretic quantity.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.
