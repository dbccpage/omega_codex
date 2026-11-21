---
id: "DER-101"
code: "L57-FAMILY-KNOWLEDGE-EXCEEDS-CORRESPONDENCE-BALLOT"
title: "Family Knowledge: Exact Exceeding Condition, Minimal Counts, Correspondence, Aggregation Loss and Ballot Compression"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.FamilyKnowledge"
lean_file: "lean4/WitnessedDifference/FamilyKnowledge.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_family_knowledge_verification.json"
parents:
  - "OWE-01"
  - "DER-43"
  - "DER-24"
  - "DER-34"
children:
  - "DER-122"
  - "DER-123"
  - "DER-167"
  - "OWE-19"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_family_knowledge_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-101: Family Knowledge: Exact Exceeding Condition, Minimal Counts, Correspondence, Aggregation Loss and Ballot Compression

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction. The statements say which finite families of presentations `Nat → Nat` determine a question on a finite list of data, and how that changes when members are added, removed, renamed or compressed. This is not a model of any institution, committee or voting procedure; "family" is a `List (Nat → Nat)`, "seat" is a member of it, "ballot" is a member composed with a map. Those words are readings and no theorem statement uses them.

**Definitions.** Data are the `Nat`s listed in `D`. The joint signature of a family `Q` at `x` is the list of member values `sig Q x`; `SigEq Q x y` says the signatures agree. `Knows D Q q`: on `D`, equal joint signature implies equal `q`. `information D Q` is the number of distinct joint signatures on `D`. It is a class count; it is not bits and not entropy. `Exceeds D Q q`: the family knows `q` while no single member does.

**What is derived.**

1. `Knows` is the same as `q` factoring on `D` through the joint signature, and the same as factoring through the first-datum representative map that the source's joint presentation computes.
2. `information D Q ≤ |D|`. Adding `q` to `Q` leaves the information unchanged iff `Q` knows `q`; otherwise it strictly raises it.
3. A family exceeds iff every `q`-separated pair is separated by some member and every member merges some `q`-separated pair.
4. **Minimum for exceeding.** Task: a nonempty family knows `q` while no member does. Comparison class: families of presentations `Nat → Nat` on `List Nat` carriers. Cost measures (two, stated separately): the number of members, and the number of pairwise distinct data. Values: at least 2 members and at least 3 pairwise distinct data; both are attained at once by `[p1, p2]` on `[0, 1, 2]` with `q3`.
5. The shared datum index is an admission: re-indexing one member destroys the knowledge, while one renaming applied everywhere (with a left inverse) preserves it.
6. Aggregation: members already known add nothing; a member is essential iff the rest do not know it; duplicates are inert; two families with the same partition know the same questions, although only one of them may exceed.
7. Ballots: what composed members know, the family knows. The converse fails on four points; an injective ballot map keeps the knowledge in the carried instance.
8. Decided negative fixtures (§2, step 7).

## §2. Derivation

Step 1 (knowledge as factoring). `knows_iff_factorsOn`: `Knows D Q q ↔ FactorsOn D (sig Q) q`. `knows_iff_classRep`: `Knows D Q q ↔ FactorsOn D (classRep D Q) q`. `FactorsOn` is a local definition, not the root-library one.

Step 2 (information). `information_le_carrier`: `information D Q ≤ D.length`. `information_append_of_knows`: `Knows D Q q → information D (Q ++ [q]) = information D Q`. `information_lt_of_not_knows`: `¬ Knows D Q q → information D Q < information D (Q ++ [q])`. `knows_iff_information_eq` joins the two.

Step 3 (exceeding). `exceeds_iff`:

    Exceeds D Q q ↔ (∀ x y ∈ D, q x ≠ q y → ∃ p ∈ Q, p x ≠ p y) ∧ (∀ p ∈ Q, ∃ x y ∈ D, p x = p y ∧ q x ≠ q y).

Step 4 (the minimum). `exceeds_pair`: a nonempty exceeding family has members `p`, `p'` and data `x`, `y` with `p x = p y`, `q x ≠ q y`, `p' x ≠ p' y`. `exceeds_member_count`: `2 ≤ Q.length`. `exceeds_three_data`: three pairwise distinct data in `D`. `no_exceeding_single_member`: `¬ Exceeds D [p] q`. `no_exceeding_on_two_points`: `¬ Exceeds [0, 1] Q q` for nonempty `Q`. `exceeds_three_two`: `Exceeds [0, 1, 2] [p1, p2] q3`. `exceeds_three_two_resolution`: each of `p1`, `p2`, `q3` alone has information 2 on `[0, 1, 2]` and `[p1, p2]` has 3. `exceeds_minimum` states the two lower bounds for every instance together with the attaining instance (`[p1, p2].length = 2`, `[0, 1, 2].Nodup`, `[0, 1, 2].length = 3`).

Step 5 (correspondence). `correspondence_matters`: `Knows [0, 1, 2] [p1, p2] q3 ∧ ¬ Knows [0, 1, 2] [p1, fun x => p2 (swap01 x)] q3`. `knows_rename` (hypothesis `∀ x, σ (τ x) = x`): knowledge of the renamed family on `D.map τ` is knowledge of the original on `D`.

Step 6 (aggregation and ballots). `aggregates_inert_knows` and `aggregates_inert` (hypothesis: every `m ∈ M` is known by `Q`): `Knows D (Q ++ M) q ↔ Knows D Q q` and `information D (Q ++ M) = information D Q`. `essential_iff`: `information D (Q1 ++ Q2) < information D (Q1 ++ p :: Q2) ↔ ¬ Knows D (Q1 ++ Q2) p`. `duplicate_inert`. `same_partition_knows`: equal `SigEq` on `D` gives equal `Knows`. `aggregate_hides_exceeding`: on `[0, 1, 2, 3]`, `[parity, half]` and the single member `id` have the same partition; the first exceeds for the identity question and the second does not. `consensus_after_loss`: dropping `p2` turns the pair `(0, 2)` from separated to merged and loses `q3`. `information_without_determination`: `[parity]` has information 2 and does not know `half`. `residual_answerable`: adjoining the indicator of `x` removes the residual pair `(x, y)`. `knows_of_known_members`, `ballot_compression` (`Knows D (ballots fs Q) q → Knows D Q q`), `sincere_known`. `ballot_loses_exceeding`: `[parity, half]` exceeds for `xorPH`, both sincere ballots are constantly 2, and the constant ballots do not know `xorPH`. `injective_ballot_keeps`: the ballots through `fun v => 1 - v` know `xorPH`.

Step 7 (negative fixtures). `empty_family_exceeds_constant`: `Exceeds [0, 1] [] (fun _ => 0)`, so the nonemptiness hypothesis of the bounds is used. `knows_rename_needs_inverse`: without the left inverse `knows_rename` fails. `unknown_member_adds`: adding `half` to `[parity]` raises information from 2 to 4, so the hypothesis of `aggregates_inert` is used. `constant_member_keeps_residual`: the member added in `residual_answerable` must separate.

## §3. Lean Correspondence

Module `WitnessedDifference.FamilyKnowledge` in `lean4/WitnessedDifference/FamilyKnowledge.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_family_knowledge_verification.json`: the receipt records 60 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 34; none: 16; propext: 10. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 60 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `knows_iff_factorsOn`
- `knows_iff_classRep`
- `information_le_carrier`
- `information_append_of_knows`
- `information_lt_of_not_knows`
- `knows_iff_information_eq`
- `exceeds_iff`
- `exceeds_pair`
- `exceeds_member_count`
- `exceeds_three_data`
- `no_exceeding_on_two_points`
- `no_exceeding_single_member`
- `exceeds_three_two`
- `exceeds_three_two_resolution`
- `exceeds_minimum`
- `correspondence_matters`
- `knows_rename`
- `aggregates_inert`
- `aggregates_inert_knows`
- `essential_iff`
- `duplicate_inert`
- `aggregate_hides_exceeding`
- `same_partition_knows`
- `consensus_after_loss`
- `information_without_determination`
- `residual_answerable`
- `knows_of_known_members`
- `ballot_compression`
- `sincere_known`
- `ballot_loses_exceeding`
- `injective_ballot_keeps`
- `empty_family_exceeds_constant`
- `knows_rename_needs_inverse`
- `unknown_member_adds`
- `constant_member_keeps_residual`

Supporting statements bound to the node: `sigEq_iff_sig`, `factors_of_determined`, `knows_member`, `knows_mono`, `knows_comp`, `not_knows_iff_witness`, `mem_dd`, `nodup_dd`, `mem_del_of_ne`, `length_del_of_mem`, `nodup_length_le`, `valueCount_le`, `valueCount_lt`, `information_le_of_sigEq`, `information_mono`, `information_congr_mem`, `sig_append`, `sigEq_single`, `exists_separator_of_not_sigEq`, `not_knows_single_iff`, `exceeds_nil_iff`, `sigEq_append_of_known`, `ballot_known`, `settled_transfer`, `classRep_sig`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): FamilyKnowledge requires the Lean core host S0_lean_core_host.
- from `DER-43` (derives): FamilyKnowledge states knowledge of a question by a finite family as determination on a carrier, the pointwise-descent reading that DER-43 carries for observers; no Lean import.
- from `DER-24` (derives): FamilyKnowledge counts distinct joint signatures and states strict growth when an unknown question is adjoined, the family-level analogue of the class-count growth bridge in DER-24; no Lean import.
- from `DER-34` (derives): FamilyKnowledge states that adjoining a known member leaves the signature count fixed, the stationary-step reading beside the stabilization bound in DER-34; the chain corollary is not restated here.
- to `DER-122` (derives; DERIVED): Imports FamilyKnowledge: nodup_length_le for the uncovered-pair count, information for the exact-N refutation.
- to `DER-123` (derives; DERIVED): Imports FamilyKnowledge: Knows, SigEq, Residual, not_knows_iff_witness.
- to `DER-167` (derives; DERIVED): The finite computation instantiates 10 statements of this module at a stated bound and extends none of them beyond it.
- to `OWE-19` (motivates_bridge; OWED): The class count under a promise is read through the information of a family on the range carried in the family-knowledge module.

## §5. Source Provenance and Differences from the Source

Recorded in the node: a core-only reconstruction, with no import, of 19L57G1 at revision `217130a` (`217130a61a1c591d42f746f7508ffa27b6f7b03b` in the module header), `research/actor_institution/lean/ResearchActorInstitution/{Institution,Chain,Policy}.lean` and `research/institution_forces/lean/ResearchInstitutionForces/Ballot.lean`. Consulted source, also at 19L57G1 revision `217130a61a1c591d42f746f7508ffa27b6f7b03b` (the single revision named in the module header): `research/two_theorems/lean/ResearchTwoTheorems/Institution.lean`, declarations `Knows`, `information`, `knows_iff_determined`, `information_lt_of_not_knows`, `information_append_of_knows`, `knows_mono`, `knows_comp`, `known_extension_inert`, on which the four files above build. It is listed in the module header of `lean4/WitnessedDifference/FamilyKnowledge.lean`; the DAG statement does not list it. These are the declarations consulted, not a list of what is carried: `known_extension_inert` is carried only as the case `M = [q]` of `aggregates_inert_knows`.

Differences from the source, as recorded: derivation scripts rewritten from the statements (statements, tables and decided fixtures follow the source closely; the header estimates that about a quarter of code lines coincide with a source line); `Knows` is defined by determination and linked to factoring, where the source defines it by factoring; `information` uses a local deduplication count in place of the sealed `classCount`; `aggregate_hides_exceeding` states equal partitions, not equal sealed presentations; residuals are a relation; `information_without_determination` states `= 2` where the source states `2 ≤`.

New here with no source counterpart: the information section, `knows_iff_factorsOn`, `knows_iff_classRep`, `exceeds_member_count`, `exceeds_minimum`, `same_partition_knows`, `exceeds_pair`, and the fixtures of step 7. Dropped source stepping stones: `exceeds_two_members`, `known_extension_inert`, `mem_ballots`.

The edges from DER-43, DER-24 and DER-34 record a shared reading; there is no Lean import.

## §6. Limits and What Is Not Claimed

- Nothing is claimed off the list `D`.
- `information` is a class count. The only bound stated is `information D Q ≤ |D|`. No entropy, bit count or rate is stated.
- The minimum of item 4 is over the two stated cost measures only. The source remark that the witness "admits no cheaper resolution" is not carried, and no minimum over value counts or class counts is claimed.
- `injective_ballot_keeps` is one decided instance on four points; no general theorem about injective ballot maps is stated.
- OPEN/OWED, as recorded: no bound on information beyond `|D|`; no link to the Regime4 class-count lemmas of `MinimalSeparation`; the root-library `FactorsOn` is not identified with the local one; the `Chain.lean` and `Policy.lean` results other than `information_without_determination` and `residual_answerable` are not carried.
- Not claimed: any statement about real institutions, voting or collective judgement.

## §7. Discrepancies between the DAG Text and the Lean

One provenance point, not a contradiction in the mathematics. The DAG statement lists four source files; the Lean module header lists a fifth consulted source, `research/two_theorems/lean/ResearchTwoTheorems/Institution.lean` at the same revision `217130a61a1c591d42f746f7508ffa27b6f7b03b` (§5). Every theorem name in the DAG statement is declared in the Lean file and the statements read for this paper agree with the DAG wording.
