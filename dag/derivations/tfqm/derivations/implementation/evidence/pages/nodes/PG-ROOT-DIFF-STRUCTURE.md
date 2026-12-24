# PG-ROOT-DIFF-STRUCTURE

Stage: [PREGENESIS](../stages/PREGENESIS.md). Status: `ADMITTED_PRIMITIVE`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Admitted root of the programme: Real_0 = PrimitiveDifference ⊔ Structure, a typed coproduct of two independently posited channels. As a type construction (arbitrary payload types, same two-constructor shape as OntologyBasic.Real0) the coproduct is a categorical coproduct that singles out no map between the channels and supplies no element of either; the existence of a map out of it that is the identity on one channel holds exactly when that channel is nonempty or the other is empty, so for inhabited channels (as the real record types are) bare function-existence is not a no-reduction theorem. \[The clauses 'carrier-Structure precedes a primitive difference', 'residual-Structure (Q^1 = C^1/im d0) is what the difference produces' and 'the ladder is a definability order and mints no authority' are not addressed.\]

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 19
- distinct cited Lean declarations covered by a current replay receipt: 18
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test)

## Flags

- `receipt_names_uncited_module`: a replay receipt names this node for lean4/RootDiffStructure.lean, but the node's lean, rust and source fields do not cite it. A replay receipt names this node for a Lean module that the node does not cite itself (a citation gap; the module is counted as evidence).

## Imported structure

- Structure carrier (assumption: declared, not derived)
- Primitive difference delta_0 (assumption: admitted primitive)

## Bottleneck

Admitted, not derived. Only coproduct neutrality for abstract payload types is kernel-checked; 'no reduction of either channel to the other' has no non-trivial formalisation here and the precedence/definability clauses are untouched. Two sources mark the lineage withdrawn (ENC-1138); no derivation from the literal inscription (PG-INERT-DIAMOND).

## Source status

DEFINITION (boundary ledger C1); DEFINED (ENC-1138); GTLA rule 2 'admitted root' The legacy GTLA rubric is unavailable in this checkout; its historical path is marked external and supplies no local file evidence.

## Review

- PFP review: [dag/derivations/evidence/results/PG-ROOT-DIFF-STRUCTURE/reviews/20261021_batch01b_audit/delivery_review_result.json](../../../../../../dag/derivations/evidence/results/PG-ROOT-DIFF-STRUCTURE/reviews/20261021_batch01b_audit/delivery_review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `statement_narrowed`; prior status `ADMITTED_PRIMITIVE`; qualifies for E4: yes.
  - narrowest claim: The typed coproduct of two payload types (same two-constructor shape as OntologyBasic.Real0) is a categorical coproduct that supplies no map between the channels and no element of either channel: a map out of it that is the identity on one channel exists exactly when that channel is nonempty or the other is empty (so bare existence of such a map is not a reduction theorem for inhabited channels), and the two nonemptiness conditions are independent of the construction and of each other.
  - does not support: Anything about the actual OntologyBasic.Real0 beyond its constructor shape (the file is not imported; its payloads are universe-polymorphic record types). The real Real0 has the record TYPES PrimitiveDifference and Structure as channels; both are inhabited, so by retracts_to_pd_iff and retracts_to_s_iff retractions in both directions exist for it: the emptiness cases of this file are not instances of the real node, and nothing here says either channel is irreducible to the other. That either channel exists, is real or has an origin (admitted posits, ENC-1138 lineage withdrawn); the passage from the literal inscription (PG-INERT-DIAMOND, route marked GAP_NO_DERIVATION); the clauses "carrier-Structure precedes a primitive difference", "residual-Structure Q^1 = C^1/im d0 is what the difference produces" and "the ladder is a definability order"; any physical or interpretive reading.
  - next test: Formalise the clause "carrier-Structure precedes a primitive difference": define precedence as the statement that a PrimitiveDifference record can be built with no Structure value in scope (Source := PUnit) and a Structure record with no PrimitiveDifference, then decide whether Source must equal Structure.Carrier for the node text to be meant, by a finite model or a counterexample.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.pg_root_coproduct_inert_diamond_and_six_operation_separation` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.pg_root_coproduct_inert_diamond_and_six_operation_separation` |

- counts toward the grade: yes

### Lean: `fm/lean/Math/QuantumInfo/FiniteDensity.lean`

- file: [fm/lean/Math/QuantumInfo/FiniteDensity.lean](../../../../../../../../fm/lean/Math/QuantumInfo/FiniteDensity.lean)
- sha256 (`bytes`): `e62172019a4407f5101e62681d2139ff9fa2a7201e4424ad8b0a6143f5eae763`
- cited in: record TFQ-0086 (shared)
- replay: `none`
- check: `cd lean4 && lake build FiniteDensity`
- counts toward the grade: no

### Lean: `lean4/Imported/OntologyBoundary/OntologyBasic.lean`

- file: [lean4/Imported/OntologyBoundary/OntologyBasic.lean](../../../../../../lean4/Imported/OntologyBoundary/OntologyBasic.lean)
- sha256 (`bytes`): `650f6c5ba42f644345fb97863e49f4f81326103c739dea947254d767bf5a28b6`
- cited in: node.lean
- replay: `none`
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/OntologyBoundary/OntologyBasic.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `Real0` | yes | yes | yes | - | `#print axioms Real0` |

- counts toward the grade: yes

### Lean: `lean4/RootDiffStructure.lean`

- file: [lean4/RootDiffStructure.lean](../../../../../../lean4/RootDiffStructure.lean)
- sha256 (`bytes`): `ce8199c0bf04911639fbe7cd7fe1d7bc619e30b16fe11ecb88dbb1220beb855a`
- cited in: receipt dag/derivations/evidence/lean_receipts/pfp_batch01_lean_replay.json (RootDiffStructure)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/pfp_batch01_lean_replay.json](../../../../../../evidence/lean_receipts/pfp_batch01_lean_replay.json) (module `RootDiffStructure`): recorded sha256 `ce8199c0bf04911639fbe7cd7fe1d7bc619e30b16fe11ecb88dbb1220beb855a` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build RootDiffStructure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `RootDiffStructure.card_maps_out` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms RootDiffStructure.card_maps_out` |
| `RootDiffStructure.card_maps_out_pow` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms RootDiffStructure.card_maps_out_pow` |
| `RootDiffStructure.card_real0` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms RootDiffStructure.card_real0` |
| `RootDiffStructure.exhaustive` | yes | yes | yes | none | `#print axioms RootDiffStructure.exhaustive` |
| `RootDiffStructure.no_identification` | yes | yes | yes | none | `#print axioms RootDiffStructure.no_identification` |
| `RootDiffStructure.no_reduction_to_pd` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms RootDiffStructure.no_reduction_to_pd` |
| `RootDiffStructure.no_reduction_to_s` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms RootDiffStructure.no_reduction_to_s` |
| `RootDiffStructure.nonempty_real0_iff` | yes | yes | yes | Classical.choice | `#print axioms RootDiffStructure.nonempty_real0_iff` |
| `RootDiffStructure.pd_injective` | yes | yes | yes | none | `#print axioms RootDiffStructure.pd_injective` |
| `RootDiffStructure.pd_ne_st` | yes | yes | yes | none | `#print axioms RootDiffStructure.pd_ne_st` |
| `RootDiffStructure.posits_independent` | yes | yes | yes | none | `#print axioms RootDiffStructure.posits_independent` |
| `RootDiffStructure.real0_empty_of_both_empty` | yes | yes | yes | none | `#print axioms RootDiffStructure.real0_empty_of_both_empty` |
| `RootDiffStructure.retractions_both_ways_of_nonempty` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms RootDiffStructure.retractions_both_ways_of_nonempty` |
| `RootDiffStructure.retracts_to_pd_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms RootDiffStructure.retracts_to_pd_iff` |
| `RootDiffStructure.retracts_to_s_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms RootDiffStructure.retracts_to_s_iff` |
| `RootDiffStructure.st_injective` | yes | yes | yes | none | `#print axioms RootDiffStructure.st_injective` |
| `RootDiffStructure.universal` | yes | yes | yes | Quot.sound | `#print axioms RootDiffStructure.universal` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/01_pregenesis/tfq_0001_gap_between_and_difference_joined_with_structure.md`

- file: [dag/derivations/01_pregenesis/tfq_0001_gap_between_and_difference_joined_with_structure.md](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/01_pregenesis/tfq_0001_gap_between_and_difference_joined_with_structure.md)
- sha256 (`lf-normalised`): `d98bf849b1d5e5f015038ea9fc06e3d95af7a5211ded9ba01fe1d2820d291cf2`
- generated view: listed, not counted
- cited in: record TFQ-0001
- counts toward the grade: no

### Documents and data: `dag/derivations/01_pregenesis/tfq_0392_inscription_to_coproduct_gap.md`

- file: [dag/derivations/01_pregenesis/tfq_0392_inscription_to_coproduct_gap.md](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/01_pregenesis/tfq_0392_inscription_to_coproduct_gap.md)
- sha256 (`lf-normalised`): `1b4080d8f1108f4cab9d14291d99b525ff191eb2b6175e57347ff047614f0039`
- generated view: listed, not counted
- cited in: record TFQ-0392 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/01_pregenesis/tfq_0393_admitted_root_coproduct.md`

- file: [dag/derivations/01_pregenesis/tfq_0393_admitted_root_coproduct.md](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/01_pregenesis/tfq_0393_admitted_root_coproduct.md)
- sha256 (`lf-normalised`): `e54a55fecb22bbba4d512a6661e57f138ace16fc5230a1ad1fe61c29612c8faf`
- generated view: listed, not counted
- cited in: record TFQ-0393
- counts toward the grade: no

### Documents and data: `dag/derivations/19_finite_qg/tfq_0086_fq_gap_continuum_hilbert_lift_stays_unpaid_no_continuum_hilbert_space_is_admitted_at_the_root.md`

- file: [dag/derivations/19_finite_qg/tfq_0086_fq_gap_continuum_hilbert_lift_stays_unpaid_no_continuum_hilbert_space_is_admitted_at_the_root.md](../../../../../../dag/derivations/19_finite_qg/tfq_0086_fq_gap_continuum_hilbert_lift_stays_unpaid_no_continuum_hilbert_space_is_admitted_at_the_root.md)
- sha256 (`lf-normalised`): `292c28b8ae8efb19762ef5a7895759d40615d9dd3ee0d41a89d7ee056d5260de`
- generated view: listed, not counted
- cited in: record TFQ-0086 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/19_finite_qg/tfq_0087_relational_difference_is_a_finite_carrier_smooth_spacetime_and_the_einstein_equation.md`

- file: [dag/derivations/19_finite_qg/tfq_0087_relational_difference_is_a_finite_carrier_smooth_spacetime_and_the_einstein_equation.md](../../../../../../dag/derivations/19_finite_qg/tfq_0087_relational_difference_is_a_finite_carrier_smooth_spacetime_and_the_einstein_equation.md)
- sha256 (`lf-normalised`): `73587b1e532a7a705ba6b2f531ed85660e6cadc408f881ff970887f878540195`
- generated view: listed, not counted
- cited in: record TFQ-0087
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:0587b19021255ec2f3274cbc1fb9b1be46f6212601f36c5913468668cab9bab1:1-45`
- `external:sha256:273fb96233ba30a85e30a4045bee2e4a1750a78880e5e26a58cd80c6da7e4a80::PrimitiveDifference`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche11_admitted_primitives_definitions_and_imported_assumptions_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche16_master_177_node_172_route_dag_completeness_and_operad_audit_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche5_full_dag_177_node_coverage_witness`
- `external:sha256:e6ea3ff314ed30f8cf8330f499f7152d6f45ccb334d260f549f8650572f8d1c1:16`
- `external:unavailable:.claude/rules/authority/rl_gtla_rules_rubric.md:24-31`

## Absences recorded by the TFQ records

- TFQ-0392 lean4: missing declaration obligation: no arrow in pregenesis_to_minimal_symbol_systems/lean4/Paper.lean from a literal inscription to a coproduct root
- TFQ-0392 python: missing obligation: a negative check that no function in pregenesis_to_minimal_symbol_systems/code/preservation.py sends literal <> to a two-channel coproduct
- TFQ-0392 rust: missing obligation: a refused conversion in wire_primitives from the inscription token to a Difference-Structure value
- TFQ-0393 lean4: missing declaration obligation: a coproduct Real_0 distinct from HasRawDistinction in B001_raw_distinction.lean
- TFQ-0393 lean4: no local lean twin located for external:sha256:2e264c28e45671b646ce8e6ad290f689f7fb8ecf3625b109b9e97df3a74ee073
- TFQ-0393 python: missing obligation: a two-summand carrier in the S000 python package that is not constructed from preservation.py token data
- TFQ-0393 rust: missing obligation: a coproduct struct whose constructors are independent of the inscription token in wire_primitives

## Routes

Incoming (1):

- `PG-R-GAP-DIAMOND-TO-ROOT` `GAP_NO_DERIVATION`: [PG-INERT-DIAMOND](PG-INERT-DIAMOND.md) (DEFINITION)

Outgoing (4):

- `PG-R-ROOT-TO-ADMISSION-FLOOR` `CONDITIONAL_ON_IMPORT`: [PG-ADMISSION-FLOOR](PG-ADMISSION-FLOOR.md) (PROVED_LEAN)
- `SCI-R-DYN-CLASSICAL-HAMILTON-NOETHER` `DERIVED_PROSE`: [DYN-CLASSICAL-HAMILTON-NOETHER](DYN-CLASSICAL-HAMILTON-NOETHER.md) (CONDITIONAL)
- `UDG-R-TFQ-0088` `RECORD_PARENT`: [TFQ-0088](TFQ-0088.md) (SOURCE_RECORD)
- `X-R-ROOT-TO-PRIMDIFF-KERNEL` `CONDITIONAL_ON_IMPORT`: [FQ-PRIMDIFF-QUOTIENT-KERNEL](FQ-PRIMDIFF-QUOTIENT-KERNEL.md) (PROVED_LEAN)
