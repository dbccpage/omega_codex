# DER-9121 — LGGR Volume I E17: carrier-kernel quotient

E17: equality of two supplied carrier values is exactly the carrier-kernel zero relation and exactly equality of their quotient classes. The source carrierKernelPD, induced evaluator, two source proof texts and both published root/compatibility declarations are preserved unchanged. Existing Omega classOf_eq_iff_zeroRel, unary factor/uniqueness and quotient-subsingleton results support actual mutually inverse source/Omega quotient maps, faithful realized carrier keys and induced Boolean readout factors. Empty carriers have no quotient elements; a constant carrier has a subsingleton quotient, without assuming its codomain is realized or the projection is surjective. Twenty-six active declarations: thirteen axiom-free, eight with Quot.sound only and five with propext plus Quot.sound. Rust and actual Lean compare all 499 projections for domain/codomain sizes 0..4, 6,694 ordered pairs and 6,559 Boolean evaluators. Rust additionally checks three eight-point boundary maps and 768 evaluators. The exact legacy Python fixture is retained in Rust; noncolliding pairs, malformed maps, invalid classes and non-Boolean tables are refused. The alias E17_carrier_cannot_separate_witness denotes only the collision relation; verdict impossibility belongs to I1. No semantic witness classifier, evaluator adequacy or complete publication migration is inferred. Published papers remain unchanged and LGGR deletion remains disabled.

## Exact source and destination

E17 belongs on Omega rung R2, with DER-05’s zero-equivalence and quotient machinery. Its carrier equality is not specific to local/global evaluation. The import retains the exact source declarations and supplies the named adapter and evidence missing from the earlier comparison. The Rust module remains in the LGGR information fixture family; the mathematical DAG placement is R2.

| Source item | Retained content | Treatment |
|---|---|---|
| carrierKernelPD | Projection equality as a PrimitiveDifference, with its three relation laws | Exact source definition |
| carrierKernelPD_zeroRel | Zero relation iff equal projection values | Exact source proof text |
| inducedEvaluator; CarrierBounded | Composition with a Boolean readout; existential boundedness definition | Exact source definitions |
| kernel_constancy | Equal carrier values give equal induced verdicts | Exact source proof text |
| E17_carrier_collision_induces_zero_relation | Published relation statement | Exact source root |
| E17_carrier_cannot_separate_witness | Backward-compatible relation alias | Exact source alias |

All four retained source/root proof texts are axiom-free, including in the historical replay. The full active module has 26 declarations: 13 axiom-free, eight using Quot.sound only, five using propext plus Quot.sound. Their quantifiers over supplied types/projections are retained; the numerical checks below are finite instances.

The alias does not assert witness detection or verdict impossibility. The latter is I1. The full archived 21_carrier_kernel_quotient.lean remains intact; its remaining I1–I7 claims, including the source choice-based boundedness converse, are not asserted as completed by this E17 import.

## Actual quotient construction

Remote main 0fe1da579f0bb67baf650fe6ee79447f995c61bc supplies classOf_eq_iff_zeroRel, unaryFactor, unaryFactor_unique and quotient_subsingleton_iff. The source primitive-difference declarations retained by E4 are connected to an explicit Omega Kernel with the same carrier-equality relation. Quotient lifts in both directions have computation and inverse laws. Source class equality is derived through the existing Omega theorem and those maps.

Source/Omega quotient keys return the actual carrier value. They commute under transport; the source key is injective and every key value it returns is realized. This does not assume every codomain value is realized or that the projection is surjective. Boolean evaluator factors compute on representatives, commute under transport, agree with reading the quotient key, and are unique. The empty-source and empty-target quotient statements forbid a fabricated quotient element; the generic subsingleton criterion covers singleton and constant carriers.

## Executable correspondence

The 13,752-row fixture contains 499 projection rows, 6,694 ordered pair rows and 6,559 evaluator rows. It includes every map Fin n to Fin m for n,m=0..4 and every Boolean evaluator on Fin m. There are five empty-domain projections (including Empty to Empty) and ten singleton-domain projections. Target enumeration is reversed deliberately; forward/backward class maps and both round trips are checked.

Actual Lean executes both quotient maps, both quotient keys and both readout factors. It decides actual quotient equality using proof-backed decisions from key injectivity and inverse laws. The comparison is therefore not limited to an independent table of canonical labels. Rust reuses the existing finite kernel, relation and unary-factor code while independently enumerating projections and readouts. Three additional eight-point Rust maps exercise the 64th relation bit and unused codomain values with 768 evaluator tables; these boundary checks are not part of the 0..4 Lean comparison.

The [legacy checker reference](der_9121/evidence/legacy_checker_reference.json) preserves the exact historical Python function and two-state test as text and pinned source hashes; no Python file is imported or executed. That test only checked agreement under a collapsed carrier. The Rust replacement also refuses noncolliding pairs, even when a constant evaluator happens to agree. It rejects out-of-range images, noncanonical class labels, invalid point indices, malformed evaluator lengths and non-Boolean values.

Thirty-two corrupted tables test map identity/image, class counts, both class-label orders, both keys, both quotient maps/inverses, empty and singleton cases, every pair field, both evaluator/factor orders, guarded agreement and coverage. Twenty-eight false theorem variants cover all 26 active declarations, the necessity of the root collision hypothesis, and the distinction between realized quotient keys and the whole codomain.

## Evidence

- [Lean](../../../lean4/WitnessedDifference/LggrICarrierKernel.lean), [receipt](der_9121/evidence/lean.json), [types and axioms](der_9121/evidence/theorem_types.txt).
- [Source custody](der_9121/evidence/source_custody.json), [historical replay](../../../lean4/DerivationSources/N09Information/Der9121/Evidence/LegacyProofAudit.lean), [historical log](der_9121/evidence/legacy_proof_audit.txt), [legacy checker reference](der_9121/evidence/legacy_checker_reference.json).
- [Rust](../../../code/rust/math/information_theory/information/lggr_carrier_kernel.rs), [mutation/custody checks](../../../code/rust/checks/checks_g09/tests/test_lggr_carrier_kernel.rs), [comparison](der_9121/evidence/comparison.tsv), [Lean oracle](../../../lean4/DerivationSources/N09Information/Der9121/Evidence/E17Oracle.lean).
- [Numerical execution](der_9121/evidence/numerical_execution.json), [validation](der_9121/evidence/validation.json), [author review](der_9121/evidence/author_review.md), [gated execution](../integration/verification/evidence/gated_execution_receipts/test_lggr_carrier_kernel.json).
- [Atlas](../../../atlas/documentation/claims_and_dag/atlas.md), [ledger](../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9121), [DAG](../../derivation_dag.json), [spine](../../codex_spine.json).

Parent E16 PR #154 is at ebe4d9d5aab1e299f72753921dfb80a0da710e3d. Remote branch verification is separate from main integration. Published paper bytes and historical receipts remain unchanged; LGGR deletion remains disabled.
