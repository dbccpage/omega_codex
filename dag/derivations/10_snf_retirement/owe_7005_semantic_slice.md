# OWE-7005: Semantic 6NF projection/join slice

**Statement**: For a finite heading with at least two attributes, semantic 6NF is equivalent to failure of the JD formed by all maximal proper projections. Semantic 6NF means that no proper covering decomposition of at least two parts is lossless on every legal relation body. The module also proves that this is equivalent to every satisfied covering JD having a full-heading component.

**Holds On (Terms)**: A fixed heading `Fin n`; column types `Value : Fin n → Type u`; rows with one value of the corresponding type per attribute; set-valued relation bodies; an explicit predicate `legal` selecting the permitted bodies; and finite families of component predicates on the heading. Covers means every attribute occurs in some component. Proper means each component omits an attribute. The maximal-family reduction requires `2 ≤ n`. No finiteness of the value domains, stored row lists, FD theory, decidable membership or candidate-key algorithm is supplied by this proof.

**Discharges / Extends**: Supplies the semantic foundation for `6nf.trivial_jd_characterization` and the structural reduction used in `check_6nf_with_theory`. It does not discharge the full OWE-7005 intake obligation or establish Rust correspondence. The source contract remains unchanged, the six certification policies remain blocked, and all other proof obligations remain open.

**Counterexamples / Excluded Scope**: countermodel: On a two-column Boolean heading, the singleton body {00} satisfies the unary project/join dependency, while the legal body {00,11} reconstructs the additional rows 01 and 10 from those projections. obstructs: Inferring relvar-level JD satisfaction from one stored body. countermodel: On a singleton heading, the maximal proper family omits its only attribute and therefore fails Covers, as singleton_maximal_not_cover proves. obstructs: Dropping the two-attribute term from the maximal-family reduction. A supplied FD-only theory still needs a sound and complete connection between its models and the implemented chase, including the partial-theory, budget and one-attribute branches. Those are subsequent proof slices.

**Lean / Rust / Receipt Pointers**: [SixNf.lean](../../../atlas/ANA-005-SMPLX/000_normal_forms/lean4/SnfRetirement/SixNf.lean), [the source contract](../../../omega_engine_normal_forms/nf.classical.6nf.yaml), [the repaired checker](../../../code/rust/checks/normal_forms/domain/relational.rs), and [the performed check](sixnf_semantic_slice_receipt.json).

countermodel: The body {00} reconstructs from its unary projections, but the legal body {00,11} has spurious reconstructions 01 and 10.
obstructs: Treating one stored body as a decision about every legal body.

## The semantic step

Projects is existential projection membership: an actual body row agrees with
the candidate on the selected component. Reconstruct requires membership in
every projection. A body row always reconstructs. Holds supplies the reverse
inclusion for every legal body; holds_iff_lossless proves the resulting equality.

For each proper component choose an omitted attribute. Its projection is
weaker than the projection omitting only that attribute. Thus a candidate
reconstructing from all maximal proper projections reconstructs from every
component of the original family. This proves maximal_reconstruction_refines
and maximal_holds_of_proper_holds. For n at least two, the maximal family is
itself proper and covering, giving sixNF_iff_not_maximal_holds.

The older atlas packet at 6db9c8d5af41cbf28fe57c4b98f54b9e36064d9b names
OWE-7005 and the intake term snf_retirement_intake_2026_11_17. It warns that
the obligation has no discharge and that an old Rust path is missing. The
current contract has the same obligation and terms. Historical intake ledgers
and receipts are preserved; this dossier records the newer scoped result.

## Verification and remaining work

Run `lake build +SnfRetirement.SixNf` from the repository root. The existing
SnfRetirement library includes the new module. Ten named theorem reports were
checked against the standard foundational set {propext, Quot.sound,
Classical.choice}; none reports sorryAx or a custom axiom. The receipt binds the
source, target registration and toolchain to the captured successful build.

The semantic characterization uses all three standard dependencies. The maximal
reduction reports propext and Quot.sound. Projection inclusion and maximal-join
refinement report no axioms. This check does not run or certify the Rust chase.
