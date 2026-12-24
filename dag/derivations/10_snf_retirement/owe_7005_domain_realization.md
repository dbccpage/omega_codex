# OWE-7005: Finite countermodels and column-domain terms

**Statement**: A finite symbolic countermodel to the maximal-proper JD establishes semantic 6NF over fixed column domains when each symbolic column alphabet encodes injectively into its target domain. The transport preserves and reflects FDs, preserves reconstruction, and preserves the candidate row's absence. Conversely, subsingleton column domains force the maximal-proper JD, so the two-column Unit model is not in semantic 6NF even with no FDs.

**Holds On (Terms)**: The heading is Fin n with 2 <= n; each column's symbolic alphabet is Fin (size a); rows is a finite list of typed symbolic rows satisfying every FD in the supplied finite list; a supplied symbolic row reconstructs from all maximal proper projections but is absent from rows; and encode maps each whole symbolic column alphabet injectively into the fixed target type Value a. The target legal predicate finiteFDModels selects precisely the set-valued finite bodies satisfying those FDs. Ordering and duplicate rows in a supporting list do not affect its body. No infinite-domain requirement is imposed.

**Discharges / Extends**: Extends the [semantic foundation](owe_7005_semantic_slice.md) with the finite-countermodel interpretation step for 6nf.trivial_jd_characterization. It does not prove that the executable chase supplies the symbolic premises, establish either full verdict correspondence, or discharge OWE-7005. The original proof, historical receipts, DAG obligation status, and all six blocked certification policies remain unchanged; the other proof obligations remain open.

**Counterexamples / Excluded Scope**: countermodel: With two Unit columns and no FDs, all bodies reconstruct from their unary projections, including under the finite-body restriction, and semantic SixNF is false. obstructs: Identifying a symbolic FD-only non-implication verdict with semantic 6NF over arbitrary fixed column domains. no_faithful_binary_unit proves that a two-symbol alphabet cannot meet the encoding term for Unit. Chase saturation, symbol bounds, representation refinement, the positive implication branch, partial theories, budgets, and headings with fewer than two attributes remain outside this slice.

**Lean / Rust / Receipt Pointers**: [SixNfDomains.lean](../../../atlas/ANA-005-SMPLX/000_normal_forms/lean4/SnfRetirement/SixNfDomains.lean), [the semantic dependency](../../../atlas/ANA-005-SMPLX/000_normal_forms/lean4/SnfRetirement/SixNf.lean), [the source contract](../../../omega_engine_normal_forms/nf.classical.6nf.yaml), [the checker](../../../code/rust/checks/normal_forms/domain/relational.rs), and [the source-bound build receipt](sixnf_domain_realization_receipt.json).

countermodel: Two Unit columns have at most one possible row; their maximal proper projections are lossless for every body, including every finite body satisfying the empty FD list.
obstructs: Dropping the domain encoding terms when transporting a symbolic countermodel into fixed column domains. The finite-body restriction alone does not resolve this mismatch.

## Exact result and its terms

`sixNF_of_faithful_finite_countermodel` concludes
`SixNF (finiteFDModels fds : Relation n Value -> Prop)`. Its premises are a
heading with at least two attributes, a finite symbolic body satisfying the
declared FDs, a missing row reconstructed by the maximal-proper family, and a
faithful column encoding. `Faithful` means injective on each supplied alphabet,
including symbols outside the body if the supplied alphabet contains them.
An encoding need not be onto its target domain. The target model class can
therefore contain additional finite bodies beyond this countermodel's image.

`modelsFD_image_iff` proves preservation and reflection of each FD by reasoning
about pairs of body rows and agreement on the FD's left and right components.
`reconstruct_image` maps each projection witness forward. `not_mem_image`
uses injectivity to prevent a missing symbolic row from collapsing onto a
stored row. `image_finite_models` puts the image body in the stated legal
class. Together these give a counterexample to `Holds` for the maximal-proper
JD; the earlier maximal-family equivalence then gives the conclusion.

The Unit boundary is separate from that conditional result.
`maximal_holds_of_subsingleton` proves the JD for any legal-body predicate on
subsingleton columns when the heading is nonempty. For at least two attributes,
`not_sixNF_of_subsingleton` derives failure of semantic 6NF. The two concrete
Unit theorems cover both unrestricted bodies and `finiteFDModels []`.
`body_models_empty_fds` also shows that the latter class contains every supplied
finite body; the boundary does not depend on an empty legal class.

## Source and unresolved bridge

This slice follows the nonblocking domain issue in the review of
[PR #702](https://github.com/dbccpage/omega_codex/pull/702), whose reviewed head
was c77ae38cf227d77612ed2d307c84da52430f893b and merge/base revision was
7829ec78d4c2143846bb35abf4b0f302ae9f5496. No repair to that proof is needed.
The starting atlas packet for OWE-7005 used the cached snapshot
1b60ae0bb31f75e0cf5cb8b41fe3ea8dccbfe039 and a 2,500 estimated-token budget.
Its intake term is snf_retirement_intake_2026_11_17; the warnings leave the
obligation without a discharge. The semantic dependency was checked against
the reviewed head and is unchanged. Historical intake and evidence stay frozen.

The review's empty-FD Rust verdict was a source-level deduction. This slice
does not claim a new Rust execution or change the checker's domain policy.
For the finite-countermodel direction, a later executable proof must establish
that a completed non-implication chase produces a finite FD model, a
reconstructed distinguished tuple absent from that model, and a finite
per-column alphabet that the chosen target domains can encode faithfully.
It must connect Rust attribute names, maps and symbols to the typed heading
and FD semantics here. The alphabet bound and each chase invariant remain
unproved. The opposite implication direction and the complete FD-only theory
terms also require proof. Budget exhaustion, partial theories, and the zero-
and one-attribute branches need their own stated results.

## Performed verification

`lake build +SnfRetirement.SixNfDomains` completed successfully using the pinned
Lean 4.33.0 toolchain and the existing incremental cache. The log records
`Built` for this module and `Replayed` for its semantic dependency. All twelve
new named theorem reports were matched to their source declarations. Their
reported dependencies are subsets of {propext, Quot.sound}; none reports
Classical.choice, sorryAx, or a custom axiom. The main transport theorem reports
propext and Quot.sound. The receipt retains the original log bytes and binds
the module, direct semantic dependency, Lake registration, and toolchain.
This scoped check is not a workspace build, CI result, or certification.
