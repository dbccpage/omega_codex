# Proposal-weighted composition recovered from existing finite sums

P5 is an application of DER-344 finite-sum algebra and DER-9101 independent-corpus composition. This package adds no derivation node or edge. All six original Lean files already exist in the archive byte-identically; the published paper and source remain unchanged.

## Exact statements and reuse

- **Original row/list statement:** `recover_P5_source` has the complete published integer signature, including arbitrary integer evaluators and three separate on-member factorization hypotheses. The row corpus is built from its segment lists; repeated rows and entries retain multiplicity. Empty rows and lists are allowed. The original P5 theorem is not invoked. Its definitions and the published list congruence helper are reused; DER-344 supplies the product-of-sums proof after explicit sum, flatten and Cartesian representation translations.
- **Independent corpus counterpart:** `recover_P5_independent_corpus` applies the existing C1 theorem with each weight set to proposal times action. It retains a supplied G1 split/concatenation equivalence and independently supplied exhaustive duplicate-free corpora. G2 action multiplication, G3 Boolean evaluator conjunction and G4 proposal multiplication remain separate premises. This counterpart uses Boolean evaluators and is not a claim that the original arbitrary-integer row statement already proved G1.

The seven declarations in [ProposalRecovery.lean](../../../../lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean) compile against the actual source types. Two are axiom-free, four use only propext, and the independent-corpus theorem uses propext and Quot.sound. Classical.choice and sorryAx are rejected by the executable test. Lean core, integer algebra, finite lists, the supplied path types/corpora and G1/G2/G3/G4 remain explicit admissions; this adapter does not derive them from a primitive cut.

## Execution and controls

[The Rust test](../../../../code/rust/checks/checks_g09/tests/test_lggr_proposal_recovery.rs) compiles the six unchanged originals and the recovery, checks actual axiom output, runs [the Lean oracle](../../../../lean4/DerivationSources/09_information/lggr_proposal_recovery/Oracle.lean), and compares every ordered result with independent Rust loops. Its literal input hashes cover proofs, oracle, canonical modules, toolchain, original source closure and the existing P3 weight implementation/test.

The comparison covers 4,374 row cases (six shapes, including empty and repeated entries, times 729 coefficient assignments) and 1,296 independent-corpus cases (six global paths over two heterogeneous boundaries, 16 evaluator masks, 81 weight assignments). Negative and zero integers exercise the exact source algebra; these are not nonnegative Gibbs weights. Omitting proposal, action or evaluator changes 1,232, 1,224 and 2,016 row results respectively; repeated rows change 256 results. Seven premise/conclusion mutations must be rejected by actual Lean with substantive diagnostics, not missing imports or syntax errors.

[Recovery metadata](recovery.json), [actual proof output](execution/proof.txt), [first replay](execution/first-replay.txt) and [control diagnostics](execution/controls.json) bind the source and evidence. Reuse the existing P3 action/proposal/hybrid mode and boundary-composition tests; no duplicate production engine is introduced.

## Remaining boundary

The real exponential specialization, analytic identities, physical interpretation, operational completeness of supplied corpora and empirical adequacy remain separate obligations. Existing P3 floating-point comparisons establish runtime compatibility only. This package certifies no LGGR deletion or retirement.

The standard replay at d06b8f300cb4f5ecb3d77452599630a880ee8ab5 passed with one test and no skips: [execution receipt](../../integration/verification/evidence/gated_execution_receipts/test_lggr_proposal_recovery.json). The existing full P3 test target also passed all twelve tests, including its weight modes and 48 two-boundary composition cases. Required workspace build and Fisher test compilation passed.

[Final validation](execution/validation.json) records the generated audit/catalog, all 42 focused regressions, DAG validation and Atlas validation. The DAG has the same node IDs and edges as main; only DER-344/DER-9101 artifact references change. The full Rust workspace test suite and unrelated product gates were not run.
