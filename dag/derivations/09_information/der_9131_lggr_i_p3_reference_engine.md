# DER-9131: LGGR I P3 reference engine

P3 is an implementation fact: the reference engine implements states, paths, boundaries, defects, metrics, weights and observed degeneracy warnings. This slice supplies a typed Rust implementation of the complete declared API, while preserving the original published Python and paper. It adds no new general Lean theorem.

## Source correspondence

[API inventory](lggr_i_p3_reference_engine/api_inventory.json) records every one of the 139 declarations, fields, defaults, constants and aliases, and classifies all 130 source test functions. [Host adaptations](lggr_i_p3_reference_engine/host_adaptations.md) state the exact Rust domains, defaults, error/warning representations, metadata and array limits. [Custody](lggr_i_p3_reference_engine/source_custody.json) binds 45 source/input files. The engine, seven source test files, claim ledger, Lean claim map and published TeX/PDF all match the pinned LGGR bytes. Original-source execution passed 94 tests with three figure-generation cases deliberately left to the already preserved P2 producer scope.

The port covers both directions of declared G1, inferred observed rectangles, metadata-sensitive pair identity, repeated trace occurrences, strict binary input and all five-slot defect dispatch branches, complete metric validation, all weight modes and aliases, callback order, overflow/zero coefficients, detector order and actual-cut warnings. Existing F3 activation, F4 PoE and F5 binary expert helpers are reused unchanged. The source's limitations are retained explicitly, including the weaker identity-only validator and caller-supplied tolerance behavior.

## Verification and proof reuse

Twelve P3 Rust tests compare 4,680 ordered Boolean samples, 1,377 boundary cases, 657 detector cases, 480 kernel/residual pairs and 754 report-feasibility cases to the captured original. Forty-eight two-boundary composition cases check the actual API and reject missing paths. Malformed scalar/report controls, 45 source tamper controls and missing/duplicate/altered Lean rows fail as intended. Counts and categorical outputs are exact; sampled metric and weight floats had zero bit differences on this host, under the declared portable 32-epsilon comparison bound.

[Proof reuse](lggr_i_p3_reference_engine/proof_reuse.json) names 21 unchanged declarations from thirteen modules. [P3Oracle.lean](../../../lean4/DerivationSources/09_information/lggr_i_p3_reference_engine/P3Oracle.lean) prints full types and axiom dependencies and evaluates all 4,680 ordered cases against existing Lean counters. No theorem signature, hypothesis or proof is rewritten. At capture, eleven modules matched remote main cd70d38d21a186f01206cd780baf7a773c29bcf8. ProductOfExperts, ExpertAggregation and the three runtime helpers were separate stack dependencies. The dependencies are now on main. The [capture comparison](lggr_i_p3_reference_engine/remote_correspondence.json) and [integration custody record](lggr_i_p3_reference_engine/p3_integration_source_custody.json) preserve both states.

[Validation](lggr_i_p3_reference_engine/validation.json) retains commands, versions, failed attempts and final results. [Author review](lggr_i_p3_reference_engine/author_review.json) records repaired findings and limits. Run from the repository root:

~~~text
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_lggr_epk -- --test-threads=1 --nocapture
~~~

This builds the thirteen existing Lean modules and runs the real Oracle. Python is needed only to regenerate the retained original capture, not to replay the active Rust/Lean check. Capture drivers are inert text evidence. The DAG deliberately records RUST_VERIFIED with no invented theorem list; its generic audit remains NON_PERFECTED because it does not prove the full runtime in Lean.

## Remaining boundaries

No all-input Python/Rust equivalence theorem, arbitrary Python-object bridge, arbitrary ndarray shape/dtype support, floating transcendental accuracy theorem, empirical evaluator adequacy, real-exponential realization or continuous optimizer is claimed. P1 and the explicit F3/F4 analytic obligations remain open. The immutable paper and source tests retain details outside the typed host interface. Full Volume I import, remote main integration and LGGR deletion eligibility remain false. The user authorized the prerequisite chain and P3 to merge after verification, followed by pausing the goal. This source record does not itself establish the eventual merge; a separate remote verification record must identify the final main commit.
