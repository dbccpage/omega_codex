# What the compiled Lean package contains

AuthorityEffect None

## Statement

The frozen computation package has nine Lean objects. Eight contain 3,180 serialized declarations. The ninth imports those eight and has no declarations of its own. All 484 public theorem names from the source audit occur among the 1,866 theorem entries. The source audit identifies 98 of the public theorems with empty axiom lists. Private and generated entries make the two theorem counts answer different questions. [Public theorem and axiom census](quantum_package_evidence.json) · [Object evidence](compiled_objects.json)

## Holds On (Terms)

The objects and paired Lean sources are identified by inventory ID and SHA-256. The package uses Lean 4.33.0 at commit `d8b18978322de05a8f3dba51ef03cf5461676c17`. Its standard library, loader and kernel are supplied. The inspector opens the serialized module data, checks each name against the corresponding constant, and resolves every constant reference returned by Lean to its defining module. It records a digest of names, declaration kinds, partial/unsafe flags and reference lists in deterministic order. The receipt also records imports, extra-name counts and digests, and entry counts for each environment extension. [Inspector](../../lean/ComputationReview/InspectCompiledObjects.lean)

## Discharges / Extends

| Module | All declarations | Theorem entries | Source-audit theorem names | Partial recursion helpers |
| --- | ---: | ---: | ---: | ---: |
| AlgebrizationQueryEvasion | 468 | 249 | 78 | 14 |
| AlgorithmicComplexity | 257 | 137 | 41 | 7 |
| BoundaryProjectionBridge | 240 | 125 | 24 | 3 |
| CombinatorAndReversibleBasis | 229 | 98 | 51 | 5 |
| CyclotomicQFT | 889 | 595 | 148 | 14 |
| IrreducibilityAndHierarchy | 648 | 426 | 37 | 19 |
| MultiwayCausalInvariance | 200 | 96 | 28 | 4 |
| QuantumCircuitBridge | 249 | 140 | 77 | 2 |
| FromU0ToComputation (imports) | 0 | 0 | 0 | 0 |

The installed `leanchecker --verbose FromU0ToComputation` completed module-local kernel replay for all nine objects. Its replay algorithm considers 3,112 declarations after excluding the 68 partial definitions. It checks inductive families with their generated constructors and recursors and accepts identical declarations already present according to its implementation. The 68 exclusions are recorded by name. Every one is a generated `._unsafe_rec` definition marked partial. The other declaration kinds total 1,192 definitions including the 68, 28 inductives, 66 constructors and 28 recursors. The serialized declaration tables contain zero local axiom entries.

## Counterexamples / Excluded Scope

The empty import module illustrates why counting loaded files gives little information about the underlying claims. The 125 theorem entries in BoundaryProjectionBridge include 24 names from the source audit. A dependency can also enter through an imported declaration. For a public theorem's transitive axiom report, use its named entry in the source audit. Kernel replay used each module's imported environment. The review of auxiliary compiler and editor data covers its identity and extent. The semantics of compiled machine code, each optimization and its runtime behavior would require separate evidence. The graph's substantive computation obligations remain open.

## Lean / Rust / Receipt Pointers

Run `python -B experiments/computation/code/review_corpus.py replay` from the worktree root to repeat both the kernel replay and the object inspection on the bound package. Running the checker without arguments validates the saved result against its sources. The inspector and the two installed kernel-replay source files are hash-bound. No Rust translation is used to decide Lean kernel validity. [Checker](../../code/claims/compiled_objects.py) · [Package theorem queries](quantum_readout.md)
