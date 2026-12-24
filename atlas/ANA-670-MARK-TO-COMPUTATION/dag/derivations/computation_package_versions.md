# Which projection and Fourier results belong to each computation package?

## Statement

Two preserved copies of *From U0 to Computation* make different claims at the same section numbers. At Git revision `bf95a156dba2ba3562804493cdadbfbf789a7317`, §4.7 proves general Fourier identities and checks named gate circuits for one, two and three qubits. The working-tree intake also contains a proof that the circuit generator gives the exact scaled Fourier matrix at every positive width. Likewise, §4.8 of the Git copy has a finite boundary pushforward. The intake adds theorems on coherent readout and equal marginals. Cite the copy whose hypotheses and conclusions the argument uses. [Pinned manuscript](https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/experiments/computation/from_u0_to_computation/paper.md) · [Local claim ledger review](package_claim_ledger.md)

## Holds On (Terms)

The Fourier carrier supplies an involutive commutative ring, a root of unity, and cancellation of the nontrivial character sums. On those terms, the Fourier matrix followed by its adjoint scales by the dimension. For a boundary report, specify the map from histories to reports, the order or addition used to combine histories, and the observable the receiver will ask for. To compose the two finite additive pushforwards, the listed intermediate carrier covers the first map's image and has no repeated elements. Jeremy H. Carroll's projection obstruction asks what two preparations with the same retained report can still do differently. Here it matters both to what a quantum measurement can recover and to what a paper citation can substantiate. [Projection comparison](projection_obstruction.md) · [Boundary card](cmp-022.md)

## Discharges / Extends

| Public Lean declarations in the archived audit | Pinned Git copy | Working-tree intake |
| --- | ---: | ---: |
| CyclotomicQFT | 64 | 148 |
| BoundaryProjectionBridge | 11 | 24 |
| Other six modules combined | 312 | 312 |
| Total | 387 | 484 |
| Reporting an empty axiom list | 92 | 98 |

The two additional sets contain 84 and 13 declarations respectively. Each of the 387 shared names has the same recorded axiom list in both audits. The [comparison receipt](computation_package_versions.json) lists the names present in just the larger copy and the digest of each pinned Lean source. For a gate example at dimension eight, the period-two input supported at odd positions gives coefficient 4 at frequency zero and −4 at frequency four. Omitting the required swap or the controlled phase changes the named three-qubit circuit. An all-width product-state factorization is a separate theorem from an all-width gate-list synthesis. The authors credit Google DeepMind's formal quantum computation project for the QFT structures they inspected. [Pinned §4.7](https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/experiments/computation/from_u0_to_computation/paper.md) · [Local circuit encoding and Rust comparison](qft_encoding.md)

The shorter boundary source already distinguishes adding the members of a fiber from recovering the weight of an individual member. It also gives a case where regrouping an ordered list changes the output. The larger source adds, among other declarations, a pair of Bell preparations with equal one-site marginals and different joint readout. A calculation citing that counterexample needs the larger source. The program deciding a question from the marginal alone faces the same pair whichever manuscript the reader consulted. [Projection review](projection_obstruction.md) · [Local source audit](quantum_package_evidence.json)

The version ledger covers both programs (replay and tests), both Lean sources, four JSON receipts, and the manuscript, change log and forty-row claim ledger. The pinned census reports 4,790 nodes and 11,185 edges. The intake census reports 4,796 and 11,216. These figures describe the corresponding archived main DAGs. Two other source files, the administrative cleanup ledger and its Markdown rendering, agree across all 239 detail rows. The ledger records 150 ordinary and 21 forced local branch deletions. The latter entries cite matching commit subjects, which leaves tree identity unverified. Those records belong under the formal host's provenance. [Inventory](../../source_inventory.jsonl) · [Version ledger](../../sources/2026-11-27-supplement.json)

## Counterexamples / Excluded Scope

The dated Python replay checks exact gate identities, the promised two-bit Deutsch–Jozsa examples and the four-item Grover example. Its published JSON lacks the intake's general-width QFT section and its coherent-versus-separate and marginal section. A successful replay of the shorter program therefore gives no experimental coverage for those two sections. The dated paper also gives the boundary file as 413 lines. The pinned file has 415 physical lines. The mathematical comparison uses declarations and source hashes. Fixed-basis approximation cost, uniform decision procedures and physical implementation still have their own obligations. [Uniformity and approximation card](cmp-025.md)

## Lean / Rust / Receipt Pointers

The [version checker](../../code/claims/computation_versions.py) reads the pinned Git blobs, checks the archived Lean audit against declaration names and axiom lists, and replays the pinned Python program against its published output. It checks both cited outputs in the archived Python suite receipt. The suite's fourteen tests and the dated Lean builds have historical receipts. The larger intake has a separate [cached Lean requery](quantum_package_evidence.json) and [independent Rust circuit and encoding replay](qft_encoding_evidence.json). Both versions carry `AuthorityEffect: None`.
