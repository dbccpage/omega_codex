# Finite Quantum Mechanics, version 0.55.0

Jeremy H. Carroll's October 14, 2026 manuscript compares finite-dimensional quantum models over specified rational and algebraic fields. It distinguishes the choice of carrier, states, effects and readout from what follows once those choices are made. The accompanying ledger preserves the classifications published with the paper. [Manuscript](finite_quantum_mechanics.md) · [Detailed publication ledger](finite_quantum_mechanics_claim_ledger.md) · [Source notes and reproduction supplement](../../../dag/derivations/10_finite_qm_core/sources/finite_quantum_mechanics_source_notes.md)

## Comparing the ledgers

At the TFQM migration revision, all 834 source claim IDs and statements in the publication ledger match the canonical YAML. Comparing each row's ID, statement, classification, evidence and historical status gives 806 matching rows. The comparison treats Markdown table escaping and runs of whitespace as formatting. The 131 separately registered application claims are outside this comparison. [Canonical register](claims/claim_ledger.yaml) · [Field-by-field differences](claim_projection_comparison.json)

For 27 claims in package 122, the paper ledger says `LEAN PROVED (RECEIPTED)` and the canonical register says `OPEN`. Their evidence and historical status fields also differ. For `002:QM-002-C6`, the classification agrees and the evidence and historical status differ. Use the register when citing a claim's classification at the migration revision. [Consolidated Atlas ledger](../../atlas_claim_ledger.md#tfqm-edition)

## C500 target records

Ten block reviews cover targets C500-T301 through C500-T550. Every review records that launch preconditions had yet to be established and marks each original target open. The aggregate certification receipt assigns scoped adjudications to those same IDs and actions. Its clause totals are 62 scoped, 15 open and 10 invalid. The final block's closure artifact lists ten open internal obligations. [First block review](campaigns/c500_execution/block_01/review.json) · [Aggregate receipt](evidence/c500_certification_receipt_20260909.json) · [Final closure artifact](evidence/finite_operational_closure_contract.json)

The Rust integration test compares IDs, actions and block assignments for all 250 targets, checks the clause scores, and replays selected Weyl witnesses. It compares the clock and shift relations and trace obstruction at dimensions 2 and 3, the finite-characteristic examples at primes 2, 3 and 5, and the cyclotomic dimension data at all nine recorded dimensions. Run it from the repository root with `cargo test --locked --offline --jobs 1 --manifest-path code/rust/tfqm/Cargo.toml --test c500_archive`. [Rust tests](../../../code/rust/tests/tfqm_fqm_archive/c500.rs) · [Weyl evidence](evidence/weyl_ccr_residual.json)

## Source availability

The TFQM source tree at `be848a5c3858ec1babe9201464bfc3cb66a2413a` supplies the manuscript, ledger and 21 campaign and evidence JSON files. Omega already contains the matching source supplement. Two references that had moved or disappeared now link to their original paths in TFQM history. The publication also cites `claims/source_inventory.yaml`. That path could not be recovered from the pinned tree or its reachable TFQM history. The gap register retains the recorded source-reconciliation findings. [Pinned source directory](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/archive/finite_quantum_mechanics) · [Gap register](claims/gap_register.yaml)

### Historical Lean index

Fourteen citations in the publication ledger point to `omega_engine/research/_indexes/_master_index.yaml`. That index is absent from the pinned TFQM tree and this Omega revision. The ledger retains the cited names and directs those links here. The row comparison uses the original publication text, including its historical link destinations. [Original ledger](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics_claim_ledger.md)

## Publication proof and Rust sources

This archive contains the two Lean modules and four Rust files that accompanied the paper in TFQM. Their SHA-256 digests match the six original import records and their contract companions. The same-named Lean files in Omega's active source tree are later editions. [Source import provenance](../../PROVENANCE.json)

| Publication module | Theorem and lemma declarations | Distinct declarations named by `#print axioms` | Declarations in the active Omega edition at comparison |
| --- | ---: | ---: | ---: |
| [FiniteQM](lean/FiniteQM.lean) | 68 | 68 | 88 |
| [DerivationDagQMClosure](lean/DerivationDagQMClosure.lean) | 120 | 117 | 122 |

For example, `p2_sq_eq_p4_add_two_p22` states that for rational coordinates the square of the sum of their squares equals the sum of the fourth powers plus twice the sum of pairwise squared products. In the closure module, `traceObligation_append` states that the obligation of concatenated event lists is the monoid sum of the obligations of the two lists. The table counts declarations and axiom-print commands in source. Axiom dependencies for these archived bytes remain unverified in this migration.

The native test target compiles the four original Rust files. The conditioning adapter comes from the migrated TFQM library and uses the archived ledger type. Six tests exercise sector conditioning, seven exercise the residual-density boundary, and the original witness test runs all 31 families. A further test compares each family's node coverage, invariant values and pass status with its entry in the current Engine receipt, which has 33 families at the comparison revision. Some checks in the archived witness code use fixed graph counts. Fresh replay covers what those checks actually compute. [Original witness implementation](native/src/derivation_dag_witnesses.rs) · [Test target](../../../code/rust/tests/tfqm_fqm_archive/publication.rs)

Run from the repository root with `cargo test --locked --offline --jobs 1 --manifest-path code/rust/tfqm/Cargo.toml --test finite_qm_publication`. The migration ran this target in the default contract warning mode. The aggregate TFQM package reported 373 contract failures. All 15 tests passed.
