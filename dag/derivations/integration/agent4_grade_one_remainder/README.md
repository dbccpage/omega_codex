# Agent 4’s remaining grade-one targets

The [worksheet](manifest.tsv) gives the 18 targets, their proof owners and the exact results. The DAG retains the original intake statements. Five rows reuse existing owners (6300, 6301, 4905, 7108 and 7110). The remaining entries have a new constructive proof or a replay of a finite computation or source record.

For OWE-4048 the original Volume I v2.1 PDF was checked directly. PDF page 11 describes the minimal Model A, and pages 26 and 38 give C0 and C0-0. The singleton structure cannot satisfy either formula. This comparison concerns the model and those later axioms. The file’s SHA-256 is `5c5a9fcaab88ca0c5d03ff6fe764d599d4ec30c06b8498166a56cdd997a6aa8a`. [Volume I PDF](https://osf.io/download/8zghw/?direct)

## Terms that affect the conclusions

- **OWE-6300 and OWE-6301.** The [succession ledger](https://github.com/dbccpage/19L57G1/blob/217130a61a1c591d42f746f7508ffa27b6f7b03b/research/second_succession/CLAIM_LEDGER.md) distinguishes the base-relative count from the count from the sealed empty regime. DER-134 compares histories from one base and proves no return after a change. DER-139 rules out an endpoint-only count across bases. DER-106 exhibits isomorphic regimes with unequal element counts and proves equality under its two named cleanliness hypotheses.
- **OWE-4892.** The [source reconciliation](../../integration/source_reviews/2026-11-10-19L57G1-reconciliation.md) starts the scan at 2. The checker sieves the Möbius values through 1,000,000, sums them and compares fractions by integer cross multiplication. A second Lean executable computes the same window independently from the divisor-sum recurrence. The kernel theorem `scanned_bound` states how the per-index integer comparison gives a bound and restricts equality to the named index. Including 1 changes both the maximum and its unique maximizer. This finite check makes no asymptotic claim.
- **OWE-7605.** On the seven declared ranks, terminal join is maximum. Parallel composition sorts the full loss-entry triples before it rebuilds the Merkle chain, so reversing branches preserves the sequence of triples and hence the rebuilt chain. The counterexample sort omits the collapsed image. Two rejected branches with equal sort keys emit the images in opposite orders under reversal. The replay runs the archived evaluator in both orders. The universal conjunction in the intake is false. [Archived evaluator](../../../../atlas/archive/080_simplex_normal_forms_source/code/python/normal_forms/ir_wiring.py)
- **OWE-4048, 4892, 4899, 4902 and 4905.** The original incoming links from OWE-117 and OWE-07 record why these questions arose. The singleton countermodel only uses the stated singleton and empty relation. The four 19L57G1 results use independently stated arithmetic or finite-window terms. None requires a solution to the licensor or carrier-selection problem. The original links and terms remain in the graph.
- **OWE-6387.** On the six named overlap-to-patch arrows, the overlap section is zero and the target section is the appropriate coordinate basis vector. The integral coordinates embed unchanged into the pilot’s real fibres. Modulo the image of the coboundary, the defect equals zero, with the section itself as preimage. Each observer deletes the sole nonzero coordinate on both of its arrows. All three local tallies are zero and the six unit contributions sum to six. [Pilot specification](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/workflows/wf10_local_to_global_obstruction_certificate/pilots/pilot_0000051/README.md)
- **OWE-6376 and 6399.** The replay reads the C055 heading and parses the original self-test method. It checks the actual H1–H13 argument expressions are literals. H0 has a separate performed gate path. The optional repository argument checks the retained excerpts against their immutable Git revision. [C055](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/workflows/tasks/certified_challenges/c055_assignment_with_potentials/CHALLENGE.md) · [Evaluator](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/workflows/wf22_certified_cost_ladder/pilots/certified_ladder/hypothesis_evaluator.py)

## Reproduction

From the repository root with the pinned Lean toolchain and the offline Cargo cache:

```sh
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Reasoning.AgentFour.Remainder --verify-receipt
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_agent_four_remainder -- /path/to/proposal_fidelity_protocol_pfp
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_agent_four_remainder
python3 -B dag/derivations/integration/agent4_grade_one_remainder/test_replay.py
```

The source comparison needs Git object `8050c66900899771766f33e8f5fdd200b7dd9120`. Omitting the repository argument replays the checked-in excerpts. The separate Lean audit compares two proofs of the same Boolean equality. Only the generic proof uses classical choice. The DAG’s constructive entry cites the direct proof.
