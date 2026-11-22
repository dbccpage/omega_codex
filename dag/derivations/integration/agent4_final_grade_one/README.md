# Agent 4’s final 66 grade-one obligations

[The worksheet](results.tsv) lists each OWE in its original order, the derived owner, the checked statement, its source and its receipt. The two rows marked `corrected` retain the intake wording in the DAG and link to the evidence that refutes it.

All 66 owners cite in-repository Lean theorems accepted by the constructive DAG validator. The five native module receipts cover **89 declarations**. Their dependency reports contain only `propext` and `Quot.sound`, or are empty.

| Rows | Evidence alongside the constructive theorem |
| ---: | --- |
| 46 | Five local reference modules replay 51 declarations on the original arithmetic and record types. Their receipts identify 29 declarations that use `Classical.choice`. The DAG cites separate constructive proofs or choice-free declarations for these obligations. |
| 15 | The upstream Lean 4.33.0 build checks 31 declarations at the pinned 19L57G1 revision. The scoped local build reuses 63 existing source modules. The remaining 53 inputs are the transitive Lean dependencies for these targets. Their import paths are qualified to avoid name collisions. Both builds check the named theorems. [Source paths](lean_sources.tsv) · [Original declarations](upstream.tsv) |
| 5 | The Rust checker replays archived evidence, including the tracker implementation and all 64 hidden cases. Lean reads those same extracted records to check the registered conclusions. [Extracted facts](records.json) |

## Primary-source corrections

- **OWE-6037.** The recovered receipt ends in **8314** and the findings note cites **1114**. The intake transposed their roles. [Recovered receipt](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/history_recovery/recovered_sources/results/genesis_receipt.json) · [Findings](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/workflows/tasks/certified_challenges/findings/symbol_game_challenge_and_demos_findings.md#L233)
- **OWE-6091.** Running the original tracker accepts an E step that raises Γ at fixed Φ, an equal-energy M step and a Lambda step that raises Φ. Both its insertion guard and its retrospective check accept that trace. A positive increase of Φ on E or M raises an exception. [Tracker](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/pfp/domain/ddc/dda.py#L114)

## Scope of selected results

- **OWE-4981.** The calibration cθ = 1/4 gives the three margins by arithmetic. Deriving an analytic lower bound for a measured quantity would require separate premises.
- **OWE-6060.** The sealed result identifies offline scoring and eight turns at each fixed latency. The accompanying paper attributes the returned wires to the mock. The transcript contains no turns. The retained trace file also has a different raw SHA-256 from the receipt’s trace entry. Both digests appear in the archived facts. The replay supports attribution of the reported rates. The record lacks individual model responses for an independent per-turn reconstruction.
- **OWE-6070.** For n > 0 independent Bernoulli trials with failure probability p, the probability of zero failures is (1−p)ⁿ. Inverting the one-sided test at 0.05 gives the upper endpoint u = 1−0.05^(1/n), the unique real solution in [0,1] of (1−u)ⁿ = 0.05. Lean checks strict monotonicity on rational inputs at every positive integer exponent and proves inversion on any linearly ordered probability interval given strict tail monotonicity and the endpoint equation. In particular the endpoint may be irrational. The real nth-root evaluation is the analytic step. For two reports of the same fair bit, the chance of zero failures is 1/2.
- **OWE-6377.** The named k-th-letter minimization cases use the explicit family expression at k=2 and k=3. The specification goes to k=10. The scan covers all 64 hidden case files and identifies those fixtures by task and exact expression. For the binary family, a k-bit shift register supplies 2ᵏ states. Any two k-letter histories that differ at a position are separated by appending enough letters to move that position to k-th from last. Thus all 2ᵏ histories represent distinct residual languages.

## Reproduction

Use the repository’s pinned Lean 4.33.0 and Rust workspace. Supply Git clones containing the commits recorded in the [upstream manifest](upstream.json) and [archive reader](replay_records.py). The archive reader also uses the equal-report probe retained in this repository. A dirty checkout at another revision does not affect the upstream reads because both readers address immutable Git objects.

```sh
cargo run --offline --locked --manifest-path code/rust/Cargo.toml \
  -p checks_g02 --bin check_agent_four_final -- /path/to/19L57G1 /path/to/proposal_fidelity_protocol_pfp
cargo test --offline --locked --manifest-path code/rust/Cargo.toml \
  -p checks_g02 --bin check_agent_four_final
```

The checker verifies all five constructive receipts and all five reference receipts. It compares the scoped local sources with their pinned originals, compiles the original upstream import graphs in an isolated directory, checks their named axiom reports, and replays the five archival checks. Use `--local` in place of the two Git paths to replay just the local modules. The regression tests substitute each of five incorrect archival conclusions and require the checker to reject all five.
