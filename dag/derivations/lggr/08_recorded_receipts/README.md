# Recorded derivation and experiment evidence

AuthorityEffect: None. These 110 files were relocated from the root receipts
directory without changing their bytes. The [relocation manifest](../07_host_and_evidence/evidence_relocation.json)
maps every old path to its current path and SHA-256.

| Evidence | Role and current checks |
|---|---|
| 11 example receipts | Existing DAG/Atlas claim **LGGR-C35**: `c35_receipts_rederived` independently reconstructs their statuses using Rust. Inputs live in `01_descent` through `04_transport`. |
| `live_benchmarks/` (91 records) | Historical finite-monitor experiment and trace evidence. The former Python offline checks have been retired; there is no full Rust replay replacement for these 91 records. Their bytes remain checked by the relocation manifest. These are not newly executed live experiments or general theorems. |
| `higher_genus_l1_benchmark.json` | Historical reported exact-solver metrics; not a general complexity or latency guarantee. |
| `closed_loop_replay_review.json` | Preserved review of the historical closed-loop artifact, including its malformed-response handling and scope limits. |
| `demo.json`, `validation.json`, `SUMMARY.txt`, `tests.txt`, `tests-optimized.txt` | Historical validation of finite descent, defect, budget, repair and transport cases and the then-current Python distribution. These do not describe the current test run. |
| `pr51_research_restoration.json` | Custody evidence for previously restored research files; hashes do not establish theorem correctness. |

Paths inside original receipt bodies remain historical. Resolve an old root
`receipts/...` reference through the relocation manifest to
`dag/derivations/08_recorded_receipts/...`. Do not rewrite signed/hashed receipt bodies to
modernize their paths. Published paper packages retain their own receipt trees.

Replay the active Rust receipt evidence from the repository root:

```console
cargo test --offline --locked --manifest-path code/rust/Cargo.toml --test examples c35_receipts_rederived
cargo test --offline --locked --manifest-path code/rust/Cargo.toml --test evidence_relocation
```
