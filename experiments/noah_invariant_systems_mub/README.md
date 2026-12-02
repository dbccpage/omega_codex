# Mutually unbiased bases and invariant systems

This collection brings together Noah Erlwein’s work on mutually unbiased bases, the Omega extension, and Jeremy H. Carroll’s MUB(6) research archive.

Read the [unified MUB paper](paper.md), [claim ledger](paper_claim_ledger.md) and [change log and native recovery plan](paper_change_log.md). The [Rust math source](../../code/rust/math/mub/README.md) and the [Lean library and inventory](../../fm/lean/mub/README.md) are the implementation entry points.

The [system inventory](system_inventory.md) traces the pre-import code and existing proofs. The [Grok research handoff](grok_research_prompt.md) uses the [Rust–DAG crosswalk](inventory/README.md) and [source archive](archive/README.md) to prepare a paper with claim-level attribution.

| Collection | Where to start |
| --- | --- |
| Noah’s original invariant systems | The [published bundle](0_mub_invariant_systems/public-export/README.md) gives the dimension-six fourth-vector wall and its verification instructions. The [port provenance](0_mub_invariant_systems/PROVENANCE.md) identifies the source of the Rust comparison code. |
| Omega extension | The [artifact guide](1_mub_omega_extension/docs/artifact_manifest.md) lists the verifier inputs. The [deep-run report](1_mub_omega_extension/docs/deep_run_report.md) records the dimension-six and dimension-ten checks. |
| Noah’s December 1 supplement | The [verification guide](2_mub_invariant_systems_20261201/One_equator_three_axes_verification/README.md) gives the smoke and full replay commands for *One Equator, Three Axes*. |
| MUB(6) archive | The [evidence atlas](mub6/mub6_global_proof_atlas.md) maps finite calculations and open questions. The [claim ledger](mub6/mub6_claim_ledger.md) records their scope, and the [receipt manifest](mub6/artifacts/manifest.json) gives the recorded digests. |

## Archive provenance

The `mub6/` directory preserves all 220 tracked files from the [atlas archive at revision `a79376865a`](https://github.com/dbccpage/omega_codex/tree/a79376865a1162fbfd836536051e930d7ac974e0/atlas/archive/quantum_like_files/mub6). The original atlas path also serves the Rust fixtures. Both copies have Git tree ID `2a745c855be57a1df732da5345c52181f55e5cd8` at integration.

To compare the files in a checkout, run this from the repository root. An empty diff and exit status zero mean the two directories match.

```sh
git diff --no-index --exit-code -- atlas/archive/quantum_like_files/mub6 experiments/noah_invariant_systems_mub/mub6
```
