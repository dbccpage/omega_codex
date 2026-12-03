# Mutually unbiased bases and invariant systems

This collection brings together Noah Erlwein’s work on mutually unbiased bases, the Omega extension, and Jeremy H. Carroll’s MUB(6) research archive.

Read the [program monograph](paper.md), [claim ledger](paper_claim_ledger.md) and [change log and native recovery plan](paper_change_log.md). The [Rust math source](../../code/rust/math/mub/README.md) and the [Lean library and inventory](../../fm/lean/MUB/README.md) are the implementation entry points.

The [system inventory](system_inventory.md) traces the pre-import code and existing proofs. The [Grok research handoff](grok_research_prompt.md) uses the [Rust–DAG crosswalk](inventory/README.md) and [source archive](archive/README.md) to prepare a paper with claim-level attribution.

| Collection | Where to start |
| --- | --- |
| Noah’s original invariant systems | The [published bundle](1_mub_omega_extension/public-export/README.md) gives the dimension-six fourth-vector wall and its verification instructions. The [port provenance](1_mub_omega_extension/PROVENANCE.md) identifies the source of the Rust comparison code. |
| Omega extension | The [artifact guide](1_mub_omega_extension/docs/artifact_manifest.md) lists the verifier inputs. The [deep-run report](1_mub_omega_extension/docs/deep_run_report.md) records the dimension-six and dimension-ten checks. |
| Noah’s December 1 supplement | The [verification guide](2_mub_invariant_systems_20261201/One_equator_three_axes_verification/README.md) gives the smoke and full replay commands for *One Equator, Three Axes*. |
| MUB(6) archive | The [evidence atlas](mub6/mub6_global_proof_atlas.md) maps finite calculations and open questions. The [claim ledger](mub6/mub6_claim_ledger.md) records their scope, and the [receipt manifest](mub6/artifacts/manifest.json) gives the recorded digests. |

The [file concordance](docs/source-catalog.md) indexes the original sources and the [kit concordance](docs/verification-kits.md) continues inside the ZIPs. The [Rust](code/rust/sources.yaml), [Python](code/python/sources.yaml) and [Lean](lean4/sources.yaml) maps use repository-relative paths. The [replay chapter](paper.md#13-running-the-program) gives the shared Rust/Python command and the independent parity checks.

The original and extension trees arrived in the same import. Their 169 pairs have the same contents after line-ending normalization. The extension tree is the canonical copy. The older directory name and the June dimension-ten packet paths are compatibility links. On Windows use the canonical paths in the maps, or enable Git symbolic-link checkout for legacy paths.

## Archive provenance

The `mub6/` directory preserves all 220 tracked files originally copied from the [atlas archive at revision `a79376865a`](https://github.com/dbccpage/omega_codex/tree/a79376865a1162fbfd836536051e930d7ac974e0/atlas/archive/quantum_like_files/mub6) with integration Git tree ID `2a745c855be57a1df732da5345c52181f55e5cd8`. Commit `4717a10d8b` relocated the live copy out of `atlas/archive/quantum_like_files/mub6`, and commit `7977af1f59` patched one script (`mub6/research/szollosi_vectors/scripts/analyse.py`, replacing `eval` with `ast.literal_eval`), producing Git tree ID `ee36f5008c21b1f50eb3fc2d7a56aa3de1791e47`, which `experiments/mub_derivations/mub6/` preserves byte-for-byte.

To verify `experiments/mub_derivations/mub6/` against Git tree `ee36f5008c21b1f50eb3fc2d7a56aa3de1791e47` from the repository root (empty diff and exit status zero confirm byte parity with the recorded tree):

```sh
git diff --exit-code ee36f5008c21b1f50eb3fc2d7a56aa3de1791e47 "$(git write-tree --prefix=experiments/mub_derivations/mub6)"
git diff --exit-code -- experiments/mub_derivations/mub6
```
