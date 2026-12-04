# Mutually unbiased bases and invariant systems

**AuthorityEffect:** None.

This collection unifies **Noah Erlwein’s** (Invariant Systems, ORCID `0009-0008-7142-5475`) June 2026 and December 2026 MUB programs (`0_mub_invariant_systems`, `2_mub_invariant_systems_20261201`), **Jeremy H. Carroll’s** (Omega Codex) Omega extension (`1_mub_omega_extension`), the 220-file `mub6/` research archive, and the sovereign Rust and Lean `v4.33.0` MUB verification estate.

Read the [unified 7-part program monograph](paper.md), [program DAG and frontier roadmap](MUB_DERIVATIONS_DAG.md) ([JSON](mub_derivations_dag.json)), [25-claim ledger](paper_claim_ledger.md), [attribution and license register](ATTRIBUTION_AND_LICENSES.md), [machine-readable disposition ledger](monograph_disposition.jsonl), and [change log and native recovery record](paper_change_log.md). The [zero-float Rust math library](../../code/rust/math/mub/README.md) and the [Lean `v4.33.0` library](../../fm/lean/MUB/README.md) (**20 active core-only `MUB.*` roots**, `538` public theorems, zero Mathlib, zero `sorry`, plus isolated Mathlib sub-packages [`MUBN6Full/`](../../fm/lean/MUB/MUBN6Full/lakefile.toml) and [`MUBFullBridge/`](../../fm/lean/MUBFullBridge/MUBFullBridge/Basic.lean)) are the implementation entry points.

The [system inventory](system_inventory.md) traces the pre-import Rust/Lean code and M1–M4 migrations. The [Grok research handoff](grok_research_prompt.md) uses the [Rust–DAG crosswalk](inventory/README.md) and [source archive](archive/README.md) to connect historical sources to the derivation graph.

| Collection | Primary Author | Where to start |
| --- | --- | --- |
| Original invariant systems (`0_mub_invariant_systems`, symlinked at `HEAD` into `1_mub_omega_extension`) | **Noah Erlwein** (Invariant Systems) | The [published bundle](1_mub_omega_extension/public-export/README.md) gives the dimension-six isolated $T_0$ wall and verification instructions. The [port provenance](1_mub_omega_extension/PROVENANCE.md) documents the 8 Apache-2.0 §4(b) Rust comparison ports. |
| Omega extension (`1_mub_omega_extension`) | **Jeremy H. Carroll** (Omega Codex) | The [artifact guide](1_mub_omega_extension/docs/artifact_manifest.md) lists verifier inputs. The [deep-run report](1_mub_omega_extension/docs/deep_run_report.md) and [dimension-ten claim packet](1_mub_omega_extension/mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension/CLAIM_PACKET.md) record the 177-box cover, 460-digit search, and antiunitary Clifford stabilizer correction. |
| December 1 supplement (`2_mub_invariant_systems_20261201`, *One equator, three axes*) | **Noah Erlwein** (Invariant Systems) | The [verification guide](2_mub_invariant_systems_20261201/One_equator_three_axes_verification/README.md) gives the smoke and full replay commands for the continuous family, $T_1$ center, and quaternionic obstructions (all 10 jobs natively recovered in zero-float Rust). |
| MUB(6) archive (`mub6/`) | **Jeremy H. Carroll** (Omega Codex) | The [evidence atlas](mub6/mub6_global_proof_atlas.md) maps finite calculations and open questions. The [claim ledger](mub6/mub6_claim_ledger.md) records their scope (including `R6`/`R7` `NOT_A_CERTIFICATE`), and the [receipt manifest](mub6/artifacts/manifest.json) pins digests. |

The [file concordance](docs/source-catalog.md) indexes the surviving regular files and the [kit concordance](docs/verification-kits.md) continues inside all nine verification ZIPs. The [Rust](code/rust/sources.yaml), [Python](code/python/sources.yaml), and [Lean](lean4/sources.yaml) maps use repository-relative paths. The [replay chapter](paper.md#13-running-the-program) gives the Rust CLI subcommands, Python parity runner, and December exact replays.

The original and extension trees arrived in the same import; their 169 pairs have identical content after line-ending normalization. Commit `0613707588` consolidated `0_mub_invariant_systems` and the repeated June `d10` packet via relative symlinks (`607` historical `PIN` rows in [`archive/source_manifest.tsv`](archive/source_manifest.tsv) reconcile exactly to `429` tracked `HEAD` entries in [`monograph_disposition.jsonl`](monograph_disposition.jsonl)). On Windows use the canonical paths in the maps, or enable Git symbolic-link checkout for legacy paths.

## Archive provenance

The `mub6/` directory preserves all 220 tracked files originally copied from the [atlas archive at revision `a79376865a`](https://github.com/dbccpage/omega_codex/tree/a79376865a1162fbfd836536051e930d7ac974e0/atlas/archive/quantum_like_files/mub6) with integration Git tree ID `2a745c855be57a1df732da5345c52181f55e5cd8`. Commit `4717a10d8b` relocated the live copy out of `atlas/archive/quantum_like_files/mub6`, and commit `7977af1f59` patched one script (`mub6/research/szollosi_vectors/scripts/analyse.py`, replacing `eval` with `ast.literal_eval`), producing Git tree ID `ee36f5008c21b1f50eb3fc2d7a56aa3de1791e47`, which `experiments/mub_derivations/mub6/` preserves byte-for-byte.

To verify `experiments/mub_derivations/mub6/` against Git tree `ee36f5008c21b1f50eb3fc2d7a56aa3de1791e47` from the repository root (empty diff and exit status zero confirm byte parity with the recorded tree):

```sh
git diff --exit-code ee36f5008c21b1f50eb3fc2d7a56aa3de1791e47 "$(git write-tree --prefix=experiments/mub_derivations/mub6)"
git diff --exit-code -- experiments/mub_derivations/mub6
```
