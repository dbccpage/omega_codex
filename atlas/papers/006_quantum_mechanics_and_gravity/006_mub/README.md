# Mutually unbiased bases and invariant systems

**AuthorityEffect:** None.

The 2026-12-15 layout is recorded in [PROVENANCE_AND_CREDITS.md](PROVENANCE_AND_CREDITS.md) and [PATH_MAP.tsv](PATH_MAP.tsv). The monograph is under `paper/`, Rust and Lean under `implementation/`, published kits under `verification/kits/`, notes under `notes/`, and manuscripts under `manuscripts/`.

This collection unifies **Noah Erlwein’s** (Invariant Systems, ORCID `0009-0008-7142-5475`) June 2026 and December 2026 MUB programs (`0_mub_invariant_systems`, `2_mub_invariant_systems_20261201`), **Jeremy H. Carroll’s** (Omega Codex) Omega extension, the original 220-entry MUB(6) collection, and the sovereign Rust and Lean `v4.33.0` MUB verification estate.

Read the [unified 7-part program monograph](paper/paper.md), [program DAG and frontier roadmap](paper/dag/derivations_dag.md) ([JSON](paper/dag/derivations_dag.json)), [claim ledger](paper/paper_claim_ledger.md), [attribution and license register](attribution_and_licenses.md), [machine-readable disposition ledger](notes/monograph_disposition.jsonl), and [change log and native recovery record](paper/paper_change_log.md). The [zero-float Rust math library](../../code/rust/math/mub/README.md) and the [Lean `v4.33.0` library](../../fm/lean/Math/MUB/README.md) (**30 active core-only `MUB.*` roots**, zero Mathlib, zero `sorry`, plus the separate [MUB Mathlib package](../../fm/lean/Math/MUB/lakefile.toml) for the MUBCore, MUBN6Full, MUBFullBridge, MUBFourierQuant, MUBTaoCollar, MUBQuartetCover, MUBMathExtras, and MUBGeneralGap targets) are the implementation entry points.

## A quantitative gap for four measurements

The [proof](research/quantitative-gap/proof.md) gives the explicit rational $\eta=10^{-6379\cdot9^{156}}$ for arbitrary ordered orthonormal bases of $\mathbb C^6$. It uses the order-three symmetry of exact triples and a single-vector obstruction in that setting. An integer-polynomial bound then controls arbitrary, nearly unbiased inputs. It also gives a witness procedure for the original basis and column indices. [Swarm prompts, model receipts and proof dependencies](research/quantitative-gap/README.md)

## Forced rays in dimension six

Jeremy H. Carroll’s two-page proof gives a minimum eight-ray witness for the standard Fourier pair. On Cárdenes Wuttig–Tindall seeds 2312, 2343, 2206 and 1912, one closed phase box forces two proposed completing bases to have a ray pair above the unbiased overlap. Cárdenes Wuttig and Tindall give a global computer-assisted proof that $N(6)=3$. For a shorter global proof, it would suffice to land one transition of every hypothetical quartet in a region with such an exclusion. [Their global argument](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/PROOF.md) [Two-page proof](manuscripts/forced-rays/mub-forced-cap-two-page-proof.pdf) · [Eight-page ISP comparison](manuscripts/forced-rays/paper-with-mub.pdf) · [Fourier check](verification/kits/fourier-eight-rays/README.md) · [Four-seed replay](verification/kits/seed-2312-fixed-cap/README.md) · [Fugu and Astra proof tasks](manuscripts/forced-rays/proof-tasks.md)

The five-seed paper adds seed 1923 and shows that any two completions have a cross pair with squared overlap greater than $1/4$. On three original Stage C bin streams, five independent color classes exclude an exterior orthogonal basis. Both graph constructions on seed 1923 and all same-color comparisons are reproducible. [Private paper and replay](manuscripts/forced-rays/local-replacement/README.md)

Two products of phase regions suffice on each of two closed Fourier–Diţă parameter tiles, with a 3/2000 entrywise collar. Six unordered type cases select a cross pair, and rational triangle bounds certify gaps from 1/6 greater than 1/40 and 1/64. Independent four-dimensional ray covers pass on both tiles. The same near-Fourier witness works on a centered entrywise box of radius 1/200 and the full 3/2000 collar of $[-1/2048,1/2048]^2$. Two products are necessary and sufficient on each refined 64-direction graph, including pairs with equal candidate labels. The exact checker counted zero retained edges in each displayed product on those graphs. The disjoint-pair certificates still force two products when shared labels are handled for free. [Two-page note, six-page paper and replay](manuscripts/forced-rays/local-replacement/region-pairs/README.md)

The full Fourier-family witness returns a cross entry with a strict gap from $1/6$ greater than $1/40{,}000$. The full Rust replay checked 725 active ray covers. Together with Cárdenes Wuttig and Tindall's triple classification and the product construction, the witness gives $N(6)=3$ on those terms. [Quantitative theorem and replay](manuscripts/forced-rays/local-replacement/fourier-witness.md)

An exact extremum audit examines the equal-sign circle cover, the action of the isolated symmetry group and the local rank of the gauge-fixed triple equations. [Calculations and proof terms](verification/kits/extremum-audit/README.md)

## Collections and implementations

[Build the standalone Lean packages](implementation/lean4/README.md) · [Run the standalone Rust workspace](implementation/code/README.md)

The [system inventory](provenance/system_inventory.md) traces the pre-import Rust/Lean code and M1–M4 migrations. The [Rust–DAG crosswalk](provenance/inventory/README.md) and [source archive](archive/README.md) connect historical sources to the derivation graph.

| Collection | Primary Author | Where to start |
| --- | --- | --- |
| Original invariant systems, June published kit | **Noah Erlwein** (Invariant Systems) | The [published bundle](verification/kits/isolated-wall/README.md) gives the dimension-six isolated $T_0$ wall and verification instructions. The [design note](implementation/code/DESIGN.md) and [comparison module](implementation/code/rust/omega_comparison.rs) document the Apache-2.0 §4(b) Rust comparison ports. |
| Omega extension | **Jeremy H. Carroll** (Omega Codex) | The [artifact guide](notes/omega-extension/artifact_manifest.md) lists verifier inputs. The [deep-run report](notes/omega-extension/deep_run_report.md) and [dimension-ten claim packet](verification/kits/d10-upgrade/d10_extension/CLAIM_PACKET.md) record the 177-box cover, 460-digit search, and antiunitary Clifford stabilizer correction. |
| December 1 supplement (*One equator, three axes*) | **Noah Erlwein** (Invariant Systems) | The [verification guide](verification/kits/one-equator-three-axes/README.md) gives the smoke and full replay commands for the continuous family, $T_1$ center, and quaternionic obstructions (all 10 jobs natively recovered in zero-float Rust). |
| MUB(6) archive (`manuscripts/mub6/`) | **Jeremy H. Carroll** (Omega Codex) | The [evidence atlas](manuscripts/mub6/mub6_global_proof_atlas.md) maps finite calculations and open questions. The [claim ledger](manuscripts/mub6/mub6_claim_ledger.md) records their scope (including `R6`/`R7` `NOT_A_CERTIFICATE`), and the [receipt manifest](evidence/mub6/artifacts/manifest.json) pins digests. |

The [file concordance](notes/source-catalog.md) indexes the surviving regular files and the [kit concordance](notes/verification-kits.md) continues inside all nine verification ZIPs. The [Rust](implementation/code/sources.yaml), [Python](implementation/code/python/sources.yaml), and [Lean](implementation/lean4/sources.yaml) maps use repository-relative paths. The [replay chapter](paper/paper.md#13-running-the-program) gives the Rust CLI subcommands, Python parity runner, and December exact replays.

The two original deposits keep their internal layout under `verification/kits/` so their published checkers and signed manifests can run directly. The editable December manuscript is in [manuscript/one-equator-three-axes](manuscripts/one-equator-three-axes), and the [standalone Rust crate](implementation/code/Cargo.toml) exposes `omega_comparison` from the shared `implementation/code/rust` tree. The [source ledger](notes/monograph_disposition.jsonl) maps 429 M5 entries to their current locations. The [reconstruction checker](provenance/inventory/check_decomposition_bijection.py) also recovers all 607 entries in the earlier PIN manifest, including the original line endings. See the [archive instructions](archive/README.md).

## Archive provenance

The October collection has 220 original entries. The reading edition repairs relative references to the current TFQ dossiers, Lean modules and commit-pinned Anomalon artifacts. One originally cited audit JSONL was absent from the deposit. The corresponding [Unified DAG table](manuscripts/mub6/mub6_claim_ledger.md#unified-dag) is available.

The M5 reconstruction emits the original Git tree `ee36f5008c21b1f50eb3fc2d7a56aa3de1791e47`, including the original Markdown bytes. See the [source archive](archive/README.md) and the [original collection](https://github.com/dbccpage/omega_codex/tree/80a49ad5d11a0d268cbb600643aa22620017b8d2/atlas/papers/006_quantum_mechanics_and_gravity/006_mub/mub6).
