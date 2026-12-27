# Aleph IR V1 convergence

The convergence runner uses the Rust declaration store, expression DAG,
dependency index and structural signatures already in Aleph IR. It accepts
separate build environments in the same SQLite database. With multiple shards
in one invocation, it ingests the next shard while Lean checks proofs from the
previous shard. Checked constructions and declaration receipts remain
available to subsequent runs.

## Reproduce the two verticals

Build the existing engine from the repository root.

```sh
cargo build --locked --manifest-path src/alephir/Cargo.toml
export PYTHONPATH="$PWD/omega_engine/alephir"
```

Replay selects declarations by the source digest and export policy as well as
the package, module, environment, and artifact. Standalone replay selects
the sole matching policy per module. If several match, pass
`--policy-sha256` from the ingestion report. Missing or mismatched inputs
are listed by module and give a nonzero exit. Re-run ingestion once for
older databases to record declaration-level policy membership.

Replay spends its per-construction budget on unseen declarations first.
A failed attempt is reconsidered when its evidence changes. Transient
verification environment failures may also be retried after unseen work.

A shard specification names the actual Lean executable, its pin, the source
and compiled module roots, the ordered `LEAN_PATH` entries for proof replay,
a source snapshot ID and the dependency snapshot. A package with external
dependencies should supply its resolved Lake manifest as `dependency_snapshot`.
Select the compiler and roots separately for each shard. A shipped Lean shard
can be reproduced with the matching release bundle.

```sh
mkdir -p work/aleph-v1
lean_prefix="$(lean --print-prefix)"
lean_bin="$lean_prefix/bin/lean"
python3 - "$lean_bin" "$lean_prefix" > work/aleph-v1/core.json <<'PY'
import json
import sys

lean, prefix = sys.argv[1:]
print(json.dumps({
    "package": "lean-core",
    "lean_bin": lean,
    "toolchain": "leanprover/lean4:v4.33.0",
    "snapshot": "leanprover/lean4@v4.33.0",
    "source_root": prefix + "/src/lean",
    "artifact_root": prefix + "/lib/lean",
    "modules": [
        "Init.Data.Nat.Basic", "Init.Data.Nat.Lemmas",
        "Init.Data.Int.Basic", "Init.Data.Int.Lemmas",
        "Init.PropLemmas", "Init.Data.Function", "Init.Data.Bool",
        "Init.Data.List.Lemmas", "Init.Data.Option.Lemmas", "Init.Prelude",
        "Init.Core", "Init.Data.List.Basic"
    ],
}, indent=2))
PY

python3 -m aleph_ir.converge record-build \
  --spec work/aleph-v1/core.json --out work/aleph-v1/core-build.json \
  --evidence 'Official Lean 4.33.0 release bundle with matching source and artifacts'

python3 -m aleph_ir.converge ingest \
  --db work/aleph-v1/ir.sqlite --spec work/aleph-v1/core.json \
  --build work/aleph-v1/core-build.json --out work/aleph-v1/core-ingest.json \
  --include-proofs --max-body-nodes 2000

python3 -m aleph_ir.converge reconstruct \
  --db work/aleph-v1/ir.sqlite --spec work/aleph-v1/core.json \
  --build work/aleph-v1/core-build.json --out work/aleph-v1/core-reconstruction.json \
  --limit-per-construction 36

python3 -m aleph_ir.converge run \
  --db work/aleph-v1/ir.sqlite --spec work/aleph-v1/core.json \
  --build work/aleph-v1/core-build.json --out work/aleph-v1/core-run.json \
  --include-proofs --max-body-nodes 2000 --limit-per-construction 36
```

Use an actual compiler binary when an `elan` shim depends on the working
directory for toolchain selection. For a second shard, append its
`--spec` and `--build` to `run`. The runner persists a receipt for each
module, artifact digest and exporter policy after export and ingestion
reconcile. Re-running the same inputs resumes from those receipts, and the
Rust store deduplicates previously committed declarations after interruption.
An unsuccessful batch is retried one module at a time.

`record-build` seals matching source and split artifact bytes from the
identified build. The evidence that those bytes came from a current build
comes from the release bundle or the successful build command named in the
receipt. The ingest and replay commands check the recorded hashes again.
Source inventory uses Git blob identities and can run without materializing
the corpus.

```sh
python3 -m aleph_ir.converge inventory --repo . --revision origin/main \
  --out work/aleph-v1/omega-sources.jsonl
src/alephir/target/debug/aleph-ir analyze-families \
  --db work/aleph-v1/ir.sqlite --min-cluster 2 --limit 20
src/alephir/target/debug/aleph-ir backfill --db work/aleph-v1/ir.sqlite
```

## What the verifier checks

Rust reports exact type and body keys, shared body DAG roots, stripped type
families, dependency hubs and sample declaration IDs. Discovery proposes
further constructions from the indexed theorem telescopes. For example, the
algebraic exchange matcher finds the same ordered binary tree shape across
different operations, then looks for associativity and commutativity
certificates. Class projections can propose a weaker match. Lean still
checks that both certificates apply to the very operation in the original
statement.

The two exchange rules use associativity to move parentheses and
commutativity to exchange the relevant arguments. Their retained terms are a
binary operation and these two laws. Other checked constructions use
definitional reduction, an ordered closure's fields, equivalence
constructors or the quotient computation and soundness rules. The proof
recipes have explicit semantics in the reconstruction result. The original
type is the check target and remains in the store, including Lean-specific
encoding and parameters.

Lean elaborates a new theorem at the original declaration's full type and
checks that the imported declaration belongs to the recorded module and
artifact. The audit traverses the generated proof's support, rejects a path
back to the original, and checks the independently recompiled survivor
against the original's axiom set. Failed search stays unresolved. The machine
receipt identifies the theorem, selected construction, retained terms,
parameters, proof constants, axiom sets and clean replay digests.

The recorded reduction is proof reconstruction. Its costs include retained
rule text, parameters, checker size and the original type bytes still
needed for verification. The run reports independent construction count
and coverage among the theorem rows examined. A minimum basis of all mathematics and whole-corpus size reduction remain open.

## Campaign inputs

The machine receipt records the exact ordered module lists, build scopes,
source digests, artifact digests, proof policies and reconstruction results.
Use the campaign receipt (`../receipts/convergence_v1.json`, historical path, not in current tree) to prepare one
shard spec and build receipt for each run. Lean 4.34.1 needs the release's
compiler metadata, including the `.ir.sig` files.

The Mathlib shard used the v4.33.0 checkout at
`db584cd6d46c92f209a44c0f1c829460d327499d`. In that checkout, on Lean
4.33.0, the following command also builds the imports used in the shard.
Use its `.lake/build/lib/lean` as `artifact_root`, and the components of
`lake env printenv LEAN_PATH` as `lean_path`.

```sh
lake build Mathlib.Algebra.Group.Basic Mathlib.Logic.Function.Basic \
  Mathlib.Logic.Relation Mathlib.Order.Closure
```

The repository builds used Lean 4.33.0 and the repository root. Use
`.lake/build/lib/lean` as the artifact root and replay import path.
For the `PhaseKernels` shard the source root is `fm/lean/Math`. For the
`Aleph` and quantum shards it is `fm/lean`.

```sh
lake build 'Aleph.«0.0.0.0.0.MinusOne»' 'Aleph.«0.1.1.0.1.PairQuotient»'
lake build Aleph.Sciences.Quantum.NoSignallingCore \
  Aleph.Sciences.Quantum.FiniteQM Aleph.Sciences.Quantum.DiscreteDynamicsStone
mkdir -p .lake/build/lib/lean/Algebra
lean -o .lake/build/lib/lean/Algebra/RawFractionArithmetic.olean \
  fm/lean/Math/Algebra/RawFractionArithmetic.lean
lake build PhaseKernels.CayleyStep PhaseKernels.PointSourceCurvature \
  PhaseKernels.QiMatrixCayley

cargo test --locked --offline --manifest-path src/alephir/Cargo.toml
python3 -m unittest -v omega_engine/alephir/tests/test_dual_vertical_v1.py \
  omega_engine/alephir/tests/test_store_compat_and_recovery.py \
  omega_engine/alephir/tests/test_reconstruction_review.py
# Historical command (atlas/ANA-000-ALEPH/lean4 retired 2026-12-27; canonical target: fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean):
# lake --dir atlas/ANA-000-ALEPH/lean4 build 'AlephCore.«8.0.WitnessedDifference»' 'AlephCore.«8.1.CodaPrimitiveAxiomatics»'  # historical path, retired 2026-12-27
lake --dir fm/lean build AlephCore aleph-lean-check AlephIR
```

The earlier v4.36.0 Mathlib receipts report 275 modules requested on the
original run, 154 receipts from that run, and 272 successful exports from a
later run. The available evidence gives counts and some named failures
but lacks the two complete input lists. The disposition of the three remains
**OPEN**. The v4.33.0 source-built run identifies its own module set and
revision. [Historical implementation record](implementation_status.md#pr-1559-review-repairs-2026-12-19)

## Recorded results

The campaign checked 46 modules across Lean 4.33.0 and 4.34.1. The Rust
store holds 14,022 declarations and 8,109 theorem proof bodies. Independent
SQL set differences found zero missing or unexpected dependency pairs across
208,490 edges. All active declarations have structural signatures. SQLite
reported `quick_check = ok`. Ingestion visited 4,218,002 expression nodes
and stored 448,428 distinct DAG nodes, a 9.41× visit-to-node ratio. The store
was 259 MiB. Observed Rust ingestion averaged 68 declarations per second.
The resumed campaign took 133 seconds and the maximum child-process RSS
reported by Linux was 1.84 GiB.

| Shard | Theorems examined | Lean-checked proofs |
| --- | ---: | ---: |
| Lean core 4.33.0 | 3,300 | 28 |
| Mathlib v4.33.0 | 2,463 | 37 |
| Lean core 4.34.1 | 2,146 | 17 |
| Lean Std 4.33.0 | 717 | 5 |
| Aleph foundations | 78 | 16 |
| Aleph quantum modules | 163 | 10 |
| Repository mathematics | 140 | 4 |
| **Total** | **9,007** | **117** |

The 10 retained recipes give 1.30% coverage and 11.7 checked proofs per
retained recipe. A recipe that had already been checked was selected in
280 further attempts, 83 of which passed clean replay. Selected laws for
Mathlib's additive and multiplicative exchange proofs include
`add_assoc` and `add_comm`, and `mul_assoc` and `mul_comm`. The
kernel reported empty axiom sets for the four exchange proofs. The
campaign also checked `Relation.EqvGen.is_equivalence`,
`ClosureOperator.idempotent`, `Function.comp_assoc`, and
`Quotient.sound`. The Aleph foundation results include
`Aleph.Mark.token_unique` and Lean-generated `sizeOf_spec` proofs.

The original 117 exported proof trees occupied 557,410 serialized bytes.
Their original types retain 103,741 bytes and the selected parameters
occupy 2,522 bytes. The retained rule descriptions and lowerings occupy
1,933 bytes, with a 3,549-byte Lean checker and a 22,769-byte Python
reconstruction orchestrator. Candidate search parameters and unresolved
cases are recorded separately. These measurements cover the proof
representation and its support. The proof corpus and formalization
sources are retained.
Full campaign receipt (`../receipts/convergence_v1.json`, historical path, not in current tree)

| V1 requirement | Observed status |
| --- | --- |
| V1-01 ingestion correctness | **CHECKED.** Atomic schema initialization, exact dependency sets, explicit missing metadata, scoped declaration identity and ambiguity. |
| V1-02 corpus inventory | **CHECKED for reachable sources and run artifacts.** Git inventory records 228,727 Omega Codex sources, 189,310 paths at the separate OpenAI pin, and 8,852 Mathlib paths. Versions and manifests stay distinct. |
| V1-03 multi-toolchain ingestion | **CHECKED.** Live exports and Rust ingestion with Lean 4.33.0 and 4.34.1. |
| V1-04 increment and recovery | **CHECKED.** Process-kill tests passed at two boundaries. Replaying a real 337-declaration export after the first 40 were committed gave the same declaration keys, dependency pairs, signatures and DAG node keys as a fresh load. |
| V1-05 index completeness | **CHECKED.** Both directions of the independent dependency set difference were empty. |
| V1-06 family discovery | **CHECKED on the ingested corpus.** Rust reports identity, DAG sharing and structural families, and the proof matcher extracts operation and relation demands from indexed theorem types. |
| V1-07 reconstruction consumes candidates | **CHECKED.** The recorded proofs reference the original build-qualified declaration IDs and selected construction terms. |
| V1-08 external reconstruction | **CHECKED.** Thirty-seven Mathlib proofs passed a clean Lean replay. |
| V1-09 verified reuse | **CHECKED.** A later shard reuses checked rules from the same verifier version. |
| V1-10 compression accounting | **CHECKED at the proof level.** The report counts retained types, parameters, rules and supporting code. A minimum generative mathematical basis remains **OPEN**. |
| V1-11 convergence loop | **CHECKED.** The seven-shard run exited 0 with per-shard checkpoints. The runner now sequences ingestion and replay within each shard to avoid simultaneous SQLite writes. |
| V1-12 reproducible evidence | **CHECKED.** Commands, versioned inputs, the machine receipt, and tests are in the repository. |

Thirty-three Rust tests and 20 targeted Python tests passed. The historical
Mathlib v4.36.0 test was skipped because its compiled shard was unavailable.
The 189,310 upstream OpenAI paths and the overlapping Omega Codex math intake
were inventoried by immutable source revision. A full build and ingestion
of the nested OpenAI package and vendored external physics packages remain
**OPEN**. The recorded quantum and PhaseKernels shards use their own verified
build artifacts.
