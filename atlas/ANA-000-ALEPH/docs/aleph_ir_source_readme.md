# aleph_ir — typed declaration IR and normal-form detector

Start with One ingestion and reversible rewriting (`one.md`, historical path, not in current tree) for the Math
inventory, bounded source builds, Mathlib artifacts and lossless grammar.

Implementation of Astra's `Aleph_IR_NF.md` design (MUSE-IR-001).
AuthorityEffect: None. The former `fm/aleph_llr/` harness now lives in
`llr/` (`llr/README.md`, historical path, not in current tree). Aleph IR is the shared project home; the last-literal
report checker remains the owner for the ordered data it certifies.

Index a declaration by the operations and laws it supports. Preserve its
elaborated expression as evidence. Ask which differences a proposed report
loses, and whether any permitted use can expose the loss.

## Pipeline

1. **Inventory** (`aleph_ir/inventory.py`) — per-source revision, path,
   git-blob + sha256 digest, package/module, pinned vs checked toolchain
   (distinct fields; mismatch ⇒ unsupported), imports + import-closure
   digest. The digest meaning is `dep-fp/v1`:
   h(v) = H(version, source digest, sorted child fingerprints) on an
   acyclic resolved import graph. `closure_status` is the completeness
   field. The certificate is empty unless that status is complete, and
   a cycle does not use the acyclic formula. Compile/extraction status
   stays missing/unsupported/unscanned as before. Streaming walk,
   bounded batches, interrupt/resume idempotent. A changed dependency
   digest invalidates affected descendants. A walk that yields a file
   and then raises does not mark unvisited files deleted. Designed for
   ~185k files; no full load.
2. **Typed IR** (`../fm/lean/AlephIR/ExportIR.lean`, `aleph_ir/ir.py`) — elaborated
   declarations from trusted same-version `.olean` shards: kind, qualified
   identity, level params, full type/body trees, binder names+kinds in
   separate fields (normalized tree erases them, pilot-compatible encoding),
   de Bruijn indices, universes, constants/apps/projections/literals,
   direct dependencies. Expression DAG interning (hash-consing) with
   original trees retained and reconstructible. JSONL streaming.
3. **Candidate detection** (`aleph_ir/detect.py`) — exact normalized-tree
   matching, elaborated type bucketing, definitional-equality candidates
   ranked for replay, 8 law patterns (classification, representative,
   idempotence, readout preservation, reconstruction, transformation
   descent, composition/binary transport, certificate validation) with
   hypotheses/substitutions/universe/direction/domain restrictions recorded,
   bounded alias expansion (whitelist, one level), typed subterm matching.
   Hashes are indexes only; structural agreement requires full comparison.
   When a pair budget is below the eligible binomial total, candidates
   are selected through postings and scoring stops at that budget
   (`incomplete=true`). The uncapped path remains the exhaustive
   reference and still scores every eligible pair. An omitted count is
   not inequivalence. `verified_pairs` at detection is 0.
   Incompatible laws are never joined on shape alone: join key is
   (operation, substitution signature); violations raise `IncompatibleJoin`.
4. **Lean verification** (`aleph_ir/verify.py`) — generated checks replayed
   in batch (`Trial.lean`, per-attempt error attribution), survivors
   recompiled clean (`Checked.lean`) with `#print axioms`. Ten classes:
   exact-structural, kernel-definitional, proved-propositional,
   proved-logical-iff, conditional, verified-separating-counterexample,
   specialized-agreement, vacuous-no-promotion, kernel-checked-statement,
   unresolved. Structural identity is recomputed from exported type/body
   trees and universe counts. The caller's `same_body` hint is retained
   as `claimed_same_body` and cannot establish structural identity.
   A relation-specific class
   requires the proved statement's shape to match the claimed edge
   contract (Eq/Iff between the declarations, separating instance, or
   conditional implication from exactly the recorded hypotheses);
   otherwise the proof is kernel-checked-statement evidence and the edge
   stays unresolved. **A failed `rfl` is unresolved, never
   inequivalence.** `sorryAx` demotes to unresolved. Proof, owner and
   axiom dependencies recorded per edge, plus `env_digest`: a labelled
   *partial* replay fingerprint (compiler executable contents, transitive
   artifact closure, cwd, `LEAN_PATH`), prohibited as a provenance
   binding; gaps are listed in the environment manifest.
   A clean-recompile failure is retried in independent work directories
   until one attempt is isolated or the recovery budget is exhausted.
   Successful sibling rows are kept. The isolated compiler failure stays
   unresolved. The historical 315-pair file is not at
   `receipts/candidates-315.json` or
   `pilot/evidence/candidates-315.json`, so that replay is unavailable.
5. **Obstruction + refinement** (`aleph_ir/obstruction.py`,
   `aleph_ir/refine.py`) — finite search for pairs merged by a report but
   separated by protected observation, reconstruction, transformation,
   composition, or joint lawful-response intersection (three-way failure
   pair tests miss). First reproducible counterexample per class, scope
   recorded. Coarsest stable partition refinement, ≤ |X|−b₀ strict passes,
   distinguishing operation sequence per split.
6. **Persistent indexes** (`aleph_ir/index.py`) — SQLite (WAL) relations
   `module_build`, `declaration`, `expr_node`, `law_candidate`,
   `checked_edge`, `counterexample` (+ inventory). Versioned evidence,
   incremental invalidation (stale retained, never deleted), bounded keyset
   queries, dedup, transactional crash recovery, multiple owners per class
   preserved. Schema v4 includes the axiom audit in edge identity and
   refuses older databases for re-ingestion. Superseded evidence remains
   historical and is excluded from current queries.
   Sources are never deleted or rewritten.
7. **Evaluation** (`aleph_ir/evaluate.py`) — name search vs normalized
   tree vs typed law vs +Lean replay: coverage, candidates/query, verified
   hits@10, missed bridges, false promotions, unresolved, time, storage.
   Stale-toolchain evidence is flagged, never promoted.

## Toolchain

All verification in this implementation ran under **Lean 4.35.0**,
labelled toolchain-upgraded against Astra's 4.33.0 pilot (per Jeremy's
decision). Inventory records pinned and checked toolchains separately so
4.33.0-pinned sources and 4.35.0-checked evidence stay distinct.
Python 3.12, standard library only.

## Run

For the optional LeanGraph, Mathlib duplicate-declaration and LeanExplore
workflow, see [Declaration audit and discovery](declaration_audit.md).

```sh
cd omega_engine/alephir
python3 -m unittest discover -s tests          # includes Lean replay tests
python3 tests/run_regression.py                # pilot evidence checks
python3 -m aleph_ir.detect decl.jsonl --mode cross --out detect.json
python3 -m aleph_ir.index init --db ir.db
python3 -m aleph_ir.index ingest --db ir.db decl.jsonl
python3 -m aleph_ir.index query --db ir.db --limit 10
lean --run ../fm/lean/AlephIR/ExportIR.lean module.olean > decl.jsonl   # stdout stays JSONL; a receipt on stderr records truncation, the proof-body policy, and module identity. Module identity is the --module string, or null when --module is absent. A file basename is not a module identity. An omitted theorem body is not an extracted proof. Same-version artifacts only. The receipt's artifact_digest is FNV-1a-64 of the file bytes, or null with artifact_digest_alg "unavailable" when those bytes cannot be read. It is not SHA-256. This Lean file was not compiled by the dependency-fingerprint change.
python ballc.py run --repo <checkout> --root fm/lean/Aleph --module-root fm/lean --out <dir>
python ballc.py verify --archive <dir>/archive/ball.json --reference <dir>/reference.jsonl
python ballc.py unpack --archive <dir>/archive/ball.json --out <decoded.jsonl>
python ballc.py resume --repo <checkout> --root fm/lean/Aleph --module-root fm/lean --out <dir>
# A run with no --jsonl and no --root exits 2. A digest-only verify exits 2.
# Direct `lean -o` builds are labelled separately from Lake. Lean 4.33.0 only.
```

Pilot reproduction (39 files) uses `pilot/sources.json` and the design
note `pilot/Aleph_IR_NF.md`. Frozen receipts are in `pilot/evidence/`.
See implementation_status.md for measured results and the exact
reproduction record. `pilot/CUSTODY.md` names the prototype runners
that this package replaced.

## Last-literal report audit lane

The LLR oracle is intentionally independent of generic detection and Lean.
The migration retains all five audit scripts, fixtures and historical receipts.
From the repository root (pinned Lean 4.33.0):

```sh
lake build 'Aleph.«0.8.1.0.4.LastLiteralReportReadout»' 'Aleph.«0.8.1.0.5.LastLiteralCanonical»' 'Aleph.«0.8.1.0.6.OccurrenceSelection»' 'Aleph.«0.8.1.0.7.LastLiteralAppend»'
python3 -B omega_engine/alephir/llr/reference_sweep.py
python3 -B omega_engine/alephir/llr/import_audit.py
python3 -B omega_engine/alephir/llr/differential_check.py
python3 -B omega_engine/alephir/llr/canonical_check.py
python3 -B omega_engine/alephir/llr/compiler_audit.py --composition
```

From `omega_engine/alephir`, `from aleph_ir import llr` exposes `llr.LLR_DIR`
and `llr.reference_sweep()` returns the independent oracle module.
The import walk uses the checkout containing the script by default and
accepts an explicit root as its first argument. It requires no Lake build.

From `omega_engine/alephir`, equivalent module invocations use `python3 -m llr.reference_sweep` (or the other audit module). The shared test suite includes `test_llr_integration.py`: it compares the first-occurrence partition and the last-literal word as equivalence relations (not label equality), and tests the append obstruction and reconstruction using the retained dictionary. This is finite Python evidence, not a new Lean proof or an identity between all normal forms. Historical LLR receipts remain byte-for-byte unchanged; their revision-specific paths are not current path promises. The IR 4.35.0 pilot and LLR 4.33.0 historical receipts remain distinct.

## Boundaries

- Law hits are syntactic leads (`confidence="syntactic-lead"`), not verified
  contracts. Promotion requires a replayable proof (positive edge) or a
  replayable separating instance (negative edge).
- Finite-search evidence has the scope of its enumeration.
- No corpus-scale recall or performance claim. The 39-file pilot
  concentrates on reports/compression and cannot estimate prevalence.
- A direct equality licenses a claim about those expressions in the tested
  environment. It does not authorize deleting a source or changing owners.
- `aleph_ir/component_boundary.py` is the five-path display/parent check.
  Production Rust is `src/alephir` (`aleph-ir`). The Lean statement is
  `atlas/papers/000_anomalon_cosmos/ANA-667-ALEPH-IR/lean4/ComponentBoundary.lean`.
  `canon_module` keeps a quoted component that contains `.` as one
  component. `A.«B.C»` and `A.B.C` are different identities.
  `component_boundary.display` still drops that distinction.
  Inventory closure lookup uses `canon_module`, relative to
  `--module-root`. The `package` field does not add a prefix.
  An import resolves only when one `.lean` file has that identity.
  A unique path suffix is not a match. Ambiguous, external, missing,
  and unsupported imports leave `closure_certificate` empty.
  A cycle does too: its fingerprint is not the acyclic `dep-fp/v1` formula.

Compression accounting refuses promotion from a self-supplied payload digest
(`replay-evidence-unbound`); authenticated replay binding is not implemented.
The demo stage checker still compares a supplied fixture workload and its
derived stages. `ballc run` requires a checkout or JSONL. Experiment
metadata stays digest-covered.

## Related research experiment

ONE / Aleph / two rules (`../../experiments/one_and_aleph/RESEARCH_CONTRACT.md`, historical path, not in current tree) uses the existing obstruction/refinement and component-boundary lanes to compare observation, constructive repair, and extension admission. Its finite scoped-comparison candidates are not a replacement IR schema or a verified implementation feature. Production Rust and the current verification contracts are unchanged.

## Corpus intake and reversible constant patterns

Use Python 3.11+ from `omega_engine/alephir`. Allocate one dedicated inventory DB per
source root. Switching filters or roots in an existing DB can mark omitted
paths deleted. Use the package directory containing Mathlib.lean and Mathlib/
as the module root. Keep dependency checkouts outside the scanned tree or
stage just the desired sources. Discovery holds one dependency graph in
memory and streams SQLite rows. The batch limit applies after discovery.

```sh
python -m aleph_ir.inventory /sources/project --lean-only --package Project --db project.db
python -m aleph_ir.inventory /sources/mathlib --lean-only --package Mathlib --db mathlib.db
```

For typed intake, use trusted, matching compiler artifacts. For each module
supply the fully qualified name and capture one JSONL file and its stderr
receipt. Stage both outside the input directory until Lean succeeds.
Use unique paths per module. Include proofs only when needed.

```sh
lean --run ../fm/lean/AlephIR/ExportIR.lean --module Mathlib.Data.Nat.Basic /build/Mathlib/Data/Nat/Basic.olean > Basic.jsonl 2> Basic.receipt
# After success, place both files under /exports/Mathlib.
python -m aleph_ir.corpus --db snapshot.db --shards /exports/Mathlib --package Mathlib --compiler 4.33.0
python -m aleph_ir.corpus --db snapshot.db --shards /exports/Project --package Project --compiler 4.33.0
python -m aleph_ir.corpus --db snapshot.db --limit 20
python -m aleph_ir.corpus --db snapshot.db --inspect 51
```

Use a fresh snapshot DB per corpus revision, with a unique package label per
root. Each module commits its index rows and resume marker together. Replays
hash the input and skip matching shards. Changed exports require a fresh DB.
The snapshot is additive. Removing files from the export directory does not
retract them. Receipt checks cover module, artifact path, compiler label,
truncation and row count. A supplied receipt cannot authenticate the artifact
or establish source closure. Keep the source inventory and build evidence.

The miner works on active distinct elaborated types. It numbers constant
names in first-use order, preserving repeated-name relationships, arguments,
de Bruijn indices, binder kinds, literals, projections and universe data.
The ordered name table is the residual under the
loss ledger (`../../omega_engine_normal_forms/loss_ledgers.md`, historical path, not in current tree) convention.
Every accepted type round-trips before scoring. Inspect the two example IDs
to see which names differ. Candidate groups grant no equivalence or proof
reuse. Unsupported trees contribute to the refusal count.

Scores compare compact UTF-8 JSON lines for distinct [universe count, type]
pairs against one [shared pattern, ordered residual tables] line per group.
They exclude database overhead, declaration metadata, proofs and references.
The measure tests type payload compression only. SQLite groups patterns on
disk. Allow scratch space proportional to distinct type payloads.

### Scale checks

A synthetic forest of 200 packages with 1,000 files each (module j imports
floor(j/2) for j > 0) gave 200,000 processed, 199,800 edge visits and
200,000 skipped on replay. Mathlib v4.33.0 with its umbrella file gave
8,312 sources, 34,079 resolved and 330 external edges, nine complete closure
certificates. These are source scans. Typed pilot on Lean 4.33.0
Init.Data.Nat.Basic yielded 337 declarations, 309 distinct types, zero
refusals. Nat.add_lt_add_right, Nat.sub_le_sub_right and Nat.add_le_add_right
share a pattern saving 1,626 bytes under this encoding. Full corpus typed
throughput and proof-body costs remain unmeasured.
