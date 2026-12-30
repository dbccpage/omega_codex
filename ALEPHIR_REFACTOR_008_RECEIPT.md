# ALEPHIR_REFACTOR_008 receipt: `aleph-ir audit`, one command from a Lean project to an audit dossier

AuthorityEffect: None.

Scope: TARGET 008 of `ALEPHIR_ADVERSARIAL_REVIEW_001.md`. Phase 01-07 authority, provenance, schema, accounting, sync, export-pool, normal-form and census contracts are kept: the verifier (`verify_replay`), the export receipt, the store schema (`user_version = 4`), the sync store, the L2a/L2b keys and the census are reused unchanged. `verified_mathematical_consolidation` stays refused (`archive-verification-unavailable`) until Phase 10. TARGET 009 was not started.

Labels: CHECKED (command run here, result shown), ARGUED (written argument, not machine-checked), OPEN (not done).

## Identity

| Item | Value |
|---|---|
| Starting commit | `ebb44327` (main after Phase 07 merge #1865) |
| Branch / PR | `claude/alephir-refactor-08-audit`, draft PR #1866 |
| Rust | rustc/cargo 1.100.1; `cargo test -j 2` (debug) in `src/alephir` |
| Lean | 4.35.0 (`/opt/lean`); `lake build AlephIR aleph-demand-check aleph-export-ir SeparationCapacity NormalFormsAlephIR 'Aleph.«0.0.0.0.{0..3}.*»'` in `fm/lean`: success |
| Python | 3.13; `python3 -m unittest discover -s tests -t .` in `omega_engine/alephir` |

## 1. The command

```
aleph-ir audit --out <dir>
   ( --project <lean root> --olean-root <dir> --exporter <aleph-export-ir> [--sync-db P] [--export-dir D] [--prefix P]
   | --jsonl <file>... [--whole-project] [--single-environment]
   | --db <corpus.sqlite> [--whole-project] [--single-environment] )
   [--verify-top K] [--verify-max-members N] [--python BIN] [--verifier-root DIR] [--lean BIN] [--import M]... [--lean-path DIR]...
```

| Step | What runs | Reused from |
|---|---|---|
| 1 | `--project`: `sync` (import graph), then `export-pool` in environment mode with proofs; the done shards of this output directory, each re-hashed against its recorded SHA-256 (`shard-digest-mismatch` otherwise). Whole-project = no failed, pending or artifact-missing module and no `--prefix` | Phase 05 `run_sync`, `run_export_pool` |
| 2 | One read of the corpus (one DB snapshot or JSONL files with fixed SHA-256): L2a/L2b keys, census inputs, audit facts (complete `deps_direct`, attributes) | Phase 07 `normal_forms_op` (refactored into `nf_observe`/`nf_finish`, new `audit_scan`) |
| 3 | Transitive axiom / sorry / native_decide / custom / unsafe census with witness paths | Phase 07 `run_census` |
| 4 | Duplicate clusters (equal L2a keys), representative = clean census, then elaboration attributes, then most reverse dependents, then name; dependency hubs | new `domain/audit.rs` |
| 5 | `--verify-top K`: `python3 -m aleph_ir.entrypoints.verify_replay_cli` (new 10-line entrypoint; `verify_replay.py` had no `__main__`) replays `@rep = @member := rfl` for up to `--verify-max-members` members of each of the top K clusters; imports = the members' modules; wall-clock bound kills the process group | Phase 01 `verify_replay` (trial compile, clean recompile, axiom audit, elaborated contract) |
| 6 | `--project`: the final-environment pass (§2.2), then the trim certificate | new |
| 7 | `audit.json` (`aleph_ir.audit-dossier/v1`), `audit.md`, `replay/{candidates.json,rows.json,verifier.log}`, `receipt.json` (`aleph_ir.audit-receipt/v1`: SHA-256 of every dossier file and every input; integrity only, not signed) | new |

Findings are data: the outcome is `accepted` whenever the dossier was written. A failed run removes any earlier `audit.json`/`audit.md`/`receipt.json` first, so a stale dossier never looks current.

## 2. Rules and why they hold

### 2.1 Replay acceptance (ARGUED, CHECKED by tests)

A pair counts as a verified duplicate only if the verifier returned exactly one row for `(rep, member)` in that order, `edge_promoted = true`, class `exact-structural` or `kernel-definitional` (declaration-wide definitional equality), an axiom list that exists and is inside `{propext, Quot.sound, Classical.choice}`, and the requested universe counts. Anything else (no run, crash, timeout, missing/duplicate/swapped row, other class, `sorryAx`) promotes nothing. For theorems, proof irrelevance makes `@a = @b := rfl` hold exactly when the statements are definitionally equal; for definitions it needs definitionally equal values, so same-type definitions with different bodies are not promoted (`double`/`f1`, checked live). If `@a = @b` holds definitionally with the same universe parameters, every use of `b` can be replaced by `a` and still type-checks.

### 2.2 Trim certificate (ARGUED, CHECKED)

A declaration is certified removable only if all hold: the corpus is the whole project; every declaration has a complete dependency list and no name is ambiguous; it has zero reverse dependents; its attributes were queried and it has none of `simp`, `instance`, `coe`, `ext` or a non-default reducibility; it is not a constructor, recursor, inductive, axiom or a generated companion of a corpus inductive (`rec`, `casesOn`, `noConfusion`, `injEq`, `eq_N`, ...); and Lean promoted `@kept = @removed` (2.1). The kept member is never removed (it is the left side of its pairs; clusters partition by key). Since no remaining declaration references a removed one, removing all candidates together keeps every remaining dependency inside the corpus; `trim_closure_check` re-checks this and refuses the whole certificate on any violation. Unreferenced attribute-free theorems are listed, never certified (they may be the project's results).

Final environment (`--project`): attributes and reverse dependents of every possible removal are re-read from one export of all modules in one environment, private and auxiliary declarations included (`aleph-export-ir --pairs M1 F1 ... --include-internal --include-proofs`); every record there must have a complete dependency list or the pass fails and nothing is certified. Corpus mode cannot run this pass: the trim is `refused:attribute-environment` unless the caller passes `--single-environment` (a caller statement, recorded as such), and `refused:corpus-coverage` unless `--whole-project`.

## 3. Acceptance fixture and live run (CHECKED)

`src/alephir/tests/fixtures/phase08/project` is a Lake package (`AuditFix.Base`, `AuditFix.Use`). `lake build` then `aleph-ir audit --project ... --verify-top 50` (10.7 s on this box, including Lean replay):

| TARGET 008 case | Fixture | Result |
|---|---|---|
| (a) hidden transitive `native_decide` | `nd0` (`by native_decide`) → `nd1` … `ndTop` across modules | all 6 flagged `native-decide` (Lean 4.35 aux axiom `nd0._native.native_decide.ax_1_1`), witness `ndTop → nd4 → nd3 → nd2 → nd1 → nd0`; also `s0`/`s1` (sorry), `myAx`/`usesMyAx` (custom): exactly the 10 injected taints, 0 others |
| (b) `@[simp]` duplicate used implicitly by another file | `@[simp] double_eq` used by `by simp` in `Use.lean`, plain `double_eq'`; `@[simp] triple_eq` with no user, plain `triple_eq'` | `double_eq`, `triple_eq` kept; `double_eq'`, `triple_eq'` certified with their kept twin |
| (b') `@[simp]` added by a later file | `quad_eq'` gets `attribute [simp]` in `Use.lean` | per-module export shows no attribute; final environment shows `simp`; kept |
| (c) universe-specialized false duplicate | `idEq.{u}` over `Sort u` vs `idEqType` over `Type` | different L2a keys, never clustered |
| (d) genuine duplicate | `add_zero_eq` / `add_zero_eq'` | replay `kernel-definitional`, promoted; `add_zero_eq'` certified (row index in the dossier) |
| reference from a private declaration | `add_zero_eq''` used only by `private theorem privUse` | promoted as a duplicate, but the final environment finds `_private.AuditFix.Use.0.privUse`; kept |
| tainted duplicate | `s0` (sorry) vs `s0clean` | not promoted (`sorryAx`) |
| universe-swapped duplicate | `pairEq.{u,v}` / `pairEq'.{v,u}` | one L2a cluster (2 exact type keys), not promoted by `rfl` (parameter order differs), kept |
| instance / coercion | `instInhabitedWrap` vs `defaultWrap`; `@[coe] Wrap.toNat` vs `Wrap.toNat'` | instance and coercion kept, plain twins certified |

The frozen shards `base.jsonl`/`use.jsonl` drive the Rust tests; `omega_engine/alephir/tests/test_phase08_audit_live.py` rebuilds the package and runs the whole command with Lean.

## 4. Adversarial self-review

Assumed every claim wrong and looked for a counterexample.

| Id | Counterclaim tried | Result | Action |
|---|---|---|---|
| R1 | "Zero attributes in the shard means none": an `attribute [simp] foo` in a later module | REFUTED live (`quad_eq'` was certified removable) | final-environment pass (§2.2); live test |
| R2 | "Zero reverse dependents in the export means none": private and auxiliary declarations are not exported | REFUTED live (`add_zero_eq''`, used by a private theorem, was certified) | the final-environment pass exports with `--include-internal --include-proofs` and adds every reference; live test |
| R3 | "Corpus mode can certify" | per-module attributes make it unsound | trim refused unless `--whole-project` and `--single-environment` (caller statements); test `per_module_attributes_refuse_the_trim` |
| R4 | "A lying or broken verifier can promote" | not found: crash, no rows, non-list, `sorryAx`, not promoted, swapped rows, duplicate rows, other class, missing axiom list, wrong universe count all promote nothing | tests `rows_are_judged_fail_closed`, `verifier_failures_and_bad_rows_promote_nothing` |
| R5 | "If the verifier promotes everything, an attributed or used declaration is removed" | not found (gate holds); mutation: disabling the attribute gate fails the test; the live test also failed when run on a binary built with that mutation | test `trim_gate_holds_even_when_the_verifier_promotes_everything` |
| R6 | "A tainted representative hides clean duplicates" | the representative prefers census-clean members (`s0clean` over `s0`) | as designed |
| R7 | "Dossier and inputs can drift" | inputs hashed before and after the read (`input-changed-during-audit`); shards checked against the sync store's SHA-256; receipt hashes every file; old dossier removed before a run | tests check every receipt hash |
| R8 | "`verify_replay.py` runs as a module" | REFUTED: it had no `__main__`, `python -m` exited silently | new entrypoint `aleph_ir.entrypoints.verify_replay_cli` |

## 5. Test results (CHECKED)

| Command | Result |
|---|---|
| `cargo test -j 2` (src/alephir, debug) | 189 passed, 0 failed (lib 103, was 96: +7 `domain::audit`; new r13 5; other suites unchanged) |
| `python3 -m unittest discover -s tests -t .` (Lean 4.35 on `PATH`, Lake targets built) | 785 run (233 s; +8 `test_phase08_audit_live`), OK: 0 failures, 0 errors, skipped 5, expected failures 1 (same skips and expected failure as Phase 07) |

New tests: `domain::audit` 7 unit tests; `tests/r13_phase08_audit.rs` 5 CLI tests (frozen export, fake verifiers); `test_phase08_audit_live.py` 8 tests (live Lake build, export, Lean replay).

## 6. Not done (OPEN)

- Universe-permuted duplicates (`pairEq`/`pairEq'`) are never promoted: the `rfl` check uses one parameter order. A permutation-aware check is OPEN.
- A duplicate whose kept twin is tainted, or whose clean twin is the removed side, is never promoted (the replayed `rfl` theorem inherits the taint); replacing a `sorry` proof by a clean duplicate is not offered.
- `--project` needs every import on the olean root: projects with Lake package dependencies (Mathlib) fail to export (same limit as Phase 05 `export-pool`); no extra `LEAN_PATH` flag yet.
- Module names that need guillemets (`Aleph.«0.0.0.0.1.Mark»`) may be refused by the verifier's name validator: the replay is then `unavailable` and nothing is promoted (fail closed).
- The final-environment pass is a second full export with proofs: cost equals one export of the project. Not benchmarked at scale.
- Q3 (distinct constructions) and Q6 (subsumption) are not answered by v1 (TARGET 009).
- Retiring the Python duplicates, Windows live run, `AlephIR/Pilot/Bridge.lean:63:6`, `NormalFormsCore.lean:228`: unchanged.

## Phase 09 handoff

- `aleph-ir audit` gives Phase 09 replay-verified duplicate clusters and syntactic-lead clusters in `audit.json` (`clusters[].status`, `clusters[].verdicts`), with the replay rows in `replay/rows.json`.
- `application::normal_forms_op::audit_scan` reads a corpus once and returns normal forms, census inputs and per-declaration audit facts.
- The live acceptance fixture is `src/alephir/tests/fixtures/phase08/project`; rebuild with `lake build` (no dependencies).
