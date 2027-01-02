# Operads Workflows — Skeleton Digest

**AuthorityEffect:** None.
**Scope:** a quick, disciplined review of the 20 workflow folders assembled
under `docs/operads_workflows/` in Jeremy's Windows workspace
(`c:\Users\a343o\source\repos\omega_codex_1`), extracting (1) the process
skeletons actually run, and (2) concrete lessons for
`operad_system_specification.md`, `paper.md` / `paper_claim_ledger.md`, and
`lean/`.
**Evidence classes:** `observed` (run records read, not recomputed) /
`finite check` (a named checker or mutation control recorded in the run
set) / `kernel-checked Lean` (only where a Lean run is reported below,
with its exact scope).

## Source and census fence — read this first

The assembled `docs/operads_workflows/` folder itself is **not on GitHub
main** (checked at main head `7c5829a8a`, 2027-01-01: `docs/` holds six
files and no such subfolder) and Jeremy's Windows device was offline from
this VM, so the assembled folder's stated total of **465 files was not
directly recounted here**. This census was instead run deterministically
(Python, `os.walk` + `json.load` on every `run.json`) over the canonical
source trees those 20 folders were assembled from, in the local clone at
head `d2b79bee`:

- Track A folders are byte-for-byte the folders under
  `experiments/omega_engine/operads/` — names match exactly, 166 files.
- Track B folders are groupings of the run sets under
  `omega_engine_operads/receipts/`; the table gives the source path(s)
  and the source file count for each. Source counts for the two
  multi-seat runs (`oewas007_20261010`, `oewas009_20261011`) cover the
  whole run set, which is larger than any single workflow folder
  assembled from it, so Track B source counts do **not** sum to the
  assembled folder's remainder (465 − 166 = 299). Reconciling the
  assembled folder's exact per-folder counts requires one census run on
  Jeremy's box; that is an open obligation, not a discrepancy in the
  skeletons below, which are read from the runs themselves.

No file under the source trees was modified or deleted by this review.

## 1. Twenty-folder census

### Track A — pilot / control folders (`.json` / `.sqlite3` / `.sha256`)

23 `run.json` records in total. Every record's `accuracy_status` is
`unscored_no_evaluator_feedback` — no run in this track was scored by an
evaluator, and nothing below upgrades that. Statuses observed:
`completed` ×15, `representation_refused` ×3, `artifact_validation_failure`
×3, `certificate_refused` ×1, `admission_failure` ×1.

| Folder | Files (source) | Process skeleton | Observed refusal / outcome | Key artifacts |
|---|---|---|---|---|
| `00_self_critique` | 7 | request → response ×2 → ledger → run record | `completed` | `000/001.request/response.json`, `ledger.sqlite3`, `run.json`, `run.sha256` |
| `charpoly_pilot` | 19 | request → response → host charpoly check → ledger → run record, in `00_checked` vs `01_ungated` arms | `00_checked`: `certificate_refused` (host check: `certificate_accepted: false`, `artifact_errors.charpoly: UNACCEPTED_OR_MISSING`, all obligations uncertified); `01_ungated`: `completed` | `calls/*.charpoly_check.json`, `host_checks.json`, `ledger.sqlite3`, `run.sha256` |
| `hamiltonian_large_model` | 20 | three arms: checked / host-matrix / direct | `representation_refused` (checked arm), `completed` ×2 | `calls/*.matrix_check.json`, `host_checks.json`, ledgers |
| `hamiltonian_pilot` | 57 | eight arms: checked ×2, direct ×2, ungated ×2, host-matrix ×2 | `representation_refused` ×2 (both checked arms), `completed` ×6 | per-arm `calls/`, `host_checks.json`, `ledger.sqlite3` |
| `length_control` | 5 | single direct run (length control) | `completed` | request/response, ledger, run record |
| `model_control_20261110` | 3 | prepared dispatch, never dispatched | `admission_failure` — call record: `dispatched: false`, "Previous prepared dispatch must not be overwritten" | `run.json` only (no ledger of calls) |
| `model_control_repaired_20261110` | 5 | single direct run after the repair | `completed` | request/response, ledger, run record |
| `pilot_20261110` | 36 | five arms: direct, rational blind/fixed/visible panels, self-critique | `completed` ×2; `artifact_validation_failure` ×3 (all three rational-panel arms) | per-arm calls + ledgers, run records |
| `section_control` | 14 | section-allocated single run | `completed` | request/response, ledger, run record |

### Track B — typed-contract / mutation folders (`.log`)

| Folder | Source in `omega_engine_operads/receipts/` | Files (source) | Process skeleton | Mutation / guard targets observed |
|---|---|---|---|---|
| `life_cycle_evidence` | loose set `oewas_native_lifecycle_evidence_20261010*` | 19 | red → minimal green → bound green → extended green → final green; bound restored green | `schema_digest`, `executor_digest` mutations (both exit 101, bytes restored) |
| `oewas_002_20261010` | dir `oewas_002_20261010/` + loose set `oewas_002_workflow_20261010*` | 109 | red → green → 4 mutation kills → native / native recovery → regression → final green | `step_guard_bypass`, `unguarded_operation_lookup`, `inventory_type_guard_removed`, `nonzero_slot_shift_removed` (all restored) |
| `oewas007_20261010` | dir `oewas007_20261010/` (seats: azazello, koroviev, planning, planning_default_ic) | 502 (whole run set) | per-seat red/green pairs, bypass controls, final handoff | `collector_locator_bypass`, `discovery_dedup_bypass`; canonical-defaults and canonical-runtime-binding red→green pairs |
| `oewas009_20261011` | dir `oewas009_20261011/` (azazello, hella, koroviev) | 186 (whole run set) | red/green command pairs with named mutants, SHA256SUMS custody | `decision_binding_mutant`, `foreign_task_mutant`, `gate_injection_red`, native-adapter / native-composition pairs |
| `raw_ingress` | loose set `oewas_006_raw_ingress_20261010*` (+ `oewas_001_ingress_20261010.json`) | 18 | preflight → red → green → 5 mutation kills → clippy → final green | `duplicate_guard`, `object_recursion`, `array_recursion`, `persona_detection`, `raw_digest` (all exit 101, bytes restored) |
| `typed_contract_audit` | dir `typed_contract_audit_20261010/` | 40 | initial API red → minimal green → mutation kills → restored green → final bounded green (+ final bypass re-checks) | `suppress_actual_finding`, `bypass_external_digest_guard`, `bypass_task_subject_guard`, `bypass_single_hit_bound` (each: assertion failure observed, exit 1) |
| `typed_contracts` | dir `typed_contracts_20261010/` (+ `cli/`, `independent/`) | 137 | compiler red → compiler green → controls → acceptance A/B → final controls; custody + preservation records | `wire_unknown_field_guard`, `body_byte_binding_guard` (mutation records: expected refusal assertion failed under mutation; exact bytes restored) |
| `typed_planning_v1` | dir `typed_planning_v1/` | 17 | deterministic replay arm + live arm (one call, budget ledger) | no mutation set; fixtures/replay/report records |
| `typed_workflow` | dir `typed_workflow_20261010/` (`application/`) | 49 | first red → first green → controls → body-binding green → final green / lint | mutation records: entry boundary, negative verdict, source pin, body binding |
| `unique_yaml_20261010` | dir `unique_yaml_20261010/` (+ `independent/`) | 27 | red → minimal green → expanded green → bypass controls → restored green | `all_declaration_loads_bypass`, `nested_colour_key_equality_bypass` |
| `workflow_unknown_type` | no standalone source folder found; the matching source records are the `wire_unknown_field_guard.*.log` pair inside `typed_contracts_20261010/` | 2 (matching source files) | unknown-field / unknown-type guard: a wire record carrying an undeclared field is refused | `wire_unknown_field_guard` — see also `typed_contracts` above. Fence: whether the assembled folder holds more than this pair was not verified (see census fence). |

## 2. The two canonical process skeletons

### Track A — Pilot / Host-Checked Loop (`observed`)

```
request -> response -> host_check (matrix / charpoly / artifact validation)
        -> sqlite ledger -> run.json + run.sha256
```

- The host check is a named, registered checker (e.g.
  `registered_qm_native_charpoly_v1`), not the model's self-report; its
  result is recorded in `host_checks.json` beside the calls.
- The terminal status is a **typed outcome**, one of `completed`,
  `certificate_refused`, `representation_refused`, `admission_failure`,
  `artifact_validation_failure`. A refusal is a recorded, hashed run —
  it has a ledger and a `run.sha256` like any other run.
- Checked and ungated/direct arms are run side by side as controls; in
  this corpus the checked arms are exactly where the refusals occur
  (both `hamiltonian_pilot` checked arms refused on representation; the
  ungated arms completed), which is the control working, not failing.

### Track B — Mutation-Gated Contract Loop (`observed` / `finite check`)

```
Red -> Minimal Green -> Guard / Mutation Kill -> Restored Green -> Final Green
```

- Every stage is a named log (often with `.stdout.log` / `.stderr.log`
  and a JSON twin), SHA-pinned in the run's mutation/receipt records.
- A mutation kill is recorded with the exact source span replaced, the
  selector test, the expected failure (exit 101 in the Rust sets, exit 1
  in the pytest sets), and `restored` / restored-SHA fields showing the
  original bytes back in place before Restored Green.
- Final Green is a separate stage from Restored Green: the suite is run
  again after restoration, and several sets re-run the bypass controls
  at the end (`final_bypass_*` in `typed_contract_audit`).

## 3. Reusable operad lessons

Evidence tags are per lesson; all are `observed` in the run records
unless marked `finite check`.

1. **Typed refusals are first-class values** (`observed`, Track A).
   `certificate_refused`, `representation_refused`, `admission_failure`
   and `artifact_validation_failure` are distinct terminal statuses with
   full custody (ledger + hash). They are never conflated with each
   other, with absence of a record, or with `completed`. This is the
   empirical basis for the Lean `RefusalKind` / `WorkflowOutcome`
   algebra in `lean/WorkflowSkeleton.lean`.
2. **A guard is only real if a mutation kill is recorded for it**
   (`finite check`, Track B). The guards that actually killed mutations
   in these run sets: `nonzero_slot_shift`, `inventory_type_guard`,
   `step_guard`, `unguarded_operation_lookup`, `body_byte_binding_guard`,
   `external_digest_guard`, `nested_colour_key_equality`,
   `array_recursion`, `duplicate_guard`, `single_hit_bound`,
   `task_subject_guard` — plus, in the same sets, `object_recursion`,
   `persona_detection`, `raw_digest`, `schema_digest`, `executor_digest`,
   `wire_unknown_field_guard`, `suppress_actual_finding`, and the
   typed-workflow entry-boundary / negative-verdict / source-pin
   controls. A guard with no kill record is, by this corpus's own
   standard, an untested claim.
3. **Digests bind bytes, not intentions** (`observed`). Mutation records
   carry before / mutated / restored SHA-256 for the exact source file;
   lifecycle evidence distinguishes schema digest from executor digest
   and kills each separately. A digest field that is merely present
   (e.g. a canonical-zero schema digest) does not count as executable
   evidence — that is exactly the `schema_digest` mutation.
4. **Restoration is part of the test** (`observed`). Every mutation
   record closes with restored bytes (or it does not close); Restored
   Green and Final Green are separate stages, so a suite that is green
   only while mutated, or only before mutation, is caught.
5. **The checker is never the model** (`observed`, Track A). Host checks
   are registered native checkers; the contract the model answered under
   states its own limits ("finite successes never prove a universal
   equation"; "missing, unsupported, malformed and resource-exhausted
   evidence never certifies an obligation"). `accuracy_status` stayed
   `unscored_no_evaluator_feedback` on all 23 Track A records.
6. **Unknown type / unknown field is a refusal, not a coercion**
   (`finite check`). The `wire_unknown_field_guard` mutation record:
   removing the guard makes the expected refusal assertion fail —
   records carrying undeclared fields must be refused, never silently
   promoted or coerced.
7. **Admission can fail before any call exists** (`observed`).
   `model_control_20261110` recorded `admission_failure` with
   `dispatched: false`; the repaired rerun completed. A pre-dispatch
   refusal is a legitimate terminal outcome of the loop, not an error
   to be retried away.

## 4. Lean 4 candidates

Implemented in this pass — `lean/WorkflowSkeleton.lean`:

| # | Item | Lean declarations | Verification status |
|---|---|---|---|
| L1 | Track A fail-closed outcome algebra | `RefusalKind`, `WorkflowOutcome`, `WorkflowOutcome.seq`, `seq_refused_left`, `seq_refused_right`, `seq_never_promotes_unknown_to_absence`, `seq_assoc` | **Verified in isolation**: Lean 4.35.0, exit 0, `#print axioms` = `[propext]` for all four theorems, on a copy of the file without the `PlanarGraftSystem` import and without Track B. The delivered file as a whole was **not** kernel-checked on this VM (see below). |
| L2 | Track B guarded graft invariant over `PlanarGraftSystem` | `guardedGraft`, `guardedGraft_none_of_guard_false`, `guardedGraft_output`, and `moscowGuardedGraft` (instantiation on `moscowPlanarGraftSystem`) | **Not kernel-checked on this VM**: `lean WorkflowSkeleton.lean` exits 1 with `unknown module prefix 'Ana054Operads'` — `Ana054Operads.PlanarGraftSystem` is staged under `atlas/ANA-005-OPERADS/lean/`, is not registered in `fm/lean/lakefile.toml`, and no olean for it (or for `OmegaEngine.Moscow.Operads`) exists on this VM's `LEAN_PATH`. The two proofs are short and use only `S.output_graft`; they still require a real run on a box with the Moscow closure built before any `kernel-checked Lean` claim is made. |

Deferred obligations (not implemented, not claimed):

| # | Candidate | Why deferred |
|---|---|---|
| D1 | Unit laws for `WorkflowOutcome.seq` (`certifiedAbsence` as two-sided unit) and `witnessed`/`unknown` interaction table as separate named theorems | Provable by the same case split; left out to keep this pass to the two commissioned items. |
| D2 | Guard conjunction / guard composition law for `guardedGraft` (a graft guarded twice = graft guarded by `&&`) | Needs the L2 check to land first. |
| D3 | A Lean predicate for "mutation kill" (guard removal changes the outcome on a named input) | Requires a model of the guarded operation's behaviour under guard replacement, not just its type. |
| D4 | Host-check correctness for the charpoly / matrix checkers (Track A) | The checkers are native Rust/Python artefacts; no Lean owner exists to bind to. |
| D5 | Receipt / ledger binding: `run.json` + `run.sha256` + sqlite ledger as a Lean-checked custody statement | No checker exists for the ledger format; a shape record would not establish custody (authority follows an actual checker). |
| D6 | Typed-planning DAG semantics (`typed_planning_v1`, `typed_workflow`) as graft-system instances | The planning runs are replay/live records, not a stated algebra; mapping them onto `PlanarGraftSystem` is a design decision for Jeremy. |
| D7 | YAML uniqueness (`nested_colour_key_equality`, duplicate-declaration loads) as a Lean finite check | Finite and feasible, but it formalizes the YAML loader's contract, which lives outside the Lean owners. |

## 5. What this digest does not establish

- Observed logs do not show general operad soundness, totality, or
  correctness of any workflow system beyond the runs recorded.
- A recorded mutation kill shows that one named test went red under one
  named mutation, on the recorded bytes. It does not show the guard is
  correct, complete, or the only guard on that path.
- Track A host checks certify only what their checkers check: the
  charpoly host check itself records `final_answer_certified: false`
  and all obligations uncertified on the refused run.
- The assembled-folder file total (465) and the `workflow_unknown_type`
  folder's full contents were not verified from this VM (census fence,
  above).
