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

## 2. The two broad workflow families

These are **broad families, not an exhaustive execution semantics**.
Within and across them the census shows materially different shapes:
self-critique runs make multiple model calls; direct/control arms run
with no independent host check; the pre-dispatch refusal
(`model_control_20261110`) dispatched no call at all — and, as an
exception to the usual custody shape, that run has **no ledger of
calls**, only its `run.json`; typed planning has deterministic-replay
and live arms. Stage status by family:

| Stage | Track A | Track B |
|---|---|---|
| request / red | mandatory | mandatory |
| model call / implementation | conditional (absent in pre-dispatch refusal) | mandatory |
| host check / mutation kill | optional (absent in direct/ungated arms) | mandatory for mutation-tested status |
| ledger / stage logs | mandatory, except the pre-dispatch refusal above | mandatory |
| run record + hash / final green | mandatory | mandatory |


### Track A — Pilot / Host-Checked Loop (broad family, `observed`)

```
request -> response -> host_check (matrix / charpoly / artifact validation)
        -> sqlite ledger -> run.json + run.sha256
```

- The host check is a named, registered checker (e.g.
  `registered_qm_native_charpoly_v1`), not the model's self-report; its
  result is recorded in `host_checks.json` beside the calls.
- The terminal status is a **typed outcome**, one of `completed`,
  `certificate_refused`, `representation_refused`, `admission_failure`,
  `artifact_validation_failure`. A refusal is a recorded, hashed run
  with a `run.sha256` like any other run — with one observed exception
  to the fuller custody shape: the pre-dispatch `admission_failure`
  run has no ledger of calls, because no call was dispatched.
- Checked and ungated/direct arms are run side by side as controls; in
  this corpus the checked arms are exactly where the refusals occur
  (both `hamiltonian_pilot` checked arms refused on representation; the
  ungated arms completed). All 23 records are unscored, so the only
  defensible conclusion is that the checked arms exhibited *different
  terminal behaviour*. Nothing here establishes correct discrimination,
  improved accuracy, or successful checker behaviour: a checker that
  refused every correct candidate would show the same distribution.
  True/false acceptance and true/false refusal were not measured.

### Track B — Mutation-Gated Contract Loop (broad family, `observed` / `finite check`)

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
2. **Mutation-tested status requires mutation evidence** (`finite
   check`, Track B). A guard claiming mutation-tested status must have
   a corresponding recorded mutation kill, with a named mutation,
   selector test, expected failure and restoration evidence. Guard
   validity can have other forms of evidence — a proof, exhaustive
   finite verification, independent implementation comparison — and a
   mutation kill can in principle fire for reasons unrelated to the
   intended guard semantics; mutation testing is an evidence class,
   not the definition of a valid guard. The guards that actually killed mutations
   in these run sets: `nonzero_slot_shift`, `inventory_type_guard`,
   `step_guard`, `unguarded_operation_lookup`, `body_byte_binding_guard`,
   `external_digest_guard`, `nested_colour_key_equality`,
   `array_recursion`, `duplicate_guard`, `single_hit_bound`,
   `task_subject_guard` — plus, in the same sets, `object_recursion`,
   `persona_detection`, `raw_digest`, `schema_digest`, `executor_digest`,
   `wire_unknown_field_guard`, `suppress_actual_finding`, and the
   typed-workflow entry-boundary / negative-verdict / source-pin
   controls. (This list is the corpus's mutation-tested set; it is not
   a list of all valid guards — see the lesson statement above.)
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

## 4. Lean 4 — repaired formalization and the D1–D7 items

**Repair note (PR #2020 review, REQUEST CHANGES).** The v1 algebra's
single `seq` was semantically wrong as a general sequencing: it
satisfied `seq witnessed unknown = witnessed`, losing an unresolved
obligation. The repair distinguishes three operations with explicit
contracts, indexes outcomes by demand, and demotes the unindexed
algebra to a lossy summary. All of it is in
`lean/WorkflowSkeleton.lean`:

- `WorkflowOutcome.agg` — **evidence aggregation** (the v1 table,
  retained under its true name): refusal > witnessed > unknown >
  absence. Answers "does any witness exist / was anything refused?"
  It is lossy and **must not authorize completion**.
- `WorkflowOutcome.obl` — **required-obligation composition**:
  refusal > unknown > witnessed > absence. A composite is discharged
  only if every component is (`obl_discharged`); `certifiedAbsence`
  is a two-sided unit (`obl_unit_left/right`, digest item D1);
  associative (`obl_assoc`).
- `WorkflowOutcome.seqExec` — **sequential execution**: a refused or
  unknown left step absorbs; a discharged left step yields the right
  outcome (`seqExec_of_discharged`); associative.
- `DemandOutcome D = D → WorkflowOutcome` and `summarize` (fold `obl`
  over a *stated* demand list). A summary is a forgetful projection:
  `summarize_omits_demand` shows two assignments with equal summaries
  over `[candidate]` differing on `verification`;
  `counterexample_two_demands` shows a witness for one demand does
  not discharge an unknown for another;
  `summarize_two_demands_absence` shows a certified-absence summary
  is scoped to exactly its listed demands.
- Finite counterexamples as theorems:
  `counterexample_witnessed_candidate_unknown_verification`
  (`agg` = witnessed, `obl` = `seqExec` = unknown),
  `counterexample_two_refusals` (first refusal wins; the second kind
  is unrecoverable from the composite),
  `counterexample_local_success_global_unresolved`,
  `planning_pipeline_unresolved_verification`.
- `guardedGraft` is a **guarded composition primitive** (guard false
  → `none`; success preserves root output; conjunction law
  `guardedGraft_and`, item D2). It is not a formalization of mutation
  testing.
- `MutationKill` (item D3) is the separate mutation-evidence
  contract: baseline pass, mutation fail, restored pass, and
  `restored = original`, with `MutationKill.sensitive` and a finite
  guard-removal instance (`mutationKill_guard_removed`). A kill
  establishes sensitivity of one named suite to one named mutation —
  nothing more.

D4–D7, completed as finite models/contracts with their fences kept:

| # | Item | What was added | What it does not establish |
|---|---|---|---|
| D4 | Host-checker correctness | `hostCheck2x2` / `hostCheck_sound` / `hostCheck_refuses_wrong_det`: a finite model of the host-check contract (acceptance *defined* as the exact trace/determinant equalities for 2×2 integer matrices, so acceptance implies the equalities) | Anything about the actual Rust/Python charpoly or matrix checkers, which have no Lean owner here. Their correctness remains an open obligation. |
| D5 | Ledger/receipt binding | `toyDigest`, `ReceiptBinding`, `receiptBinding_of_recompute`, `no_binding_of_digest_mismatch`: the binding *shape* (a receipt binds exactly when its recorded digest recomputes from the payload) | SHA-256 custody of real `run.json` records. The toy digest is a stand-in; no Lean SHA-256 owner is claimed, and binding says nothing about a status's correctness. |
| D6 | Planning-DAG instances | `planning_pipeline_unresolved_verification` (3-stage pipeline over `Fin 3`; unknown verification ⇒ unknown summary) and `summarize_deterministic` | A semantics for the real `typed_planning_v1` / `typed_workflow` systems; this is a finite instance on their shape. |
| D7 | YAML uniqueness | `keysUnique`, `keysUnique_iff` (acceptance ↔ `List.Nodup`), positive and duplicate negative controls | Anything about the real YAML loader; this formalizes the guard shape behind `nested_colour_key_equality`. |

**Verification (assembled closure, this VM).** The delivered file was
built with its full import closure — `OmegaEngine.Moscow.Operads`
(6 modules + barrel, from GitHub main), `Ana054Operads.Crosswalk`,
`Ana054Operads.PlanarGraftSystem`, `Ana054Operads.SymmetricOperadSpec`
— in a scratch Lake project using the `Ana054Operads.*` module layout
that PR #2014 establishes, Lean 4.35.0:
`lake build Ana054Operads.WorkflowSkeleton Ana054Operads.AxiomAudit`
→ **exit 0** (11 jobs). `#print axioms` for all 35 new theorems:
`[propext]` or *no axioms*, in every case ⊆ {propext, Quot.sound},
zero `sorryAx`, zero custom axioms. This is an assembled-closure
check, not a build of the repo's own `fm/lean` project: PR #2020's
branch still carries the flat `lean/` layout from main, and the
registered-environment run belongs after the #2014 rebase (see §6).
An exhaustive Python truth-table check of the three operations,
including a negative control that the v1 operation fails the `obl`
contract, is at `docs/workflow_outcome_truth_table_check.py`
(run: exit 0, `RESULT: PASS`; negative control: v1 `seq` fails with
exactly the two unknown-promotion failures).

## 6. Remaining obligations

- **Merge order / integration:** PR #2014 first (its own review
  permitting), then rebase this PR onto its `lean/Ana054Operads/`
  layout, move `WorkflowSkeleton.lean` there, register it in
  `fm/lean/lakefile.toml`, and re-run the targeted build in the
  registered environment. Until then the flat-layout files in this PR
  and #2014's renamed files must not both land.
- **Assembled-folder census:** the `docs/operads_workflows/` total of
  465 files still requires a census on Jeremy's box (device offline
  from this VM during both passes).
- **Real checker correctness (D4 residue):** the Track A charpoly /
  matrix host checkers and the Track B suites have no Lean owners;
  their correctness is not established by the finite models here.
- **Claim-ID coordination:** this PR's claims were renumbered from
  `ANA054-C37`–`C40` to `ANA005-WF01`–`WF06` because PR #2014's ledger
  already allocates `ANA005-C37`–`C49` for its own claims.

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
