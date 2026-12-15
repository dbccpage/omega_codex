# PHASE2

**AuthorityEffect:** None.  
**status:** Epic index only. No file in either tree has been reviewed by this document.  
**Pinned commit:** `276b6705a345e82c8777e9afe91464195a54b075` on `origin/main`.  
**Counts:** `git ls-tree -r` at that commit. These are historical baseline counts, not current main counts. P2-E00 selects an immutable source snapshot S0, records review outputs separately, and measures a source-path/blob delta to current main. A review-only commit does not invalidate unchanged source evidence.

This file is the review protocol and the epic index for two trees:

- `experiments/anomalon/omega_engine_moscow`
- `code/rust`

It is not `phase2_research_design.md`. That older note scopes `experiments/pfp/` and `experiments/woland/`. It stays where it is.

Writing this file does not review a file, does not add a test, does not archive a path, and does not open a wave. `WOLAND_RETINUE_DONE.md` and `WOLAND_RETINUE_TEST_PLAN.json` stay as they are. W-000 through W-029 stay closed. Their probes are prior evidence. They are not coverage of these trees.

A later sprint still starts only when Jeremy names one `wave_id`. The ledger and the JSON change together before anyone runs that wave. One bounded family epic is one later session. P2-E00 partitions every oversized epic into disjoint manageable subfamilies; a parent epic is not one session.

## What this file supports

- A census protocol that gives every tracked file in the two trees one row.
- An ordered epic index whose path lists are disjoint.
- The exit condition for calling the retinue fully tested, to be met by later named epics, not by this file.

## What this file does not support

- A claim that any file was read, classified, or tested for PHASE2.
- A W-RUN certificate. `w_run_certificate` stays false.
- Permission to archive, to restore, to repeat `live_remainder_20261213`, or to call a model.
- Permission to add a version after v013. The four questions are not answered here.
- A second Woland implementation. Admitted behavior attaches to `src/omega_engine/woland` or to the existing mechanism the row names. `src/rust/omega_engine/woland_v013` is not a live path.

## Narrowest claim

At `276b6705a3`, the two trees contain 53,181 tracked paths. This file names the epics that would review them. The review has not started.

## Next test

`P2-E00` reruns the census at the commit Jeremy names and writes no dispositions.

## Measured scope

| Tree | Tracked paths |
|---|---:|
| `experiments/anomalon/omega_engine_moscow` | 46,376 |
| `code/rust` | 6,805 |
| Both | 53,181 |

Moscow directories:

| Directory | Tracked paths |
|---|---:|
| `symbol_game/` | 14,295 |
| `pfp/` | 11,287 |
| `govt/` | 10,269 |
| `omega_engine/` | 2,709 |
| `operads/` | 2,416 |
| `woland/` | 1,344 |
| `operations/` | 1,233 |
| `agents/` | 948 |
| `eis/` | 505 |
| `cogops/` | 488 |
| `applications/` | 378 |
| `pciv/` | 276 |
| `os/` | 133 |
| root files | 42 |
| `tests/` | 37 |
| `analyze_routine/` | 15, before this file |
| `woland_v0001/contracts.py` | 1 |

`code/rust` directories and root files:

| Path | Tracked paths |
|---|---:|
| `math/` | 2,119 |
| `checks/` | 1,038 |
| `core/` | 1,035 |
| `sciences/` | 783 |
| `wdp/` | 429 |
| `protocol/` | 344 |
| `runtime/` | 232 |
| `tests/` | 200 |
| `cognitive_warfare/` | 165 |
| `autop/` | 78 |
| `atpu/` | 65 |
| `solvers/` | 61 |
| `lggr/` | 57 |
| `functional/` | 52 |
| `presentation/` | 20 |
| `tools/` | 19 |
| `historical/` | 15 |
| root files | 12 |
| `code_manipulation/` | 12 |
| `governance/` | 11 |
| `po/` | 11 |
| `auth_incompleteness/` | 10 |
| `three_role_gate/` | 8 |
| `omega_engine/` | 7 |
| `divergence/` | 7 |
| `_licenses/` | 4 |
| `variety_fisher/` | 4 |
| `genesis_tm/` | 3 |
| `variety_graph/` | 3 |
| `spine/` | 1 |

The root files under `code/rust` are `.gitkeep`, `ARCHITECTURE.md`, `Cargo.lock`, `Cargo.toml`, `Makefile`, `build.rs`, `comparison_propagation.rs`, `inventory.jsonl`, `lggr_recovery.rs`, `lib.rs`, `reconstruction_certificate.rs`, and `rust_file_inventory.md`.

One tree sits outside both URLs. PHASE2 cites it and does not absorb it. `src/rust`, including `woland_v013`, was removed from the repo root:

| Path | Tracked paths | Role |
|---|---:|---|
| `src/rust/omega_engine/woland_v013` | 0 | Removed from the repo root with `src/rust`. The live Woland crate is `src/omega_engine/woland`. |
| `src/omega_engine/woland` | 6 | W-RUN gate crate. Not a second Woland. |

## Archive gap

`experiments/anomalon/omega_engine_moscow/_archive` has 0 tracked paths at this commit.

An earlier count at `0c84e97ee1` found 155 tracked paths there. Current `main` deleted them:

- `#1335` deletes `_archive/woland_versions`
- `#1336` deletes `_archive/woland_v001_v012`
- `#1337` deletes `_archive/wave0_v13`

`analyze_routine/w-000-receipt.json`, `w-001-v012-archive.json`, and `w-014-archive.json` are still tracked. The ledger still describes those archive trees, and it still describes `wave1_v13` (4,363), `wave2_v13` (10,613), and `live_remainder_20261213` (31,488). Those three larger trees are not this git commit. `P2-E16` records the contradiction. It does not restore the files and it does not invent the missing ones.

## What a review row is

Every tracked source path in the two trees at S0 gets one custody row. Generated files and math crates are not exempt. Administrative outputs of this review (PHASE2, phase2 records, Wave 1 distillation outputs) have explicit inventory/exclusion entries, not recursive review obligations. The census retains exact path, Git object/mode, byte size, SHA-256, modality, family and lineage; unavailable objects and unsupported modes are explicit residuals.

A later epic writes rows under `analyze_routine/phase2/records/`, one JSONL file per epic. This document does not create those files.

Fields:

| Field | Required content |
|---|---|
| `path` | Repo path at the pinned commit. |
| `byte_size` | Size of the blob. |
| `sha256` | Hash of the blob bytes. |
| `kind` | `source`, `test`, `doc`, `generated-template`, `fixture`, `receipt`, or `catalog`. |
| `what` | One sentence, or `matches template T` plus the diff from that template. |
| `why` | A caller, or `no live caller found`. |
| `disposition` | One of the six values below. |
| `test` | An existing command, the test a later named wave would add, or the census check. |
| `negative_control` | The observation that fails the row. |
| `blocker` | Empty, or the named obstruction. AuthorityEffect is a blocker when a path could set it. |

Dispositions:

| Value | Meaning |
|---|---|
| `ADMIT` | The retinue owns this behavior and a later wave must test it. The row names why the retinue owns it. |
| `PORT` | The retinue calls it. The owner stays. The owner is named. |
| `DUPLICATE` | The survivor is named. The row is not a second implementation. |
| `OUT` | Another owner is named. The retinue does not call it. |
| `CUSTODY` | Bytes only. No behavior is claimed. |
| `DROP` | The near miss that fails if someone relies on it is named. |

`code/rust` defaults to `OUT` unless the census finds a caller from `woland_v013`, from `src/omega_engine/woland`, or from an `ADMIT` or `PORT` Moscow file. The row still records the caller search, including transitive imports, Cargo features, registered ports, native dispatch, runtime configuration and tests. Unresolved dynamic edges and conditional/test-only callers remain explicit. No found caller is provisional evidence, not proof of irrelevance; later changed dependencies trigger affected-row revalidation.

Generated copies, especially the `govt` contract families, are one template review plus a hash-membership row for every instance. The membership row is the review of that file. Unique files get their own what, why, disposition, and test.

The shape of a row, not a census result:

```json
{
  "path": "experiments/anomalon/omega_engine_moscow/analyze_routine/PHASE2.md",
  "byte_size": 0,
  "sha256": "",
  "kind": "doc",
  "what": "Epic index and review protocol. It reviews no file.",
  "why": "Named by the PHASE2 planning session. No retinue caller.",
  "disposition": "OUT",
  "owner": "planning",
  "test": "A later census fails if this path is missing or if its bytes change without a new row.",
  "negative_control": "Reading this file as a passing review, as a W-RUN certificate, or as an archive authorization is a failure.",
  "blocker": ""
}
```

`P2-E03` replaces the empty size and hash when it reviews this path.

## What fully tested means

This file does not claim that state. The epic program reaches it only when all of these are true:

- One current row exists for every tracked path in the two trees.
- Every `ADMIT` and `PORT` row points to a named mechanism and its behavioral contract. Each distinct admitted mechanism has an executed positive example and discriminating negative control, including relevant template parameter checks; shared behavior may reference the same receipt.
- Every `OUT`, `CUSTODY`, `DROP`, and `DUPLICATE` row is checked by hash; duplicate rows also identify the survivor and verify the equivalence claimed. Changed source bytes invalidate the affected review, not every historical record.
- Admitted behavior is attached to `woland_v013` or to the existing mechanism the row names.
- AuthorityEffect stays None.
- `w_run_certificate` stays false.
- No archive move has been made.
- No model has been called.

The swarm remains one of seven components and consumes ports. Sibling owners stay owners: pfp, operads, eis, pciv, os, and cogops. `PORT` is the fit when the swarm calls a sibling. `ADMIT` requires a reason the retinue must own that behavior.

Stage lists stay unmerged. The seven-act perimeter, OEARS, Teamwork, and the 22-role roster are separate lists. A row that identifies two of them is a failure.

`woland/002_first_consolidation.md` and `woland/003_kwik_kwio_and_matryoshka_design.md` stay outside extraction. A row may cite them. A row may not extract them into an admitted behavior.

## Epic order

`P2-E00` is first. It blocks every other epic. After it publishes disjoint path lists, Jeremy can name one family epic at a time. `P2-E14` and `P2-E15` are parents. Their children are added to this file only after `P2-E00` names real subtrees. `P2-E23` is last. There is no `P2-E24` and no `P2-E25`.

| Epic | Paths | Tracked paths | Job |
|---|---|---:|---|
| P2-E00 | both trees | 53,181 | Census: path, size, sha256, kind guess, duplicate hashes, template clusters, and a caller index against `woland_v013` and `src/omega_engine/woland`. Record the archive gap. No dispositions. |
| P2-E01 | Moscow root files | 42 | What each root note claims, which claim W-000 through W-029 already used, and which claims have no file. Includes `phase2_research_design.md` as a prior plan with a different scope. |
| P2-E02 | `woland/`, `woland_v0001/contracts.py` | 1,345 | Retinue docs, contracts, and the swarm definition. Includes `canonical_json_dumps`. `adversary_swarm._digest` still uses `json.dumps` and stays outstanding. |
| P2-E03 | `tests/`, `analyze_routine/` | 52, plus this file | Map every existing test to the mechanism it executes. Do not rewrite W-015 through W-028. `T-W-RUN-023` stays blocked: live provider mode is not authorized. This file is a plan, not a runner. |
| P2-E04 | `omega_engine/` | 2,709 | Run reports, novella, and trace. W-017's `project_run_reports` is one probe. Do not invent `project_dda`, `project_ugt`, or `project_uns`. |
| P2-E05 | `os/` | 133 | Purity versus correctness. The textbook sentence stays at the archive path the W-018 test already reads, if that path is still in git. If the deletion removed it, the row says so. |
| P2-E06 | `cogops/` | 488 | Prompt, packet, stage, and mode stay separate. W-019 is the probe, not the family. |
| P2-E07 | `pciv/` | 276 | Seal and Merkle. W-020 is the probe. |
| P2-E08 | `eis/` | 505 | Kill condition and the human-promotion firewall. W-021 is the probe. |
| P2-E09 | `operads/` | 2,416 | Split source from receipt warehouses before judging. W-022 is the probe. |
| P2-E10 | `govt/` | 10,269 | Template census for generated contracts. Unique council and quorum behavior gets full rows. W-024 is the probe. Find the W-023 `anacouncils` prefix. It is not a top-level directory. |
| P2-E11 | `operations/` | 1,233 | Custody and replay. W-025 is the probe. |
| P2-E12 | `applications/` | 378 | Map `anomalon_web`, `prompt_workbench_bench`, and the WDP product tests. W-026 added no retinue row. This file does not add one. |
| P2-E13 | `agents/` | 948 | `_ic` warehouse. W-029 added no retinue row. Default `CUSTODY` unless a file is a swarm input contract. |
| P2-E14 | `pfp/` | 11,287 | Parent only. Children come from the P2-E00 subdirectory list. W-027's Kleene logic and `decide_k` are not this family. `research_engine.route()` stays unexecuted until the pinned 19L57G1 vendor is present. Do not clone it for this index. |
| P2-E15 | `symbol_game/` | 14,295 | Parent only. W-028's `d_1(u_0(x)) == x` is not this family. |
| P2-E16 | `_archive/` | 0 | Confirm the absence. Record `#1335`, `#1336`, and `#1337` against the ledger and the three remaining archive JSON receipts. Do not restore. |
| P2-E17 | `code/rust/omega_engine` | 7 | Operad files the swarm cites. `PORT` only where a caller exists. |
| P2-E18 | `code/rust/wdp` | 429 | DDC tape rules are the cited port. Alphabet `{E, R, C, I, Λ, D, M, T}`. The rest of the crate is `OUT` unless a retinue caller exists. |
| P2-E19 | `code/rust/protocol`, `code/rust/runtime` | 576 | Sandbox fail-closed and the symbol host. Boundary review. |
| P2-E20 | `governance`, `three_role_gate`, `auth_incompleteness`, `po` | 40 | Authority-adjacent. A `PORT` row shows AuthorityEffect stays None. |
| P2-E21 | `code/rust/core` | 1,035 | Find Woland-named files, including `enforcement_governance_woland.rs`. The rest is `OUT` unless a caller exists. |
| P2-E22 | remaining `code/rust` | 4,718 | `math`, `checks`, `sciences`, `cognitive_warfare`, `autop`, `atpu`, `solvers`, `lggr`, `functional`, `presentation`, `tools`, `code_manipulation`, `divergence`, `variety_fisher`, `variety_graph`, `genesis_tm`, `spine`, `tests`, `_licenses`, `historical`, and the 12 root files. Caller-search rows. Default `OUT`. |
| P2-E23 | seam | 0 | After the rows exist, list three sets: already covered by `woland_v013` or a passing family probe, admitted but untested, and ported. That list is the input a later named wave would register. This file does not mark those tests passing. |

Path counts for P2-E02, P2-E03, P2-E19, P2-E20, and P2-E22 are sums of the directory table above. P2-E00 recomputes them before any disposition is written. P2-E03's historical count of 52 excludes the new administrative plan and review outputs. P2-E00 records those separately and computes the current partition.

## P2-E14 and P2-E15 children

P2-E00 put `pfp/` under `anomalon_main`. The live owner is `omega_engine_pfp`. The census subdirectories are `controllers`, `convergence`, `documentation`, `documentation_integrity`, `domain`, `entrypoints`, `experiments`, `fixtures`, `infrastructure`, `packet_schemas`, `regimes`, `scripts`, `tests`, `type_register`, `use_cases`, and `workflows`. `research_engine.route()` is not executed. The 19L57G1 vendor is not cloned. W-027's Kleene logic and `decide_k` stay outside this family.

P2-E00's `symbol_game/` children were `workflows`, `dag`, `pfp`, `operads`, `pfp_lab`, `_images`, `tests`, `pfp_core`, `pfp_data`, `lggr`, and `contracts`. Those Moscow paths are absent and are not restored. The live crate is `src/omega_engine/symbol_game`. W-028's `d_1(u_0(x)) == x` stays outside this family.

## P2-E20 through P2-E23

P2-E20 is the 40 tracked files under `code/rust/governance`, `code/rust/three_role_gate`, `code/rust/auth_incompleteness`, and `code/rust/po`. No caller in `woland_v013`, `src/omega_engine/woland`, or an ADMIT or PORT Moscow path was found, so there is no PORT row. The sources that speak authority say AuthorityEffect is None.

P2-E21 is `code/rust/core`, 1035 files. The only Woland-named file is `contracts/enforcement_governance_woland.rs`. `Woland::enforce` returns `AuthorityViolation`. `src/omega_engine/contracts` has a separate copy and does not call this file. The row stays OUT. The other files stay OUT.

P2-E22 is the remaining `code/rust` files. The table's historical count is 4,718. These rows cover the 4703 paths the census rule assigns now. `historical/` is absent. No Rust caller was found. `src/omega_engine/woland/claim_terms.rs` cites `code/rust/checks/checks_g03/src/claim_terms.rs` in a port comment. That path is not in the tree. The live file is `code/rust/checks/checks_g03/claim_terms.rs`, and its row is OUT. The citation is not a caller.

P2-E23 lists three sets: the `woland_v013` source inventory and paths associated with the historically reported W-017 family probe, the admitted files without an associated behavior test in the selected records, and the four existing PORT rows. This file does not mark those tests passing. There is no P2-E24.

The E20–E23 census and byte-match evidence are bound to source commit `186d52096e3dfb5383019b4554cdafd9840278f9` (recorded in `p2_e23_seam.json`); later changes to HEAD are not changes to this historical manifest. Replaying the hash checks requires that Git commit and its blobs locally available. The named source/caller spot checks in E20–E22 still examine HEAD. OUT is a conservative scope disposition, not a proof of absence of transitive callers: the executable checks inspect selected source strings and named grep targets, not an exhaustive call graph. The seam does not establish per-file behavior coverage or semantic equivalence of ports. No current system or republication certification follows.

## P2-E10 through P2-E19 rows

P2-E16 already had its row. P2-E12 through P2-E19 already had family probes. The custody rows for P2-E10, P2-E11, P2-E12, P2-E13, P2-E14, P2-E15, P2-E17, P2-E18, and P2-E19 are the records those epics still owed. Hashes are the S0 blobs at `276b6705a345e82c8777e9afe91464195a54b075`. A `DUPLICATE` row names one live path whose Git object equals that blob. No `ADMIT` row was added. No `PORT` row was added. `p2_e23_seam.json` is unchanged. `w_run_certificate` stays false. This is not a PASS.

| Epic | Rows | Result |
|---|---:|---|
| P2-E10 | 10269 | 10240 `DUPLICATE` of `omega_engine_government`; 29 `OUT` |
| P2-E11 | 1233 | 794 `DUPLICATE` of `omega_engine_operations`; 439 `OUT` |
| P2-E12 | 378 | 373 `DUPLICATE` of `omega_engine_applications`; 5 `OUT` |
| P2-E13 | 948 | 948 `CUSTODY` |
| P2-E14 | 11287 | 11281 `DUPLICATE` of `omega_engine_pfp`; 6 `OUT` |
| P2-E15 | 14295 | 14295 `OUT`. The Moscow tree is absent. The row does not claim `src/omega_engine/symbol_game` has the same bytes. |
| P2-E17 | 7 | 7 `OUT`. `omega_moscow_operads` has no caller in `woland_v013` or `src/omega_engine/woland`. |
| P2-E18 | 429 | 429 `OUT`. `tape_rules` has no caller in those two trees. |
| P2-E19 | 576 | 576 `OUT`. `code/rust/runtime/symbol_host_runtime/lib.rs` differs at HEAD from the S0 blob. The row records the S0 bytes. |

There is no P2-E24.

## Rules every later epic keeps

- Read only the paths on that epic's list.
- Do not archive a path. Do not restore a deleted archive. Do not repeat `live_remainder_20261213`.
- Do not put new Woland behavior in `analyze_routine`. Records are rows, not a runner.
- Do not edit `src/omega_engine/woland` or the W-RUN receipts.
- Do not add a version after v013.
- Do not call OpenRouter, Fugu, or any other model. `T-W-RUN-023` stays blocked.
- Do not mark a registry test `passing` from a PHASE2 row. The registry changes only when a named wave edits the ledger and the JSON together, and then runs the command.
- Do not treat a distillation JSON file as a finished Woland.
- Do not delete `anomalon/omega_engine`, `src/rust/omega_engine`, or `.agents`.

## How one epic starts

Jeremy names one epic id. That session:

1. Reads this file and the census rows `P2-E00` has already written, except when the named epic is `P2-E00` itself.
2. Writes rows only for its paths.
3. Stops. It does not open the next epic.

## Stack integration and P2-E00 acceptance

The Wave 1 L1/L2 records under `wave1_20261214/` are recovered evidence at `f3532311821e1df22418a8901ff9e5af37ba1e71`, not current executable verification or a replacement for the census. Reuse them; do not repeat extraction. Preserve contested status, contradictions, zero-byte custody and all exclusion references; check exact source and parent-ID lineage before relying on coverage. No final dispositions in E00.

Use the existing Matryoshka custody conventions, not a second distillation framework. The census must produce an immutable source manifest, exact duplicate/template membership, source-delta and Wave 1 crosswalk, dependency edge provenance (including unresolved edges), candidate mechanism index with source and evidence references, bounded disjoint epic partitions, and a compact verification receipt. Retain the original historical counts; report actual measured counts and unresolved items separately. Attach tests to behavior rather than duplicating them for every generated file. Treat fictional or harmful material as non-operational archival material; do not promote it to executable instructions.

Historical passing receipts are not current replay: the v013 historical compatibility test and W-018/W-025 textbook checks refer to deleted archive paths. Record missing current dependencies with historical commit/blob references where available; do not restore archives or rewrite previous PASS records. Distinguish current replayability from historical execution.

E23 is the integration design handoff, not a completed engine. It maps the admitted mechanisms to intake, diagnosis, routing, construction, independent evaluation, immunity, governance, persistence and termination under existing ownership; actual construction and system verification are separately named work. No new wave or version is opened by this plan. P2-E00 stops after its census, crosswalk, partition and receipt; Jeremy names the next epic. W-RUN remains blocked and its certificate false.
