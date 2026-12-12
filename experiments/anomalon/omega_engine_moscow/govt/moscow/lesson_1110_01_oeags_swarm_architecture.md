# Video Storyboard: Lesson 1110 01 Oeags Swarm Architecture Walkthrough

AuthorityEffect: None.

**Target Duration:** `120s`  
**Format:** 1080p 60fps / 940x580 Dark-Mode Canvas  
**Voiceover Style:** Concise, mathematically precise, zero hype. Ready for spoken voiceover recording.

---

## Scene Breakdown

| Scene | Timestamp | Visual Cue / On-Screen Action | Voiceover Script | Epistemic Target |
| :--- | :--- | :--- | :--- | :--- |
| **01** | `0:00 - 0:30` | `013_oegov` `worktree_allocator.py` and `merge_mutex.py`. A missing epoch, a path on main, or a path in use is refused. A dirty teardown is blocked. A second acquire raises `MergeMutexHeldError`. The bout stays in `woland_stage` on `018_oeos`. | "OEGOV lesson 1110.01 is worktree isolation and a merge mutex. A missing epoch, a path on main, or a path already in use is refused. A dirty tree is not removed. A second acquire is refused, including after the lease expires. An exclusive path lease is not a shared lease. This is not an OEPFP residual, an OEEIS admission, or the OEWOLAND bout. The bout stays in OEWOLAND. Host effects stay on OEOS." | `[Declared]` |
| **02** | `0:30 - 1:00` | Code editor highlighting key data structures and function calls. | "We examine the discrete carrier structures and transformation rules governing this stage." | `[Executed]` |
| **03** | `1:00 - 1:30` | Terminal output executing the falsifier test and counterexample assertions. | "We verify fail-closed boundary assertions against invalid inputs." | `[Tested]` |
| **04** | `1:30 - 2:00` | Summary view linking concept page to companion laboratory notebook. | "Launch the companion laboratory notebook to execute environment preflights and verify assertions." | `[Pinned]` |

---

## Joint route

Scene 01 names the two seams. This section names the typed folders. `AuthorityEffect: None`. The concept page still names `omega_engine_governance/swarm_control/` and 21 swarm laws ([`lesson_1110_01_oeags_swarm_architecture.md`](../concepts/lesson_1110_01_oeags_swarm_architecture.md)). That folder is absent. These records are not evidence the swarm is operational ([`README.md`](../../../README.md)).

**OEGOV** (`013_oegov/`) keeps allocation in [`worktree_allocator.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/infrastructure/swarm_control/worktree_allocator.py). `WorktreeRegistry.allocate` raises `AllocatorError` with `MISSING_EPOCH_SHA`, `EPOCH_NOT_ON_ORIGIN_MAIN`, `MAIN_IS_LEDGER`, `WORKTREE_ID_EXISTS`, or `WORKTREE_PATH_IN_USE`. It stores a record. It does not call git. [`teardown`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/infrastructure/swarm_control/worktree_teardown.py) returns `DIRTY_WORKTREE_BLOCKED` when the tree is dirty and `force` is false. `force` true returns `FORCE_USED_HUMAN_ONLY`.

[`PathLeaseRegistry.grant`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/domain/swarm_control/path_lease_registry.py) returns `LeaseDenied` with residual `SHARED_RESOURCE_REQUIRED` when paths overlap. [`SwarmController.request_path_lease`](../../../../../../omega_engine_governance/controllers/swarm_controller.py) returns `INVALID_EXCLUSIVE_FLAG` when `exclusive` is not a bool, and `SHARED_LEASE_UNSUPPORTED` when it is false. [`MergeMutexState.acquire`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/domain/swarm_control/merge_mutex.py) raises `MergeMutexHeldError` while a token is held, and again when the token has expired until `recover_stale_mutex` is called. The default ttl is `300.0`. [`abbreviations.yaml`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_governance/anomalon_councils/documentation/abbreviations.yaml) binds `OEAGS` as the governance swarm. That binding is not this allocator.

1. **OEPFP** (`proposal_fidelity_protocol_pfp/education/004_oepfp/`) measures. An allocator residual is not that measurement. **OEEIS** (`proposal_fidelity_protocol_pfp/education/009_oeeis/`) admits (`proposal_fidelity_protocol_pfp/education/009_oeeis/curriculum/520_eis_levels/scripts/lesson_520_09_external_admission_boundary.md`). A conflict-graph status is not that admission.
2. **OEWAS** (`proposal_fidelity_protocol_pfp/education/008_oeop/`) compiles the plan (`proposal_fidelity_protocol_pfp/education/008_oeop/curriculum/900_was_operad_foundations/scripts/lesson_900_01_was_operadic_foundations.md`). **OEWOLAND** (`011_oewoland/`) runs the bout ([`lesson_1200_01_woland_dialectic_architecture.md`](../../../../011_oewoland/curriculum/1200_woland_retinue_swarm_foundations/scripts/lesson_1200_01_woland_dialectic_architecture.md)). A merge mutex is not the bout. **OEPCIV** does not own this allocator.
3. The bout occurs in **OEWOLAND** ([`woland_stage/README.md`](../../../../woland_stage/README.md)). **OEOS** implements `HostPortV1` under that arena ([`018_oeos/README.md`](../../../../018_oeos/README.md)). the city production modules do not import the operating system. This mutex does not either.

## Technical Recording Notes
1. Render accompanying diagram SVG in dark-mode (940x580) before live capture.
2. Execute notebook code cells live in terminal or headless environment to capture exact stdout.
3. Adhere strictly to the voiceover script pacing (120s target).
