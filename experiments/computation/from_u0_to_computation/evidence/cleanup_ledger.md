# Milestone M1 Cleanup Ledger

- **Generated (UTC):** `2026-11-24T01:14:00Z`
- **`origin/main` SHA:** `d023168a7ae5dd27ca54a8a3a3f08b3fe89d5640`
- **Repository Checkout:** `C:/Users/a343o/.gemini/antigravity/worktrees/omega_codex/omega_codex_atlas_integration`

## Summary Counts

| Category | Count |
|---|---|
| `worktrees_removed` | 14 |
| `worktrees_pruned_or_verified_absent` | 3 |
| `worktrees_preserved` | 8 |
| `worktrees_created` | 1 |
| `worktrees_post_total` | 9 |
| `local_branches_pre_total` | 200 |
| `local_branches_deleted` | 171 |
| `local_branches_deleted_via_d` | 150 |
| `local_branches_deleted_via_D` | 21 |
| `local_branches_preserved` | 29 |
| `local_branches_created` | 1 |
| `local_branches_post_total` | 30 |
| `remote_refs_pre_total` | 14 |
| `remote_branches_deleted` | 7 |
| `remote_refs_preserved` | 7 |
| `remote_refs_post_total` | 7 |
| `open_prs_count` | 3 |

## 1. Created Clean Feature Worktree & Branch

- **Worktree Path:** `C:\Users\a343o\.gemini\antigravity\worktrees\omega_codex\from_u0_to_computation`
- **Branch:** `feat/computation-road-from-u0-paper` (tracks `origin/main`)
- **HEAD SHA:** `d023168a7ae5dd27ca54a8a3a3f08b3fe89d5640`
- **`HEAD == origin/main`:** `True`
- **`git status --short` clean:** `True`

## 2. Removed Worktrees (14)

| # | Worktree Path | Branch | SHA | Justification |
|---|---|---|---|---|
| 1 | `C:/Users/a343o/.codex/worktrees/3ec1/omega_codex` | `refs/heads/codex/qm-path-integral-projection` | `429a35415080212b9cc6be43bb8ec418d56662be` | Clean, HEAD ancestor of origin/main (PR #507 merged); removed via git worktree remove (no --force) |
| 2 | `C:/Users/a343o/.codex/worktrees/5091/omega_codex` | `detached` | `753265f6cb4bb30e7b029aafcdd4adbc9f59a1a0` | Clean, detached HEAD ancestor of origin/main (PR #519 merged); removed via git worktree remove (no --force) |
| 3 | `C:/Users/a343o/.codex/worktrees/6fd4/omega_codex` | `detached` | `858c6e12d60c8a2311cbe9c687799860455fcf4c` | Clean, detached HEAD ancestor of origin/main (PR #459 merged); removed via git worktree remove (no --force) |
| 4 | `C:/Users/a343o/.codex/worktrees/atlas-515-integration/omega_codex` | `refs/heads/codex/review-532` | `f9b085c5e57e29d7ab7733dd74dba42ed698ea95` | Clean, HEAD ancestor of origin/main (PR #532 merged); removed via git worktree remove (no --force) |
| 5 | `C:/Users/a343o/.codex/worktrees/c3b9/omega_codex` | `detached` | `c8f34250dbecbbf874fa3607fbe7fcb5a8b69c0e` | Clean, detached HEAD ancestor of origin/main (PR #425 merged); removed via git worktree remove (no --force) |
| 6 | `C:/Users/a343o/.codex/worktrees/db07/omega_codex` | `detached` | `dd49bc46ad0239e27ee3f5e761a0576c586af03c` | Clean, detached HEAD ancestor of origin/main (PR #513 merged); removed via git worktree remove (no --force) |
| 7 | `C:/Users/a343o/.codex/worktrees/f6b7/omega_codex` | `refs/heads/codex/review-515-atlas` | `dc646cae7cd56b3d05b6841a853d721386d43128` | Clean, HEAD ancestor of origin/main (PR #516 merged); removed via git worktree remove (no --force) |
| 8 | `C:/Users/a343o/.codex/worktrees/r/omega_codex` | `detached` | `6f8176fce8f812bd6bdcff199dd4d135203d664e` | Clean, detached HEAD ancestor of origin/main (PR #533 ancestor); removed via git worktree remove (no --force) |
| 9 | `C:/Users/a343o/.codex/worktrees/swarm3-relocation/omega_codex` | `refs/heads/codex/relocate-swarm3` | `ed44b2bf09d8ab817499d7b51202bd91d4005e05` | Clean, HEAD ancestor of origin/main (PR #387 merged); removed via git worktree remove (no --force) |
| 10 | `C:/Users/a343o/.gemini/antigravity/worktrees/omega_codex/replace_boost_omega_packets` | `refs/heads/replace_boost_omega_packets` | `2dde08f2fc4ff1ddf02a123af4591cc4730a64c4` | Clean, HEAD ancestor of origin/main (idle since 2026-11-22); removed via git worktree remove (no --force) |
| 11 | `C:/Users/a343o/.gemini/antigravity/worktrees/omega_codex/witnessed_difference_erasure` | `refs/heads/feat/witnessed-difference-erasure` | `546ce811b7b6873f67209927e3616a3dabd48608` | Clean, HEAD ancestor of origin/main (PR #526 merged); removed via git worktree remove (no --force) |
| 12 | `C:/Users/a343o/source/repos/omega_codex/.agents/worktrees/campaign-m5-m7` | `refs/heads/campaign/rust-migration-m5-m7` | `7a4429c994312286c7bf54132ee286469fcee816` | Clean, HEAD ancestor of origin/main (PR #516 merged); removed via git worktree remove (no --force) |
| 13 | `C:/Users/a343o/source/repos/omega_codex/.agents/worktrees/chalmers-plan` | `detached` | `b55840202b0d3ef483c2fa7d2fc59edf8c45a982` | Clean, detached HEAD ancestor of origin/main (PR #517 merged); removed via git worktree remove (no --force) |
| 14 | `C:/Users/a343o/source/repos/omega_codex/.agents/worktrees/pr516-review` | `refs/heads/feat/pr516-review-and-governance-records` | `b2f2bc3ef341363ca2a1d4aaeddf805de863a1f1` | Clean, HEAD ancestor of origin/main (PR #525 merged); removed via git worktree remove (no --force) |

## 3. Pruned / Verified-Absent Missing Worktrees (3)

| # | Worktree Path | Branch | SHA | Action | Justification |
|---|---|---|---|---|---|
| 1 | `C:/Users/a343o/source/repos/omega_codex/.agents/worktrees/w1-gate0` | `refs/heads/codex/hypothesis-h-review` | `3e90a25916e767fce67c7f5412a5094cf721d313` | `PRUNED_VERIFIED_ABSENT` | Directory missing; Explorer 1 flagged prunable (PR #371 merged); already absent from .git/worktrees at Step 1; git worktree prune -v exited 0; branch deleted |
| 2 | `C:/Users/a343o/source/repos/omega_codex/.agents/worktrees/w1-t2-lorentz` | `refs/heads/feat/discharge-owe-11000` | `3133ab2abc94473f341c7bdaed04e60379fb6135` | `PRUNED_VERIFIED_ABSENT` | Directory missing; Explorer 1 flagged prunable (ancestor of origin/main); already absent from .git/worktrees at Step 1; git worktree prune -v exited 0; branch deleted |
| 3 | `C:/Users/a343o/source/repos/omega_codex/.agents/worktrees/tfqm-rust-ingest` | `refs/heads/feat/ingest-tfqm-rust-code` | `89183091c9923adc762f6b0541453bb698895642` | `PRUNED_METADATA_ONLY_BRANCH_PRESERVED` | Directory missing; Explorer 1 flagged prunable metadata; already absent from .git/worktrees at Step 1; git worktree prune -v exited 0; branch feat/ingest-tfqm-rust-code PRESERVED (2 unmerged commits) |

## 4. Preserved Worktrees (8)

| # | Worktree Path | Branch | SHA | Clean | Justification |
|---|---|---|---|---|---|
| 1 | `C:/Users/a343o/source/repos/omega_codex` | `refs/heads/main` | `d023168a7ae5dd27ca54a8a3a3f08b3fe89d5640` | `False` | Primary repo checkout on main (synced to origin/main d023168a7ae5); never touched |
| 2 | `C:/Users/a343o/.codex/worktrees/2661/omega_codex` | `refs/heads/codex/owe10-actual-state-realization` | `cb6c5f298154d7af588a67f7db94a15546ff66a8` | `False` | Dirty WIP worktree (codex/owe10-actual-state-realization); preserved |
| 3 | `C:/Users/a343o/.gemini/antigravity/worktrees/8318c817-b28f-437a-b632-5cda9fee7b30/swarm-m3-7f86b7b5` | `refs/heads/feat/chalmers-m3-unified-carrier-pi` | `bd05281515bb3ed90ef521f7bade329554f02745` | `True` | Recent active Chalmers M3 session worktree; preserved |
| 4 | `C:/Users/a343o/.gemini/antigravity/worktrees/omega_codex/chalmers_monograph_swarm_waves` | `refs/heads/chalmers_monograph_swarm_waves` | `bd05281515bb3ed90ef521f7bade329554f02745` | `True` | Recent active Chalmers session worktree; preserved |
| 5 | `C:/Users/a343o/.gemini/antigravity/worktrees/omega_codex/omega_codex_atlas_integration` | `refs/heads/omega_codex_atlas_integration` | `2dde08f2fc4ff1ddf02a123af4591cc4730a64c4` | `True` | Current active chat workspace (omega_codex_atlas_integration); preserved |
| 6 | `C:/Users/a343o/source/repos/omega_codex/.agents/worktrees/golden-rust-taxonomy` | `refs/heads/feat/golden-rust-slice3` | `9774a3bcb5d53e8401f7145599ac9412be8f7735` | `False` | Dirty worktree + active cargo/rustc build (feat/golden-rust-slice3); preserved |
| 7 | `C:/Users/a343o/source/repos/omega_codex/.agents/worktrees/m7-p1-baseline` | `refs/heads/m7/p1-baseline` | `f85642887f0f9f2aacb27dcc8cb8dd49421daff1` | `True` | Unmerged WIP commit f85642887f0f (m7/p1-baseline); preserved |
| 8 | `C:/Users/a343o/source/repos/omega_codex/.agents/worktrees/m7-p1-e2e` | `refs/heads/m7/p1-e2e` | `5cd3b03416cf32105fcaef87035013b86d15e339` | `True` | Unmerged WIP commit 5cd3b03416cf (m7/p1-e2e); preserved |

## 5. Removed Remote Branches (7)

| # | Remote Branch | SHA | Justification |
|---|---|---|---|
| 1 | `origin/claude/project-thread-zogdrj` | `215907d7779a45aea8e9842c869dae8299d4ac8b` | Ancestor of origin/main; deleted via git push origin --delete |
| 2 | `origin/codex/agent-2-glyph-catalog-base` | `fb15c5fde6de270820a39884238cce07d50f4d9a` | Staging branch for merged PR #482; deleted via git push origin --delete |
| 3 | `origin/codex/agent-3-grade-one-final` | `ee28dcd0a20eb2c9ad2a833e27ac82f633a59de9` | Ancestor of origin/main (PR #468 merged); deleted via git push origin --delete |
| 4 | `origin/codex/agent-3-grade-one-remaining` | `1422fe4f7e025f17b0fd727347c5f38e6a23616e` | Squash-merged PR #465; deleted via git push origin --delete |
| 5 | `origin/codex/atlas-archive-layers` | `660b59a4e2018c6b18e9ed03dade4613d8ec1ed1` | Ancestor of origin/main (PR #310 merged); deleted via git push origin --delete |
| 6 | `origin/feat/add-fugu-folder` | `f9fcdb57c9543467dfd9ff359d87c39428347c49` | Squash-merged PR #508; deleted via git push origin --delete |
| 7 | `origin/feat/chalmers-m3-unified-carrier-pi` | `95f9ec336bd139c2e8961eca221ea3f5fd660a9f` | Ancestor of origin/main (95f9ec336); deleted via git push origin --delete (local worktree/branch preserved) |

## 6. Preserved Remote Refs (7 = `origin` HEAD + 6 Branches)

| # | Remote Ref | Category | SHA | Justification |
|---|---|---|---|---|
| 1 | `origin` | `SYMREF_HEAD` | `d023168a7ae5dd27ca54a8a3a3f08b3fe89d5640` | Remote HEAD symbolic ref tracking origin/main |
| 2 | `origin/codex/lggr-volume-i-f2-activation` | `HOLD_REVIEW` | `79ee79b056903d6a3ab08639c0ca713ff6c6aad3` | Unmerged commit 79ee79b05; target paths absent at exact paths on origin/main; held per guardrail |
| 3 | `origin/codex/tfqm-dag-migration` | `HOLD_REVIEW` | `b3f0d69ddf679527b97a3919e26a599b54a0a114` | 12 unmerged commits (b3f0d69dd); ops/tfqm_migration/checkpoint.json absent on origin/main; held per guardrail |
| 4 | `origin/dependabot/npm_and_yarn/apps/codex_reader/web/echarts-6.1.0` | `OPEN_PR_536` | `5b78056ec0dec693562e749e09a621ff07f276d8` | Active open Dependabot PR #536; preserved |
| 5 | `origin/dependabot/npm_and_yarn/apps/codex_reader/web/multi-29fc28c206` | `OPEN_PR_538` | `da82c48117329483ae1a078cb71c75b81780493a` | Active open Dependabot PR #538; preserved |
| 6 | `origin/dependabot/npm_and_yarn/apps/codex_reader/web/multi-5cd834bfe7` | `OPEN_PR_539` | `44614c584ee31188f8c73ac09e828a334676ea59` | Active open Dependabot PR #539; preserved |
| 7 | `origin/main` | `MUST_PRESERVE` | `d023168a7ae5dd27ca54a8a3a3f08b3fe89d5640` | Default mainline branch |

## 7. Preserved Local Branches (29)

| # | Branch | Category | SHA | Justification |
|---|---|---|---|---|
| 1 | `chalmers_monograph_swarm_waves` | `MUST_PRESERVE` | `bd05281515bb3ed90ef521f7bade329554f02745` | Checked out in preserved worktree C:/Users/a343o/.gemini/antigravity/worktrees/omega_codex/chalmers_monograph_swarm_waves |
| 2 | `codex/cw-m17-m23-m30-astra` | `HOLD_REVIEW` | `5bda69ac26fe381b0b552b5a53534b5d26d6e133` | HOLD_REVIEW: 1 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 3 | `codex/finite-spine-census` | `MUST_PRESERVE` | `a5f372a64f5bab60e8f841c4d520b90867f6658f` | Explicitly preserved per dispatch guardrail (PR #534 merged) |
| 4 | `codex/owe10-actual-state-realization` | `MUST_PRESERVE` | `cb6c5f298154d7af588a67f7db94a15546ff66a8` | Checked out in preserved worktree C:/Users/a343o/.codex/worktrees/2661/omega_codex |
| 5 | `codex/primary-wip-preserved-20261120` | `MUST_PRESERVE` | `0aa138209f072acd860761108d67a556006a0864` | Unmerged local WIP/ingest/backup commits (3 unmerged commit(s)) |
| 6 | `codex/review-all-353` | `HOLD_REVIEW` | `d80d6664f335f47b3dc3a39fffcd67fecec976c2` | HOLD_REVIEW: 1 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 7 | `codex/review-all-354` | `HOLD_REVIEW` | `24cd2b020520f84e6ce89f25eb4c45108dca821d` | HOLD_REVIEW: 1 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 8 | `feat/chalmers-m3-unified-carrier-pi` | `MUST_PRESERVE` | `bd05281515bb3ed90ef521f7bade329554f02745` | Checked out in preserved worktree C:/Users/a343o/.gemini/antigravity/worktrees/8318c817-b28f-437a-b632-5cda9fee7b30/swarm-m3-7f86b7b5 |
| 9 | `feat/golden-rust-slice3` | `MUST_PRESERVE` | `9774a3bcb5d53e8401f7145599ac9412be8f7735` | Checked out in preserved worktree C:/Users/a343o/source/repos/omega_codex/.agents/worktrees/golden-rust-taxonomy |
| 10 | `feat/ingest-tfqm-rust-code` | `MUST_PRESERVE` | `89183091c9923adc762f6b0541453bb698895642` | Checked out in preserved worktree C:/Users/a343o/source/repos/omega_codex/.agents/worktrees/tfqm-rust-ingest |
| 11 | `m4-gr` | `HOLD_REVIEW` | `c865dfc76b7d61692ee0b3166999769b31dc2170` | HOLD_REVIEW: 3 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 12 | `m4-lggr` | `HOLD_REVIEW` | `a0f5d8d12b0dc467064ceb06d5b5918f7c5273a5` | HOLD_REVIEW: 3 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 13 | `m4-majorana` | `HOLD_REVIEW` | `a45361b97beee02b7706da89c57340e3530ee4c8` | HOLD_REVIEW: 2 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 14 | `m4-sheaf` | `HOLD_REVIEW` | `d5ed3c7434865a7ac207f34ac42e23d4fb26998e` | HOLD_REVIEW: 5 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 15 | `m4-solvers` | `HOLD_REVIEW` | `528ff1f2828de8149a36860dc08250f9f9fd7c41` | HOLD_REVIEW: 4 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 16 | `m7/p1-baseline` | `MUST_PRESERVE` | `f85642887f0f9f2aacb27dcc8cb8dd49421daff1` | Checked out in preserved worktree C:/Users/a343o/source/repos/omega_codex/.agents/worktrees/m7-p1-baseline |
| 17 | `m7/p1-e2e` | `MUST_PRESERVE` | `5cd3b03416cf32105fcaef87035013b86d15e339` | Checked out in preserved worktree C:/Users/a343o/source/repos/omega_codex/.agents/worktrees/m7-p1-e2e |
| 18 | `main` | `MUST_PRESERVE` | `d023168a7ae5dd27ca54a8a3a3f08b3fe89d5640` | Primary mainline local branch checked out at C:/Users/a343o/source/repos/omega_codex (excluded from git_inventory.json safe_local_names per critical guardrail) |
| 19 | `omega_codex_atlas_integration` | `MUST_PRESERVE` | `2dde08f2fc4ff1ddf02a123af4591cc4730a64c4` | Checked out in preserved worktree C:/Users/a343o/.gemini/antigravity/worktrees/omega_codex/omega_codex_atlas_integration |
| 20 | `pr64-merge` | `HOLD_REVIEW` | `f74273753c8486d2eb4dce4aa526a72d48e6e059` | HOLD_REVIEW: 2 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 21 | `subagent-DAG-and-Hygiene-Challenger-2-for-M4-wave-teamwork-challenger-95ba4c8b` | `HOLD_REVIEW` | `03c9a30c1000621b2a5cae345fd5bdacc988d81e` | HOLD_REVIEW: 2 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 22 | `subagent-E2E-Iter-3-Source-Inventory-Fixer-teamwork-test-writer-9b582006` | `HOLD_REVIEW` | `ac11c0e3513584f520c77d89d4106ad23969f98e` | HOLD_REVIEW: 1 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 23 | `subagent-E2E-Remediation-Test-Writer-teamwork-test-writer-388fcf47` | `HOLD_REVIEW` | `85758b746c88ce5ff48808219786d650b18a52e1` | HOLD_REVIEW: 1 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 24 | `subagent-E2E-Suite-Test-Writer-teamwork-test-writer-313892ff` | `HOLD_REVIEW` | `1f761b579d47875451a118236d327603e19c5015` | HOLD_REVIEW: 1 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 25 | `subagent-Forensic-Auditor-for-M4-verification-wave-teamwork-auditor-a80928fa` | `HOLD_REVIEW` | `03c9a30c1000621b2a5cae345fd5bdacc988d81e` | HOLD_REVIEW: 2 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 26 | `subagent-M5-Explorer-Callers-Manifests-teamwork-explorer-f7cc12f4` | `HOLD_REVIEW` | `03c9a30c1000621b2a5cae345fd5bdacc988d81e` | HOLD_REVIEW: 2 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 27 | `subagent-M5-Explorer-Omega-QED-teamwork-explorer-8584de13` | `HOLD_REVIEW` | `03c9a30c1000621b2a5cae345fd5bdacc988d81e` | HOLD_REVIEW: 2 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 28 | `subagent-M5-Explorer-Quantum-Physics-teamwork-explorer-08874ba9` | `HOLD_REVIEW` | `03c9a30c1000621b2a5cae345fd5bdacc988d81e` | HOLD_REVIEW: 2 unmerged commit(s) not matched verbatim in origin/main; held conservatively |
| 29 | `wip/pre-stage0-backup-2026-11-18` | `MUST_PRESERVE` | `13fd38a72d0b7c590301cc9eb4541fb96be45d4c` | Unmerged local WIP/ingest/backup commits (1 unmerged commit(s)) |

## 8. Removed Local Branches (171 = 150 `-d` + 21 `-D`)

| # | Branch | Flag | Ancestor of `origin/main` | SHA | Justification |
|---|---|---|---|---|---|
| 1 | `brev_local_orthogonality_chsh` | `-d` | `True` | `9a6199e628c06f77fca7aa9ed64929b2484f94d7` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 2 | `campaign/rust-migration` | `-d` | `True` | `f39791c9869dbd06d13949d79b227b529169607c` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 3 | `campaign/rust-migration-m5-m7` | `-d` | `True` | `7a4429c994312286c7bf54132ee286469fcee816` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 4 | `chore/consolidate-atlas-and-experiments` | `-d` | `True` | `f12fe472166d2889e5f40c304c24be9bbd6fe8ed` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 5 | `claude/intelligent-stonebraker-34c0c5` | `-d` | `True` | `f6aad4e1ed9c8f56a185e360735eb2dcf16198a4` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 6 | `claude/project-thread-4h7m2a` | `-d` | `True` | `910154fbadfc1de9734452de53a3b0eb50881e88` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 7 | `claude/project-thread-ci88kr` | `-d` | `True` | `789454184212b462b2ca015ad04164fe66fa3b71` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 8 | `claude/project-thread-h2f4cs` | `-d` | `True` | `82649f955c3e5694604fd0fc0267bb1c10b9f175` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 9 | `claude/project-thread-jabxra` | `-d` | `True` | `e761e1b84b59f18d927a429e4c74a7b635b92a1a` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 10 | `claude/project-thread-q062rt` | `-d` | `True` | `37cf7f4ce3837edd5b91a40b8c2d609cc0698359` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 11 | `claude/project-thread-v2ijat` | `-d` | `True` | `46e6ce66d639da13b13ada1827e406aba9393df3` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 12 | `codex/agent-2-grade-two-native-follow-up` | `-d` | `True` | `9694a3fd3c3d6d81a1bb8b53fd43451bdca1ca07` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 13 | `codex/anomalon-paper-authoring` | `-d` | `True` | `03c4340bde6d8db726079a3b055da11fcf2573e5` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 14 | `codex/archive-cleanup` | `-d` | `True` | `5885a77acfecc1fab6490a47018d68e89f1d1cc3` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 15 | `codex/ast03-ast06-dag` | `-d` | `True` | `d88424e8517d4c5b070efb1679610cc62cbd625c` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 16 | `codex/atlas-archive-consolidation` | `-d` | `True` | `2d9cbaeb3b7393742e17dd496ad0281a4d0925a5` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 17 | `codex/atlas-ledger-heading` | `-d` | `True` | `7820fa6d7374e4e1d1498722816703645a133b3b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 18 | `codex/classical-action-full-paper` | `-d` | `True` | `245a3c538d1235f2f9640addec3c96afbcb653d3` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 19 | `codex/classical-action-wave-paper` | `-d` | `True` | `dd606c5e124f6100d9926accae7cd28f5b322070` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 20 | `codex/consolidate-gerunds-reunion-astra` | `-d` | `True` | `f002afe8920a7a2fa151f5411a3f1e33bd8b5855` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 21 | `codex/cw-m31-m35-replay-census` | `-d` | `True` | `a5ae7d6f3a438c9b739ee4aa885fdf4b84922c5a` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 22 | `codex/cw-workspace-relocation` | `-d` | `True` | `089bb55f354adc1a49ea7ab26bc88f61d8b5ff4b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 23 | `codex/derive-4305-4354` | `-d` | `True` | `d9eeaf56243e17a30d7adbc114f8ee0cc3b9e07b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 24 | `codex/expand-r2-distinction` | `-d` | `True` | `c8f34250dbecbbf874fa3607fbe7fcb5a8b69c0e` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 25 | `codex/expand-u0-floor` | `-d` | `True` | `6dab29ed3b7549e0eeea97565f05f429f3c76b46` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 26 | `codex/finite-to-continuum-monograph` | `-d` | `True` | `51525080930a09a564f55ffb8d20b60f5ff3eb82` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 27 | `codex/gerunds-compact-research-records` | `-d` | `True` | `89d49482917f2dd71230c7fa04dc7e04040895ed` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 28 | `codex/grade-one-constructive-rational-gates` | `-d` | `True` | `197f2706d89b6585a02202bebf35d808b51cabfa` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 29 | `codex/grade-two-native-follow-up` | `-d` | `True` | `9614f72dceaafb66b6efb6d018ff7d3e0db111a6` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 30 | `codex/grade-two-nine-row-follow-up` | `-d` | `True` | `ddbc085ede34d8835174b6d5d1c3e1312853810b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 31 | `codex/hypothesis-h-checked-before-lggr-relocation` | `-D` | `False` | `06fafae40781078d4a1f8ac02dbd928444c5a47f` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 32 | `codex/hypothesis-h-review` | `-d` | `True` | `3e90a25916e767fce67c7f5412a5094cf721d313` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 33 | `codex/ignore-swarm3` | `-d` | `True` | `2c5aaccb4d8b22d49780aeed7518b3486e5fc5e6` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 34 | `codex/inquiry-and-institutional-warrant` | `-d` | `True` | `c8f34250dbecbbf874fa3607fbe7fcb5a8b69c0e` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 35 | `codex/institutional-knowledge-transfer` | `-d` | `True` | `4562c2996d3d0ce892257a4d26b6da116e545540` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 36 | `codex/institutional-paper-library` | `-d` | `True` | `23a538886b165e737cd70b18775e662359e23490` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 37 | `codex/institutional-paper-synthesis` | `-d` | `True` | `e984a866590ea78719498a80f19faba967324e70` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 38 | `codex/living-decision-audit` | `-d` | `True` | `234f82d12b4bbaa94dd3c5874f29d5224025aef9` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 39 | `codex/living-decision-lamp` | `-d` | `True` | `d7de08036fa056124f484459c58d7bb01102305b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 40 | `codex/local-main-before-h-merge-20261120` | `-d` | `True` | `c5ae35bd51ae5613477a69f54187ddc81e18647b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 41 | `codex/observer-completion-warrant` | `-d` | `True` | `0504a316b94187842bee9999a80040fe7ad0ffb1` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 42 | `codex/owe-6099-child-problem-binding` | `-d` | `True` | `d21b7ec2aa44885178a9eb98f215093de36bf77e` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 43 | `codex/owe-6131-total-column-typing` | `-d` | `True` | `452d27f5acf61369990b01f734e7259745e35c57` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 44 | `codex/owe-stakes-graphs-and-presentation-identity` | `-d` | `True` | `b2888d0b1508ef9fbef61d5b2ee2a4181e88a81d` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 45 | `codex/owe08-original-terms` | `-d` | `True` | `81a3eaa6abf2066f7a0497afb35b0c51f3c00207` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 46 | `codex/owe10-fugu-review` | `-D` | `False` | `c2b2cd6e3e3423be2bd798ecc7f5e3416b331f30` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 47 | `codex/packet-first-derivations` | `-d` | `True` | `88071094e379586a2707d34142caa96729ffabad` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 48 | `codex/packet-first-preview-515-516` | `-D` | `False` | `d23b03383690e468e9fcf62783c5424e8660e4cb` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 49 | `codex/priced-reconstruction-map` | `-d` | `True` | `3ff49dd4776f90c4ec64cbbde25a2f2389403dff` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 50 | `codex/qm-path-integral-projection` | `-d` | `True` | `429a35415080212b9cc6be43bb8ec418d56662be` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 51 | `codex/qualia-qm-gr-probe` | `-d` | `True` | `74e1453099aa33a4ee5705753f5612981f696fa4` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 52 | `codex/recover-qm-gr-mind` | `-d` | `True` | `b9940a92ba48311cd3288c96d0ee9683076361ba` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 53 | `codex/register-streaming-lake-source` | `-d` | `True` | `b730528e4d604bdcfb79caf754dcb7e3f3680313` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 54 | `codex/regulate-original-mul` | `-d` | `True` | `b732473c666f3bb9219f56f54a5dc8c41487ab0b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 55 | `codex/relocate-swarm3` | `-d` | `True` | `ed44b2bf09d8ab817499d7b51202bd91d4005e05` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 56 | `codex/remove-retired-audit` | `-d` | `True` | `d9f592ff4b0fa128a7508a3eeea53550e5b2c93f` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 57 | `codex/repo-layout-cleanup` | `-d` | `True` | `e55cfa2ea2d95910bcee3c3cc44dc35905d490e7` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 58 | `codex/reunion-local-branch-inference` | `-d` | `True` | `50b20250feee3ea27acb0c5c3baa220ea89a9bd9` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 59 | `codex/reunion-paper-decision-controls` | `-d` | `True` | `83c94bf4ea508dfd299dd97f01befaf15cb82868` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 60 | `codex/reunion-shared-encounter` | `-d` | `True` | `4c431a050e9ea15f2eb504bcbd9de916af869b3c` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 61 | `codex/review-515-atlas` | `-d` | `True` | `dc646cae7cd56b3d05b6841a853d721386d43128` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 62 | `codex/review-516-migration` | `-d` | `True` | `71db2144613ca464b59cc8f8b693f344ca372bb7` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 63 | `codex/review-529-gauss` | `-d` | `True` | `c4847e622bd606c89b92ef5ded8fa3a24d76c149` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 64 | `codex/review-532` | `-d` | `True` | `f9b085c5e57e29d7ab7733dd74dba42ed698ea95` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 65 | `codex/review-integrate-354` | `-d` | `True` | `428ebb825979b143f88167336e682ea3c3c14447` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 66 | `codex/review-pr-497` | `-d` | `True` | `d6cd919759534188c03f4504316ae3e134693252` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 67 | `codex/rust-source-inventory` | `-d` | `True` | `9f7045528a01e72498c5f7076c86492edec04e80` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 68 | `codex/rust-source-layout` | `-d` | `True` | `fe587aba363fbd461b2742106107e719b806877a` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 69 | `codex/scoped-lake-source-review` | `-d` | `True` | `23b023247ee7a1caaf9e5ecbe86fac90833b9097` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 70 | `codex/tfqm-authorization-formal` | `-d` | `True` | `c86640404ab93602d1cd21e4b7c15705ea41abe4` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 71 | `codex/tfqm-authorization-replay` | `-d` | `True` | `519c863b9f9745644300cdbd90ca51ef29fb2c42` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 72 | `codex/tfqm-chsh-geometry` | `-d` | `True` | `8a0623223951cfce33bb693767380f0722560e67` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 73 | `codex/tfqm-conditional-hilbert-lift` | `-d` | `True` | `00adc35b08d9fee9e21e5b2565d426fbc99c673a` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 74 | `codex/tfqm-consolidated-atlas` | `-d` | `True` | `922bb00f5b58c7b7ca2452e2c547cb3b7789e52c` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 75 | `codex/tfqm-engine-contract-location` | `-d` | `True` | `8052a22a5dab8d1983312258a58c0325052ee840` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 76 | `codex/tfqm-engine-lie-theory` | `-d` | `True` | `e8046c7699984d5a33ff32511a7a0799d327a7bb` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 77 | `codex/tfqm-everett-archive` | `-d` | `True` | `f8c3d46126a2cac2fef6e9bff0efa935ba9abc56` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 78 | `codex/tfqm-everett-proof-sources` | `-d` | `True` | `b957a6dfb6aedaf475f092e369fcad3f9a6aaeaa` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 79 | `codex/tfqm-fermion-sign-archive` | `-d` | `True` | `b8438e65329bda582d29f2c2b76e266fa0594fe4` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 80 | `codex/tfqm-fqm-publication` | `-d` | `True` | `3e510fd3376471e38c41bcf22f153c2df3ee41d7` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 81 | `codex/tfqm-fsp-lean-receipts` | `-d` | `True` | `459ab3fa39487e2cb74eec816a50fbd51cee98d8` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 82 | `codex/tfqm-fsp-native` | `-d` | `True` | `311b559c86a6382a360e74af7c60c6757d06a027` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 83 | `codex/tfqm-genesis-import` | `-d` | `True` | `52412a99c5edf0594aaa93114e18c3836c212245` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 84 | `codex/tfqm-l1-l2-records` | `-d` | `True` | `dcbd8e481d7ba1ed4b1559dfb8f4df2bc70cdd70` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 85 | `codex/tfqm-math-slice-1` | `-d` | `True` | `71a5a938a45ab03c2da5a1f446119c50fc6dca25` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 86 | `codex/tfqm-migration-slices` | `-d` | `True` | `8827d8aa0eb5b9741389b2af7f4928335d5b7077` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 87 | `codex/tfqm-publication-witnesses` | `-d` | `True` | `cc1d933deb502a80ac404330127934bae95926cb` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 88 | `codex/tfqm-qc-viability` | `-d` | `True` | `fee36d28c2a33ddbd050a1832d3d63f30ca4c076` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 89 | `codex/tfqm-qm-question-atlas` | `-d` | `True` | `cfa7cb2126cbce3c7d05e8386a4b06ce24e02f10` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 90 | `codex/tfqm-readout-dynamics-archive` | `-d` | `True` | `22b06be938a039dc67cabfc75ec3a6c70896f687` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 91 | `codex/tfqm-rust-dump` | `-d` | `True` | `041d25fecf6a34feca4c4ccb235e48b48a0fcb27` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 92 | `codex/tfqm-rust-entrypoints` | `-D` | `False` | `ce177b1013cda9e178d8adb7de350fa9849d4017` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 93 | `codex/tfqm-rust-quality-fixtures` | `-d` | `True` | `cd092112d6dd2f964f8b1079cf6abbc16c336bf2` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 94 | `codex/tfqm-stage03-two-complexes` | `-d` | `True` | `785f3829d415aa6e062086948088045f04a4dc83` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 95 | `codex/tfqm-stage05-demand-recovery` | `-d` | `True` | `23463931c66f5e8fb1817b9ab1547b85ca68013c` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 96 | `codex/tfqm-stage05-source-records` | `-d` | `True` | `b233b08298f8b00b83180f12ef37bef91bbb5f41` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 97 | `codex/tfqm-stage07-l1-emergence` | `-d` | `True` | `30f6f1c7d8084371fadbef8e73d1f10ba7cf21c8` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 98 | `codex/tfqm-stage08-import-checks` | `-D` | `False` | `b9da93accb7c05eb8cf0d729f8555fd81c09422a` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 99 | `codex/tfqm-stage08-readout-laws` | `-D` | `False` | `ef83e3085ffb0de6a2943e3fb245607a823b95be` | Verified squash-merged into origin/main (all 2 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 100 | `codex/tfqm-stage09-finite-hilbert` | `-d` | `True` | `766165e01fdc8b67653294d8d29a182f2ad06b21` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 101 | `codex/tfqm-stage26-fermion-sign` | `-d` | `True` | `0730fe73892f5419dd121a6506fbf98dae005530` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 102 | `codex/tfqm-stage27-tensor` | `-d` | `True` | `11a5fbdfe0f04e11db9c7892c6bc8a2b4a6c19b1` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 103 | `codex/tfqm-stage28-majorana` | `-d` | `True` | `c4c42e4b421abbe05d3b3c78ee71a14c18c30f5d` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 104 | `codex/tfqm-stage29-authorization` | `-d` | `True` | `9ffc53da4eaafa9a9723ec08f749be2d860b8f5a` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 105 | `codex/tfqm-stage29-computation` | `-d` | `True` | `d1576f1af0e2528163e6648c9905606d81a9a14e` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 106 | `exp_m4_1` | `-d` | `True` | `ce8768de7dae0023c224e21f073766a4af1f4a53` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 107 | `exp_m4_2` | `-d` | `True` | `ce8768de7dae0023c224e21f073766a4af1f4a53` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 108 | `exp_m4_3` | `-d` | `True` | `ce8768de7dae0023c224e21f073766a4af1f4a53` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 109 | `feat/chalmers-m1b-split-junction` | `-d` | `True` | `c61d82688c58d35d9101d06564a1d79e234d9b70` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 110 | `feat/chalmers-m2-sr-gr-regge` | `-d` | `True` | `66b9e5a840c41ade7236b4c3cf7e10bbc3c893c6` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 111 | `feat/chalmers-m5-tabletop-harness` | `-d` | `True` | `1c14ff7b5a8c1051772296cef7db2ca44b49bd8e` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 112 | `feat/chalmers-wave1-join1` | `-d` | `True` | `95f9ec336bd139c2e8961eca221ea3f5fd660a9f` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 113 | `feat/cw-milestone-reconciliation` | `-d` | `True` | `3188cf4c729f34d1897361a6fa1bff2b635b7094` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 114 | `feat/discharge-owe-11000` | `-d` | `True` | `3133ab2abc94473f341c7bdaed04e60379fb6135` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 115 | `feat/golden-rust-slice2` | `-d` | `True` | `230de32853d60831ca3d16fdeaabe8ad8d187411` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 116 | `feat/golden-rust-taxonomy` | `-d` | `True` | `c57bf52811c7588feaa68229988bacddd3867bb8` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 117 | `feat/m3-gaussian-readout-inner-bookkeeping` | `-d` | `True` | `fd1b5a194986da72c71dfff6a61f7cafa68cfbca` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 118 | `feat/nexus-wave1` | `-d` | `True` | `139e91947a9844c632e4c06c50f620c84b9629da` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 119 | `feat/nexus-wave2` | `-d` | `True` | `b381b3499cc818bb23add4ed9c2cee9e34e3a144` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 120 | `feat/po000-v6-9-26-reconstruction` | `-d` | `True` | `0ce2983acd85ea408adb225d02f9ef9e4b40d8e1` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 121 | `feat/pr516-review-and-governance-records` | `-d` | `True` | `b2f2bc3ef341363ca2a1d4aaeddf805de863a1f1` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 122 | `feat/tfqm-wave1-pure-core-derivations` | `-d` | `True` | `f54c3db352ead9405d08faf0924ad88bbffcfa4b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 123 | `feat/vector-store-architecture-and-handoff` | `-d` | `True` | `1905babbbfd00789a384e017a6e02d48dd41998a` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 124 | `feat/witnessed-difference-erasure` | `-d` | `True` | `546ce811b7b6873f67209927e3616a3dabd48608` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 125 | `grade2/agent-2` | `-d` | `True` | `89594428dd948d4d12542047e0c29ca0f1ab0f95` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 126 | `grade2/agent-6` | `-d` | `True` | `260fd9d8971d86114d753a28d48b468684ce8053` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 127 | `integrate/m3` | `-d` | `True` | `0f04ef0de7ce5e55d413270c0addf859a5469bc1` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 128 | `m4-integrate` | `-d` | `True` | `082fcb62c214dc167eaa7c04bccd4302d47a8c73` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 129 | `omega_codex_wave2` | `-d` | `True` | `8f2c7c847e4b42fd4d90bcd127a05a24e025e0da` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 130 | `omega_codex_wave3` | `-d` | `True` | `f5f00e5693316a795d0bba7cd919c13751582a9e` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 131 | `omega_codex_wave4` | `-d` | `True` | `b1e4e7f8b95bd6d186b652f1c07f09b48cd231ee` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 132 | `omega_codex_wave5` | `-d` | `True` | `fc13b9ec831b059a4ab7817756d1fab02fa99d1c` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 133 | `omega_codex_wave6` | `-d` | `True` | `ebd8124beeab5890e539e4fab592b762e7ca483f` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 134 | `omega_codex_wave7` | `-d` | `True` | `66b5f90fcdccdc71775aa3bbbbe8f71f18d49b66` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 135 | `owe-201-internal-former-grammar` | `-d` | `True` | `aee4fd588e6cf488a061788a8b902d30fe6d0887` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 136 | `repair/pr-298` | `-d` | `True` | `1614343431253f44512db05ae7915b9066701b22` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 137 | `replace_boost_omega_packets` | `-d` | `True` | `2dde08f2fc4ff1ddf02a123af4591cc4730a64c4` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 138 | `stage-0-terms-ledger` | `-d` | `True` | `193b577725eda1edd74d03e0e2400732147a89d7` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 139 | `stage-1-left-tail` | `-d` | `True` | `7b45615f4811f4df6925a0cbc207f6b8bf2d8d3b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 140 | `stage-10-self-improvement` | `-d` | `True` | `c9cb8e79db7585afcb207d98c5a8ee3e5c49e87b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 141 | `stage-2-universes` | `-d` | `True` | `18e5fccbb60300a4767ff4e4019a59132e8f262a` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 142 | `stage-3-identity` | `-d` | `True` | `6a58c8f553ad964f54776e53221313675ba7d06b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 143 | `stage-4-higher-categories` | `-d` | `True` | `248633aac7184393bb477c80031e5b856b200d1b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 144 | `stage-5-cohomology` | `-d` | `True` | `2fc42349b2a35fbba417a41aaf820c9160d3cd9b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 145 | `stage-5-sync` | `-d` | `True` | `5eefc571cfd7df3785a3caf3d87d05474e49903f` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 146 | `stage-8-reasoning-gates` | `-d` | `True` | `168d3b63252f5f5a79b4fe9ffb28ea6eedb89bcf` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 147 | `stage-9-learning-swarm` | `-d` | `True` | `ca096c63d2819eeba7f5bb23baff150e23436273` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 148 | `subagent-E2E-Iter-4-Remediation-Test-Writer-teamwork-test-writer-d6713b91` | `-D` | `False` | `8f95c7a755a78920616b32a43a95fc0ca2d63184` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 149 | `subagent-L2-A-Worker--Categories---Lie--teamwork-worker-086623c2` | `-D` | `False` | `0c2a2c5f752d583fd2a94e77570da6d638e0ffb1` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 150 | `subagent-M1-A-Quarantine-Worker-R2-teamwork-worker-e0aac6f2` | `-D` | `False` | `8b82c639145067c9b49733d6eaabb7c015a81ffe` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 151 | `subagent-M1-B-Virtual-Workspace-Worker-teamwork-worker-527e58b2` | `-D` | `False` | `68f6a09e82ebf186abc6c0c5fda4e1f4d4234aa4` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 152 | `subagent-M1-C-Constants-Kernel-STUB-01-Worker-teamwork-worker-beae544f` | `-D` | `False` | `37b2bee2605325d6001f2c713209844f68318313` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 153 | `subagent-M1-D-Wire---Prompt-Evolution-Worker-teamwork-worker-04b927d9` | `-D` | `False` | `90aeef5a8f2ab5827ef381737db187fce1804c94` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 154 | `subagent-M3-DAG-Hygiene-Challenger-teamwork-challenger-50b9725f` | `-d` | `True` | `0f04ef0de7ce5e55d413270c0addf859a5469bc1` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 155 | `subagent-M3-Forensic-Integrity-Auditor-teamwork-auditor-0ac1ea90` | `-d` | `True` | `0f04ef0de7ce5e55d413270c0addf859a5469bc1` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 156 | `subagent-M3-Mathematical-Probe-Challenger-teamwork-challenger-8aa7e299` | `-d` | `True` | `0f04ef0de7ce5e55d413270c0addf859a5469bc1` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 157 | `subagent-Primary-M3-Verification-Reviewer-teamwork-reviewer-1228ee76` | `-d` | `True` | `0f04ef0de7ce5e55d413270c0addf859a5469bc1` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 158 | `subagent-Secondary-M3-Code-Math-Reviewer-teamwork-reviewer-3f855a15` | `-d` | `True` | `0f04ef0de7ce5e55d413270c0addf859a5469bc1` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 159 | `swarm-m3-7f86b7b5` | `-d` | `True` | `bd05281515bb3ed90ef521f7bade329554f02745` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 160 | `w1/gate0-correspondence` | `-D` | `False` | `57939fb502e184eef8c064774130b3e9aa3b4ac9` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 161 | `w1/t1a-qm-refinement` | `-D` | `False` | `c68b521d8aa11bea0c37c320eecb1de36b0cbf08` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 162 | `w1/t1b-gravity-refinement` | `-D` | `False` | `0c6775b8f84ee5e9f5aeea7a9d8dade54af15498` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 163 | `w1/t2-lorentz-sprinkling` | `-D` | `False` | `d48afd815b278777428a1e3f0d98984ade5e1ee6` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 164 | `w2/t1c-reasoning-refinement` | `-D` | `False` | `c3704b8b25726fa76f0a38dc76125383991a94d9` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 165 | `w2/t3-happy-three-readings` | `-D` | `False` | `877925276b9f5361584055c010640d383df8c655` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 166 | `w2/t4-engine-adapter` | `-D` | `False` | `41ef3500ac107382b4c7d69f6a09a178f726033d` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 167 | `work/pr526-witnessed-occurrence-cost` | `-d` | `True` | `93df4d88606b0a1a0db47f4e92d99c0d17b2a70b` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 168 | `worker/m3-cons02` | `-D` | `False` | `a35b88ab2fd91e588a519b81524968c3eedbdb60` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |
| 169 | `worker/m3-fix1` | `-d` | `True` | `cb9399d99a3d9629ec7d85282e0af47e66503424` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 170 | `worker/m3-fix2` | `-d` | `True` | `ce8768de7dae0023c224e21f073766a4af1f4a53` | Verified ancestor of origin/main (d023168a7); deleted with git branch -d |
| 171 | `worker/m3-homology` | `-D` | `False` | `86118974a75021a9e8b2696319d434a695f5192f` | Verified squash-merged into origin/main (all 1 commit subject(s) matched verbatim in origin/main); deleted with git branch -D |

