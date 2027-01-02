---
name: omega-pr-reviewer
description: "Run dual-reviewer adversarial PR audits under REVIEWING.md v0.1.0 and SCORING.md v2.0.0, reusing github, omega-old-man-red-team, cicd_controller.py, and controls/review_scoring_validator.py."
---

# Omega PR Reviewer (`omega-pr-reviewer`)

**AuthorityEffect:** `None` (read-only PR review and calibration; never merges, pushes, or modifies candidate files).  
**Governing standards:** [`REVIEWING.md`](../../../REVIEWING.md) (`0.1.0`) and [`SCORING.md`](../../../SCORING.md) (`2.0.0`).  
**Target review capability:** `L4` (minimum operational standard `L4D` when all five gates are assessed; incomplete assessments emit `null`).

## When to Use

Activate when reviewing a GitHub Pull Request under `REVIEWING.md` v0.1.0—especially when you need:
- Independent **dual-reviewer calibration** (Reviewer A contract/evidence + Reviewer B adversarial).
- Machine-validated `ReviewScoringRecordV0` JSON receipts (`controls/review_scoring_validator.py`).
- Explicit separation of `implementation_assessment`, `verification_system_assessment`, and `review_assessment`.
- Honest separation of `UNASSESSED` (`null`) execution blockers from `SOURCE_ESTABLISHED` `E`-level defects.

## Reused Repository Primitives (Do Not Duplicate)

| Piece | Canonical Path | Role in This Skill |
|---|---|---|
| Git / GitHub safety & PR fetching | [`omega_engine/moscow/operads/skills/github/SKILL.md`](../../../omega_engine/moscow/operads/skills/github/SKILL.md) | Safe explicit `gh pr view --json ...` projections (avoids PAT GraphQL rollup failures), `gh pr diff`, PowerShell `@` quoting guard, read-only branch/commit checks. |
| Read-only adversarial posture | [`omega_engine/moscow/operads/skills/omega-old-man-red-team/SKILL.md`](../../../omega_engine/moscow/operads/skills/omega-old-man-red-team/SKILL.md) | `Builder ≠ Old Man ≠ Verifier`, steelman-before-critique, dual-witness rule, `AuditFindingV1` compatibility. |
| Local CI & `SCORING.md` evaluator | [`omega_engine_operations/controllers/cicd_controller.py`](../../../omega_engine_operations/controllers/cicd_controller.py) | Reuses `CicdController.run_code_scoring_evaluator`, `verify_receipt`, and `api_inspect_catalog` when a PR touches scorable estate files or CI receipts. |
| `ReviewScoringRecordV0` validator | [`controls/review_scoring_validator.py`](../../../controls/review_scoring_validator.py) | Deterministic fail-closed CLI enforcing the Draft 2020-12 schema from `REVIEWING.md` and all §15.2 semantic rules. |

## Procedure (Phases A–F, Dual-Reviewer)

### 1. Gather PR Boundary & Diff (Read-Only)

Use explicit JSON projections (per `github` skill, avoid bare `gh pr view`):

```powershell
gh pr view <PR> --json number,title,state,baseRefName,headRefName,baseRefOid,headRefOid,files,additions,deletions,body
gh pr diff <PR> > "$scratch\pr<PR>.diff"
```

- Check for active heavy builds (`Get-Process cargo,rustc,lake`) before running any Cargo/Lake check.
- Pin `base_revision`, `head_revision`, SHA-256 content hashes, `review_scope`, `excluded_scope`, and `computational_profiles` (`Exact`, `Quantized`, `Numerical`, `Symbolic/Formal`, `Non-Numeric`).
- Never checkout or overwrite the user's dirty working tree; inspect PR blobs via `git show <head_oid>:<path>` or the saved diff file.

### 2. Run Targeted Existing Checks (Only What Applies)

- **PR claims with local sources** (e.g., ports or parser scripts): verify directly against the claimed source file (e.g., `difflib.unified_diff`) or run the narrowest standalone test (`python <script> --self-test`).
- **Build/test blockers:** if a check cannot run due to a pre-existing repo blocker (e.g., missing manifest), confirm the blocker exists and record that gate as `UNASSESSED` (`null`)—**never** fabricate a pass or mislabel missing evidence as `E` (`RULE_REV_013`).
- **Optional `SCORING.md` advisory check:** invoke `CicdController.run_code_scoring_evaluator(...)` only when scoring checked-out estate files locally.

### 3. Dispatch Two Independent Reviewers (Parallel, Read-Only)

Launch two separate `research` subagents that **must not coordinate**:

1. **Reviewer A (Contract, Provenance & Evidence):**
   - Verifies exact PR diff vs. claimed source/scope, dependency acyclicity, receipt custody, `AuthorityEffect: None`, and claim-to-code alignment.
   - Outputs `implementation_assessment`, `verification_system_assessment`, `review_assessment`, `merge_disposition`, and up to 5 findings.
2. **Reviewer B (Adversarial):**
   - Attacks public constructors & `serde::Deserialize` (`RULE_RS_003`), arithmetic/overflow (`RULE_RS_001`), projection/digest obstructions (`RULE_REV_020`), blind-handoff/self-attested flags (`RULE_REV_024`), unreceipted negative claims (`RULE_REV_004`, `RULE_REV_022`, `RULE_REV_023`), and missing negative controls (`G4`).
   - Runs **Phase E self-attack** and explicitly lists refuted suspicions so builders do not chase non-bugs.

Keep `independence_level` honest (e.g., `SINGLE_AGENT_ROLE_SEPARATED` caps review grades at `B` per `REVIEWING.md` §9.1; do not claim `INDEPENDENT_EXTERNAL_REPLAY` without an alternate external harness/checker).

### 4. Encode & Validate Both `ReviewScoringRecordV0` Records

Write one JSON record per reviewer in scratch (never pollute the repo unless requested) and validate **both** with:

```powershell
python -m controls.review_scoring_validator "<scratch>\cal_pr<PR>_reviewer_a.json"
python -m controls.review_scoring_validator "<scratch>\cal_pr<PR>_reviewer_b.json"
```

Pass `--check-evidence-root .` when every local `evidence_references[].path_or_uri` exists in the checked-out tree. Both commands **MUST** exit `0` (`"status": "PASS"`, `"error_count": 0`) before reporting final scores.

Confirm the §6.2 invariants on both records:
- If any gate is `null` or `capability_level` is `null`: `is_complete: false`, `composite_grade: null`, `score_token: null`.
- If any assessed gate is `"E"`: `grade_ceiling: "E"` and `established_failure_ceiling: "E"` **even when incomplete**.
- Empty mutation denominator (`killed + survived + inconclusive + unrun == 0`) requires `conservative_ratio: null`.
- `authority_effect` is strictly `"None"`.

### 5. Adjudicate & Report

Present a concise report containing:
1. Side-by-side table of Reviewer A vs. Reviewer B across all three subjects and `merge_disposition` (`GREEN` / `AMBER` / `RED` / `BLOCKED`).
2. Validator exit statuses and paths to both validated JSON records.
3. Convergent findings vs. unique catches vs. **Phase E refuted suspicions**.
4. Claim-hygiene envelope: **Supports**, **Does not support**, **Narrowest defensible claim**, **Next test needed**.
5. Optional copy-paste repair prompt for the PR author/Muse when findings exist.

## Hard Rules

- **Read-only:** never push, merge, comment on GitHub, or edit PR files unless explicitly instructed.
- **No hype or authority inflation:** avoid `proves`, `guarantees`, `clearly`, `obviously`, `merely`, `flawless`, `perfectly`.
- **No silent scope widening:** `GREEN` for a migration/declaration slice does not authorize binding passage, runtime wiring, or retirement of historical trees.

