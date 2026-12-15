---
name: rip-papers
description: "OEARS paper SPOE (perfect-one-pass default): freeze carrier, craft gates (cov≥95, notebooks≤2, lean_claim_map), residual-honest repair of what exists, paper-build public object, OMC. No extension unless --increment yes. Host: python -m oears_host.plan_cli plan PATH. AuthorityEffect None."
---

**AuthorityEffect:** `None`. Model proposes; host gates; human alone promotes. No GlobalGreen.

## Law (from product architecture note)

`what_is_rip_papers_a_math_review.txt` is controlling intent:

- Skills are **typed partial operators**, not a secret (∞,1)-category.
- **Do not extend** a paper on the default path — **perfect what exists** or emit **typed residuals**.
- Proposal ≠ evaluation ≠ witness ≠ human authorization (four non-interchangeable roles).
- Chronology hard law: **mutate → verify → build once → referee exact bytes**. Never OMC a stale zip; never mutate after build without rebuild.
- Coverage ≥95% is a **craft gate**, not claim bijection or Lean proof.
- LEAN_TOY ≠ paper theorem. Claim obligations are kind-specific (not universal tri-lingual theater).

**SSOT:** `omega_engine/research/public_object_charter.md`  
**Host stage catalog:** `omega_engine_py/oears_host/stage_driver.py` (`RIP_PAPERS_STAGE_PIPELINE`)  
**Host plan CLI:** `python -m oears_host.plan_cli plan <paper_path> [--increment no|yes]`

---

## Default mode: **perfect-one-pass** (`--increment no`)

```text
/rip-papers <paper_path>                 # perfect existing surface
/rip-papers <paper_path> --increment no  # same
/rip-papers <paper_path> --build         # force stage_5 even if prose-only land
```

| Allowed | Forbidden on default path |
| --- | --- |
| Repair dual trees, DOI honesty, tests, coverage to ≥95% | New theorems / claim-type upgrades |
| Prune public notebook face to enter+falsify | Expanding demo museum as required face |
| `docs/lean_claim_map.md` honesty | Selling LEAN_TOY as MECHANIZED |
| paper-build + OMC residuals | Agent promotion / GlobalGreen |
| Emit `OpenObstruction` / residual IDs | Silently deleting load-bearing evidence |

**Increment** (`--increment yes --residual R-ID`) is the only path that opens `docs/scratchpad/` for residual-scoped extension. Default is **not** extension.

---

## Perfect-one-pass stage graph (one SPOE)

Aligned to host pipeline + craft subgates from OMC 0002 / PO family session:

```text
0 freeze carrier + residual inventory     paper-redteam-dialogue
1 craft gate (deterministic)              host / paper-package-techne
   - pytest production --cov-fail-under=95
   - notebook cap: enter + falsify only (public face)
   - lean_claim_map.md present if Lean claimed
   - product-null / counterexample controls when quantum claims
2 residual-honest repair of EXISTING      paper-improver + soviet builder (only FAIL gates)
3 adversary (read-only)                   paper-adversary
4 proof/Lean bind when ledger requires    paper-proof-signoff / lean adversary
5 public-face preflight                   paper-release
6 paper-build (PDF + SHA + lean zip)      paper-build   ← always after 1–5 when --build or public pin
Ω OMC exact-byte residual audit           omega-old-man-chatgpt-red-team
```

Host stage ids (catalog):

| order | stage_id | skill_id |
| ---: | --- | --- |
| 0 | `stage_0_redteam` | `paper-redteam-dialogue` |
| 1 | `stage_1_improver` | `paper-improver` |
| 2 | `stage_2_adversary` | `paper-adversary` |
| 3 | `stage_3_proof_signoff` | `paper-proof-signoff` |
| 4 | `stage_4_release_preflight` | `paper-release` |
| 5 | `stage_5_build_public_object` | `paper-build` |
| Ω | `stage_omega_omc` | `omega-old-man-chatgpt-red-team` |

**Craft gates** (pytest, notebook inventory, lean map) run as **substeps of stages 1 and 4**, not as a second skill pile. Skills invoked inside stages:

| Gate | Invoke under | Command / artifact |
| --- | --- | --- |
| Coverage ≥95% production | stage 1 / 4 | `pytest … --cov=<prod> --cov-fail-under=95 -p no:debugging` |
| Notebook cap | stage 4 | public face ≤2: `00_enter_*` + falsify; demos off zip |
| Lean claim map | stage 3 / 4 | `docs/lean_claim_map.md` (MECHANIZED \| LEAN_TOY \| PROSE \| N/A) |
| ClaimIR (if present) | stage 4 | `scripts/check_claim_ir.py` or package twin |
| DOI honesty | stage 4 | latest version DOI vs PENDING; no false Published |
| Dual-tree freeze | stage 4 | one production Python path; mirror sync or residual |
| Public object | stage 5 | `/paper-build` charter inventory |
| OMC | Ω | `docs/rt/omc_required_changes_{nnnn}.md` (estate); zip excludes `docs/rt/` |

### Chronology (hard)

1. All code/test/Lean/notebook **mutations before** stage 5.  
2. Stage 5 builds exact public bytes once.  
3. Ω OMC audits **those** bytes.  
4. Any post-build mutation → **invalidate** build + OMC; rebuild required (`stage_driver` already encodes this).

### stage_5 when to run

| Situation | stage_5 |
| --- | --- |
| Perfect-one-pass / public pin / author review | **RUN** |
| Prose-only pathspec land mid-session | may **skip** (receipt: `skipped_on_demand`) |
| Operator `--build` or Zenodo prep | **RUN** |

---

## Product-face inventory (charter caps)

| Slot | Cap |
| --- | --- |
| Notebooks (public zip) | **2** — enter + falsify |
| Easy launcher | **1** (`run_paper.*` or `EASY.*`) |
| Cold docs | README + quick-start + nonclaims + **`docs/descriptions.md`** |
| Claim map | **1** — `docs/claim_ir.yaml` and/or ledger; plus `docs/lean_claim_map.md` when Lean present |
| Coverage | production package ≥**95%** (tests not counted as production pad) |
| Zenodo/abstract text | **Only** from `docs/descriptions.md` (Primary + Secondary blocks). Template: PO-000 `docs/descriptions.md` — Title / Abstract / Why care / Nonclaims / Key closed forms / Reproduction / DOI chain. Do **not** invent free-form marketing blurbs. |

### Public zip include / exclude

**Include:** spine md/pdf/tex, ledger, change log, README, LICENSE, production `src/<pkg>/` or frozen `code/`, tests, enter+falsify notebooks, public_export figures+one Easy, SHA256SUMS, evidence certificates, Lean nested mirror, lean_claim_map, nonclaims, quick-start.

**Exclude:** `__pycache__`, `docs/rt/`, `docs/dev_rips/`, `docs/scratchpad/`, dual dead libraries, vulgar Lean filenames, multi-launcher zoo, secrets.

---

## Session capture — workflow of skills (2026-08-02 PO family)

What this SPOE must encode (executed on PO-000 / 007 / 009):

```text
1. /omega-old-man-chatgpt-red-team     → omc_required_changes_0002.md (NO-GO / CONDITIONAL)
2. craft: pytest + --cov-fail-under=95 + product-null control (quantum)
3. craft: lean_claim_map.md + rename illegal Lean names
4. craft: DOI writeback / dual-tree freeze / notebook SPOE policy
5. /paper-build                        → pdf + tex + lean public zip + SHA
6. /omega-old-man-chatgpt-red-team     → re-audit exact built bytes (if build ran)
7. residual ledger                     → OpenObstruction IDs (cov 93%, notebook count, [6]/[8])
```

**Not in perfect path:** inventing new claims, full FOC/L1 first mint, skill-garden autop during the paper run (run `/auto-oe-autop` after).

---

## Invocation

```bash
python -m oears_host.plan_cli plan <paper_path> --increment no
python -m oears_host.plan_cli plan <paper_path> --increment yes --residual R-ID --lanes prose,py

/rip-papers <paper_path>                 # perfect-one-pass
/rip-papers <paper_path> --build         # perfect + forced paper-build
/rip-papers <paper_path> --check-readiness
/rip-papers <paper_path> --increment yes --residual <id>
```

---

## Exit criteria (residual-honest)

1. Cold reader can **understand** (quick-start + thesis).  
2. Can **run** (one Easy → enter notebook / pytest).  
3. Can **break** (one falsify face).  
4. Can **refuse overclaim** (nonclaims + ClaimIR classes + AuthorityEffect None).  
5. Production coverage gate **PASS or explicit residual** with measured %.  
6. Lean map honest (MECHANIZED claims lake-reachable).  
7. **Hashes** pin public face when stage_5 ran.  
8. OMC report lists open residuals; **GO only if no decisive blockers**.

PASS of stages ≠ promotion. Human mints Zenodo / merges.

---

## Receipts

1. `<paper>/docs/dev_rips/run_<slug>_<yyyymmdd>_receipt.yaml`  
2. `<paper>/docs/dev_rips/run_<slug>_<yyyymmdd>_receipt.yaml` (estate; not in zip)

```yaml
schema_version: "urn:omega:execution:rip_receipt:v1.0.0"
skill_invoked: "rip-papers"
mode: perfect-one-pass
flags: { increment: no, build: true_or_false }
stages: []
craft_gates:
  coverage_pct: null
  coverage_fail_under: 95
  notebooks_public_cap: 2
  lean_claim_map: present|missing|na
omc_report_path: "docs/rt/omc_required_changes_NNNN.md"
authority_effect: None
```

---

## Related

| Surface | Role |
| --- | --- |
| `/paper-build` | stage_5 public object |
| `/omega-old-man-chatgpt-red-team` | Ω referee profile |
| `oears_host` | plan / transition / zip |
| `/human-promotion-firewall` | blocks agent self-promote |
| Architecture note | `product_planning_office/plans/what_is_rip_papers_a_math_review.txt` |

**AuthorityEffect: `None`.**
