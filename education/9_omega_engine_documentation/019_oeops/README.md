---
documentation_contract: symbol-game-documentation/v1
title: "019_oeops: Operations Estate, CI/CD Verification & Skill Operad Engine"
kind: documentation-hub
audience:
  - engineers
  - researchers
  - coding-agents
status: active
maturity: production
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - omega_engine_operations
  - omega_engine_operations/use_cases
  - omega_engine_operations/receipts
prerequisites:
  - ../README.md
aliases:
  - 170_omega_engine_operations
related:
  - ../README.md
last_verified: 2026-10-10
---

# 019_oeops: Operations Estate, CI/CD Verification & Skill Operad Engine

**AuthorityEffect:** None.

## 1. Executive Scope & Architectural Role

The `omega_engine_operations` estate is the operations package for workstation checks, receipts, and packaging. Its layers on disk are `domain/`, `use_cases/`, `infrastructure/`, `controllers/`, and `frontend/`.

Current source on 2026-11-16: [00_current_source_map.md](00_current_source_map.md). There is no `skill_operad/` directory and no `cicd_verification_suite/` directory in this package. Operad code is `omega_engine_operads/`. Local CI entry points include `frontend/cli/local_ci_cli.py`. The repository also has `.github/workflows/`; that directory was not opened for the source map. `maturity: production` in the frontmatter is older than the map.

- **Domain Scope:** Canonical Operations root, local CI/CD pipelines, evidence receipts, and skill operad composition.
- **Primary Source Anchor:** [`omega_engine_operations`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_operations)

---

## 2. Key Subsystems & Core Paths

| Subsystem / Path | Architectural Responsibility |
|---|---|
| **`use_cases/`** | Core operational workflows: packaging, local CI execution, skill syncing, and proof verification. |
| **`evidence/`** | Immutable audit logs and verified evidence receipts (JSONL format) supporting empirical claims. |
| **`skill_operad/`** | Deep Coloured Operad composition router, planar substitution verifiers, and operad signatures. |
| **`cicd_verification_suite/`** | Local test runners and regression harnesses enforcing estate invariants. |
| **[`_design_docs/`](_design_docs/README.md)** | Formal DDD bounded context specifications and historical estate component inventory. |

---

## 3. Governing Architectural Invariants

- **Local-Only Verification:** Zero GitHub Actions reliance; all CI sweeps and audits execute locally on the workstation.
- **Evidence Receipt Mandatory:** Empirical benchmark and audit claims must write verified receipt JSONL records.
- **Operadic Composition Laws:** Skill compositions must preserve 10-colour type matching and planar tree rules.

---

## 4. Claim Hygiene Quadrant

```text
====================================================================================================
CLAIM HYGIENE QUADRANT: OMEGA_ENGINE_OPERATIONS
====================================================================================================
1. What this module supports:
   - Workstation CI/CD orchestration, cryptographic evidence receipts, and operadic skill composition.

2. What this module does NOT support:
   - Cloud CI pipeline reliance, remote runners, or un-receipted benchmark claims.

3. The narrowest defensible claim:
   - omega_engine_operations executes workstation CI audits and manages operadic agent workflows under strict receipts.

4. The next test needed:
   - Run `py -3.12 -m omega_engine_operations.frontend.cli.local_ci_cli` or targeted operations tests.
====================================================================================================
```
