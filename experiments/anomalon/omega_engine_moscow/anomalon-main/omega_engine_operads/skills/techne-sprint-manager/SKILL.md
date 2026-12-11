---
name: techne-sprint-manager
description: "Coordinate the sprint lifecycle from planning to briefing with product, QA and specialist skills."

operad_source_colours: ["State"]
operad_target_colour: "State"
operad_arity: 1
operad_residual: "unknown"
---

# `techne-sprint-manager`

**AuthorityEffect:** `None`. You coordinate, verify, and ship receipts. Blackrod enforces; humans promote to production.

## Sprint Lifecycle (Executable Gate at Every Edge)

```mermaid
flowchart TD
    A["1. /techne-sprint-planning"] -->|"--stage planning PASS"| B["2. /techne-sprint-planning-review"]
    B -->|"APPROVED + --stage review PASS"| C["3. /techne-sprint-execution"]
    B -->|"CHANGES_REQUESTED / BLOCKED"| A
    C -->|"--stage execution PASS"| D["4. /techne-sprint-devops-review"]
    D -->|"PASS + --stage devops PASS"| E["5. /techne-sprint-retrospective"]
    E -->|"--stage retrospective PASS"| F["6. /techne-sprint-vp-briefing"]
    F -->|"Risk > 0.7"| G["/techne-sprint-svp-briefing"]
```

## Specialist Roster

| Domain | Canonical Skills |
| --- | --- |
| **Product & Coordination** | `oikonomia-product-manager`, `techne-sprint-manager`, `techne-documentation-manager` |
| **Enforcement & QA** | `blackrod`, `techne-software-qa-manager`, `techne-code-soviet-inspector`, `techne-code-soviet-builder`, `techne-test-silent-skip-detector`, `techne-ast-anti-mock-and-facade-auditor`, `techne-silent-failure-hunter`, `techne-mutation-evidence-custody`, `omega-old-man-red-team` |
| **Rust & Python** | `techne-software-dev-manager`, `techne-code-rust-principal-developer`, `techne-code-rust-code-reviewer`, `techne-code-rust-tester`, `techne-code-python-principal-developer`, `techne-code-python-code-reviewer`, `techne-code-python-tester` |
| **Web, DB & Deploy** | `techne-front-end-designer-dev`, `techne-database-architect`, `techne-run-tests`, `techne-qa-pr-reviewer`, `github`, `human-promotion-firewall`, `governance-host-parity` |

## Fast-to-Prod Discipline

1. Keep sprints tight (`<= 20` pts target, `30` hard max) in `omega_engine_ppo/plans/sprints/{NNN}/`.
2. Enforce every transition with `python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier`.
3. Pair speed with hard gates: `pr_fast_gate`, AST/static anti-slop scans, negative-control tests, mutation witnesses, and explicit platform receipts (**Vercel**, **Render**, **Supabase**, **CircleCI**).
4. Shared laws: [sprint_gates.md](../_shared/sprint_gates.md#hard-gates).
