---
name: techne-sprint-planning-review
description: "Reviews sprint plans against engineering capacity, defect backlogs, and product roadmaps."

operad_source_colours: ["State"]
operad_target_colour: "State"
operad_arity: 1
operad_residual: "unknown"
---

# `techne-sprint-planning-review`

**AuthorityEffect:** `None`.
**Canonical Root:** `omega_engine_ppo/plans/sprints/{NNN}/`
**Shared Laws:** [sprint_gates.md](../_shared/sprint_gates.md#hard-gates).

## Blocking Review Gates

Execution cannot start until all three gates pass and `review.md` carries `Status: APPROVED`:

1. **Structural & Discovery Gate:**
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
     --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage planning
   ```
   Refuses on missing `discovery.md`, placeholders (`TBD`), `> 30` pts, unselected Sprint Type, or missing story test specs.
2. **Product Owner Scope Check (`oikonomia-product-manager`):** Goal aligns with priority roadmap, dependencies are ordered, and capacity is realistic.
3. **Test-Design & Quality Gate (`techne-code-soviet-inspector` + `blackrod`):**
   - Every code story specifies exact test file path, test tier (`unit`/`integration`/`e2e`), negative control, and mutation target.
   - `quality_gates.md` covers Rust/Python/Web gates and explicitly dispositions **Vercel**, **Render**, **Supabase**, and **CircleCI**.
   - Veto weak assertions, missing failure paths, or ungrounded authority/contract changes.

## Output & Verification

1. Write `review.md` (`APPROVED` | `CHANGES_REQUESTED` | `BLOCKED`) with sign-offs for Product Owner, `techne-code-soviet-inspector`, and Blackrod. Detailed steps: [`instructions.md`](references/instructions.md).
2. Run:
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier \
     --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage review
   ```
3. If `APPROVED`, proceed to `/techne-sprint-execution {NNN}`.

## References

- [`instructions.md`](references/instructions.md) — review sequence and defect logging
- [`example-session.md`](references/example-session.md) — compact review transcript
