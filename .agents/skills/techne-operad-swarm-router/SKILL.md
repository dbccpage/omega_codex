---
name: techne-operad-swarm-router
description: "Find minimal-residual composition paths for multi-agent tasks and check type matching at each handoff."
families: [oecog, orchestration]
operad_source_colours: ["State", "Contract"]
operad_target_colour: "Receipt"
operad_arity: 2
operad_residual: "unknown"
---

# techne-operad-swarm-router

**Status:** `NOT_SUPPORTED`  
**AuthorityEffect:** `None`  
**Council:** `L3_logos_techne`  
**Retirement Notice:** Standalone swarm routers are retired under `RULE_WOLAND_BASE_SWARM_SPECIALIZATION_001`. All multi-agent deliberation, routing, and task decomposition are executed via `OmegaEngineWolandSwarm` and `/woland` SPOE dispatch with narrowed specialization profiles.

## When to use (Deprecated)

This skill is deprecated. Use `/woland` with appropriate `--swarm-type` or `--specialization` profile instead.
transitions between distinct agent roles and artifact boundaries.

## Inputs

- Initial state colour $c_{\text{in}} \in \mathcal{C}$ from the 10 canonical `C_10` colours (or 8 `OP-18` settled subcolours: `Audit.hype_hits`, `Audit.lint_diff`, `Audit.sfh_findings`, `Audit.shadow_violations`, `Audit.layout_findings`, `Audit.verdict`, `Code.purged`, `Ledger.source_hashes`).
- Target goal colour $c_{\text{goal}} \in \mathcal{C}$.
- Operad catalog, `TermsFacet` (`Unheld`, `Held`, `Retired`; legacy `AdmissionFacet` alias preserved), `DdcOp` 8-letter alphabet (`E, R, C, I, Λ, D, M, T`; `"CP"` rejected in favor of `"CM"`), and signature definitions from `operad_signature.json`.
- Woland bounds: 5-seat blind handoff, 7 stages, `<= 3` injected operands (`<= 1200` tokens), exact integer/rational residual threshold $\epsilon_{\text{max}}$ (zero floats), `AuthorityEffect: None`.

## Protocol

1. Load the active operadic signature graph containing colours, identities, operations, and agent scope bindings.
2. Model the workflow request as a path search over the multicategory coloured operad graph.
3. Compute the composition chain $\mu = P_k \circ \dots \circ P_1$ minimizing cumulative residual cost.
4. Verify colour compatibility at each transition interface: $\text{target}(P_i) = \text{source}_j(P_{i+1})$.
5. Reject cyclic deadlock loops or ungrounded colour jumps.
6. Emit a structured `Receipt` carrying `holds_on`, `supplies_terms`, subagent routing order, and typed artifact handoffs (`AuthorityEffect: None`).

## Terminals

`PATH_FOUND`, `NO_HELD_TERMS_PATH` (legacy `NO_ADMISSIBLE_PATH` alias retained), `TYPE_MISMATCH_OBSTRUCTION`.

## Nonclaims

Operadic routing establishes type compatibility and path admissibility under declared signatures;
it does not forecast runtime latency or ensure model convergence on open-ended creative tasks.
