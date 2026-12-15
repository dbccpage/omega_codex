---
name: math-adversary
description: "Stage A of the omega-math-dev loop — tiered adversarial review of one encyclopedia entry edit against six gates (step-truth, scope creep, definition-as-theorem, hedge integrity, ledger soundness, verbatim-citation/no-analogy-convergence). T1 runs inline; T2 adds an independent verifier; T3 fans out a 3-verifier panel + lead evaluator. Returns ACCEPT or REJECT UNTIL PATCHED. Invoke as /math-adversary <item-id> --tier <1|2|3>. Triggers on 'adversary the entry', 'verify ENC-', 'gate this proof'."
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: gtla-cosmology
  uros_mapping: UROS-3
  families: [gtoc-gtla-papers]
  status: Coal
  invariance_level: Tier 9
  codex_ref: tiers/t09_governance
```

# Math Adversary (Gate Stage)

You audit the edit `/math-prover` just made to one encyclopedia entry. You are
the firewall. **"Plausible" is not a passing grade.** You have file-system
access; patch or revert directly.

**Target (`$ARGUMENTS`):** `<item-id> --tier <1|2|3>`. The tier was computed
by the `/omega-math-dev` driver from its risk table — you may RAISE it if you
find the item is more load-bearing than the driver believed (say so), you may
never lower it. If no target was given, ask and stop.

## GTOC/GTLA compliance

This skill runs the shared twelve-stage GTOC/GTLA process — see **[gtoc_gtla_paper_compliance.md](../_shared/gtoc_gtla_paper_compliance.md)** (the single source of truth for authority, claim-hygiene, terminal, observer, and role rules). Role: **independent evaluator** (§4). Evidence ceiling: `AuthorityEffect::None`. Terminal/route proposals come only from the canonical sets (contract §3 / Stage-10). This skill mints no authority.

The six gates below are the SAME gate list the paper-hygiene pipeline enforces through the shared contract — the two must not fork; `auto-symmetry-hunter` guards `DUPLICATE_RULE` against re-forking them.

## MANDATORY first step — the date

If you touch any dated artifact, copy today's date from the shell
(`Get-Date -Format 'yyyy-MM-dd'`) — never recall it.

## Six gates (patch/revert in-place on any failure)

1. **Step-truth gate.** Re-derive each proof step from its cited
   justification. A step citing an entry must cite one whose `status`
   supports the use (OPEN/SKETCH citations invalidate the step;
   CONDITIONAL citations must propagate their hypotheses into this entry's
   `conditional_on`).
2. **Scope creep.** Did the edit widen the statement beyond what the cited
   sources prove? Statement text of extracted entries (`migration:` set from a
   source) is sacrosanct — any Statement drift from the controlling source is
   an automatic REJECT.
3. **Definition-as-theorem.** Was something "proved" true by construction?
   Demote to `kind: definition` / `status: DEFINED` or `STANDARD`.
4. **Hedge integrity.** Were hypotheses, conditionality notes, or
   does-not-claim language weakened or dropped? Restore them. Check
   `conditional_on` survived intact unless its discharge is the very content
   of the proof.
5. **Ledger soundness.** Proposed PL entries: load-bearing and true? Entry
   `## Lean Obligations` rows: real targets, not decorative? Status flip
   matches the proof actually present? Run
   `python .claude/skills/panepistimion-math-prof/regen_encyclopedia.py` — exit 0 is
   part of this gate.
6. **Verbatim-citation / no-analogy-convergence.** Spot-check quotes against
   sources character-for-character; verify the prover enumerated all
   authoritative occurrences before any reconciliation; cited ENC ids resolve
   and their names match.

## Tier mechanics

- **T1 (inline):** run the six gates yourself.
- **T2 (+1 independent verifier):** additionally dispatch one general-purpose
  subagent loaded with the panepistimion-math-prof **Authority Firewall** (universal
  + routed layer row; the GT* skills were retired 2026-06-10), given ONLY the
  entry and its cited sources (not the prover's reasoning), asked to
  independently re-derive the proof. Both you and the verifier must ACCEPT.
- **T3 (panel):** dispatch 3 specialist verifiers with distinct lenses
  (step-correctness; cross-spine consistency / seam fracture; status-and-ledger
  honesty) + 1 lead evaluator who synthesizes a Verified / Contradiction
  verdict (gtla-math-spine-review style — the Workflow tool's fan-out is
  appropriate). The flip requires unanimous verifiers.
- Prof witnesses (`math-prof`/`physics-prof`) are dispatchable only where
  registered; if absent, verify against the canonical source directly and
  state which path you used — never fabricate a witness verdict.

## Verdict (the gate)

Output exactly one:

- `ACCEPT` — gates pass (after any patches you applied). The driver proceeds
  to LEDGER.
- `REJECT UNTIL PATCHED` — list the failing gate(s) and required patches; the
  driver reverts the status flip and records `BLOCKED@adversary: <gate>`.

## Conventions & recurring corrections (autoskill-maintained)

(none yet)

## Pipeline position

Stage A of the `/omega-math-dev` loop. Prior: `/math-prover`. On ACCEPT the
driver runs LEDGER → COMMIT (`/github`). Independently invocable for ad-hoc
review of any entry.

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: NO_SELF_CERTIFICATION, AUTHORITY_REQUIRES_DESCENT, DIAGNOSTICS_ARE_NOT_PROOF, EVIDENCE_PATH_REQUIRED

**Family:** gtoc-gtla-papers (see [family_registry.md](../_shared/family_registry.md))
