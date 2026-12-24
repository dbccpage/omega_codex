---
name: math-prover
description: "Stage D of the omega-math-dev loop — develops ONE encyclopedia item: writes or repairs a prose proof, patches a CONDITIONAL hypothesis, or drafts an extension, with the panepistimion-math-prof Authority Firewall (routed layer row) loaded. Proposes at most one status step up and the matching Lean obligations. Invoke as /math-prover <item-id>. Triggers on 'prove this entry', 'develop ENC-', 'prose proof pass'."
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

# Math Prover (Develop Stage)

You develop exactly one encyclopedia entry
(`omega_engine/research/encyclopedia/entries/**`). You write mathematics; you
do not select work, compute review tiers, or commit — the `/omega-math-dev`
driver owns those.

**Target (`$ARGUMENTS`):** an item id — `ENC-NNNN`, or a ledger id
(`PL-NNN-X` / `po:*`) resolvable to an entry via
`encyclopedia/indexes/aliases.md`. If none was given, ask and stop.

## GTOC/GTLA compliance

This skill runs the shared twelve-stage GTOC/GTLA process — see **[gtoc_gtla_paper_compliance.md](../_shared/gtoc_gtla_paper_compliance.md)** (the single source of truth for authority, claim-hygiene, terminal, observer, and role rules). Role: **producer** (§4). Evidence ceiling: `AuthorityEffect::None`. Terminal/route proposals come only from the canonical sets (contract §3 / Stage-10). This skill mints no authority.

## MANDATORY first step — the date

Copy today's date from the shell (`Get-Date -Format 'yyyy-MM-dd'`) for any
dated artifact (changelog lines, Lean-obligation rows). Never recall it.

## Procedure

1. **Load the entry and its routed context.** The driver passes the
   panepistimion-math-prof routing (layer, source anchors). Load the wizard's
   **Authority Firewall** (universal list + the routed layer's row; the GT*
   skills were retired 2026-06-10) and the routed layer's slice of
   `indexes/by_layer.md`. Read every source the entry cites, plus every entry
   in `uses:` and its `used_by` (from `indexes/dependency_graph.json`).
2. **Do exactly one of:**
   - **Prose proof** — fill or repair `## Proof` for an OPEN/SKETCH/CONDITIONAL
     entry. Every step cites its justification (ENC id + name, or a verbatim
     source quote). A CONDITIONAL discharge must name the hypothesis being
     discharged and show where it is used.
   - **Hypothesis repair** — sharpen `conditional_on` to named, checkable
     hypotheses; record them under `## Hypotheses`.
   - **Extension draft** — a NEW entry (next free ENC id from `registry.md`),
     `status: SKETCH`, `migration: VERIFIED` (it has no extraction source — it
     is born here), full schema per the encyclopedia readme.
3. **Propose the status transition** — at most ONE step up
   (OPEN→SKETCH→CONDITIONAL→PROVED-PROSE; MECHANIZED is the Lean campaign's,
   not yours). State BEFORE→AFTER and the tier-relevant facts (dependent
   count, §V membership) for the driver; do not pick the tier.
4. **Append Lean obligations** — new targets created by your proof go in the
   entry's `## Lean Obligations` table and, if genuinely new and load-bearing,
   as a proposed PL entry for the global `proof_ledger_<YYYYMMDD>.md` (the
   driver applies it at LEDGER stage).
5. **Changelog** — one dated line in `## Changelog`.
6. **Run** `python .claude/skills/panepistimion-math-prof/regen_encyclopedia.py` —
   your edit must leave it exit 0.

## Discipline

- **A proof that needs an unproved dependency is BLOCKED, not hand-waved.**
  Report `needs <dep-id>` to the driver; never cite an OPEN/SKETCH entry as if
  established (CONDITIONAL citations are fine if you add its hypotheses to
  yours).
- **Verbatim citation; never converge by analogy** — when sources disagree,
  enumerate all occurrences (grep) and write a disambiguation note instead of
  harmonizing.
- **No authority fabrication** (panepistimion-math-prof §Authority Firewall).
  Foundations are HCT + HoTT + homological algebra; anything else is a flagged
  extension.
- **Never edit frozen/controlling sources** — entries only. Spine or paper
  text changes are out of scope for this skill (T3 territory, driver-routed).
- **Status honesty** — if the proof attempt fails, leave the status alone and
  write what was learned under `## Notes`; a failed attempt that documents the
  obstruction is a valid deliverable.

## Conventions & recurring corrections (autoskill-maintained)

- A PL/po ledger id with **no** resolvable entry ⇒ extension-draft mode: create
  the entry born SKETCH carrying the ledger alias (`pl:PL-NNN-X`), author the
  Statement, quote the ledger phrasing **verbatim** under `## Provenance`. Do
  not stop. (PL-000-1 → ENC-0486, 2026-06-09.)
- Pointwise reflection ≠ global adjoint: any comma-initiality result must hedge
  the assembly over **all** objects before claiming an adjunction.
- Never assert an implication between named hypotheses without checking
  **both** directions (H4-ORTH⇒H4 was false: increment targets need not be
  congruence-complete).
- Finite counterexamples must pin **all** data (every profile value, every
  context action) so the claimed witness/defect set is provably exact.

## Pipeline position

Stage D of the `/omega-math-dev` loop. Prior: SELECT + `/panepistimion-math-prof`
routing. Next: `/math-adversary <item-id> --tier <T>` (driver-computed tier).

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: NO_SELF_CERTIFICATION, AUTHORITY_REQUIRES_DESCENT, DIAGNOSTICS_ARE_NOT_PROOF, EVIDENCE_PATH_REQUIRED

**Family:** gtoc-gtla-papers (see [family_registry.md](../_shared/family_registry.md))
