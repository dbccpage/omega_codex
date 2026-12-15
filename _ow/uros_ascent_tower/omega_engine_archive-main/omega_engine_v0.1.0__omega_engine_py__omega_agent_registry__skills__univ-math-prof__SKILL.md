---
name: panepistimion-math-prof
description: Front-door router for the Omega Tower's mathematical spine and published papers, and the consolidated Authority Firewall (forbidden claims for all six tower layers; the per-layer GT* skills were retired 2026-06-10). Use when applying advanced mathematics or physics to the codebase -- higher category theory, homotopy type theory, sheaf theory, homological algebra, operads/lattices, obstruction calculus, representation transport, the authority tower, residuals/anomalons -- or when asking which paper, spine section, encyclopedia layer, or prof agent covers a math/physics need. Routes to the right spine section + ENC layer + prof agent; flags not-yet-in-spine math as a spine extension. Triggers on "apply advanced math", "which paper", "math spine", "higher category", "homotopy type theory".
user_invocable: true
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

# panepistimion-math-prof

A thin **knowledge router** for the Omega Tower's mathematics. It does NOT execute
a pipeline and it does NOT reproduce the math -- it points you at the right place
and the right expert. Mathematical content lives in the encyclopedia
(`omega_engine/research/encyclopedia/` — `indexes/by_layer.md`, `indexes/ledgers/`);
operational discipline lives in the **Authority Firewall** section below (absorbed
from the seven retired GT* layer skills, operator ruling 2026-06-10). The prof
agents are expert *witnesses* (they return PASS / CONDITIONAL_PASS / FAIL), not
pipeline stages.

## GTOC/GTLA compliance

This skill is the HOME of the Authority Firewall that the shared paper-compliance contract references — see **[gtoc_gtla_paper_compliance.md](../_shared/gtoc_gtla_paper_compliance.md)** §0. The firewall's universal + per-layer forbidden-claim rules below are canonical and are cited (not copied) by the paper skills. This skill mints no authority.

## The index lives next door

`spine_index.md` (in this folder) is the generated manifest: paper index
(id -> one-line claim -> path), the GTOC foundations tower index (`gt`-prefixed
ids over `omega_engine/general_theory_of_obstruction_calculus/papers/`), spine
section anchors, and the routing table.
**Always read `spine_index.md` first** -- it is the source of pointers.

## Routing procedure

1. **Name the math/physics need** in one sentence.
2. **Map to a primitive/layer** using the routing table in `spine_index.md`
   (5 primitives: Difference -> Repair -> Quotient -> Closure -> Authority;
   6 layers: Omega_d -> Omega_A -> Omega_chi -> Omega_O -> Omega_kappa -> Omega_LO).
3. **Point to the paper(s)** via the paper index.
4. **Dispatch to a prof agent** as expert witness — *if it is launchable here*.
   `math-prof` (category/homological/DGLA/root-system) and `physics-prof`
   (FSP/deformation/sheaf-Laplacian/gravity) exist as `.claude/agents/*.md` but are
   **not registered as Agent `subagent_type`s in every environment**. So: check the
   dispatchable agent list first; if a prof is present, dispatch it and relay the
   verdict. **If it is NOT dispatchable, do not block and do not fabricate a verdict**
   -- verify the claim directly against `canonical_omega_math_spine.md` and/or dispatch
   `substrate-architect` (which IS registered). State which path you used.
   **Reconciliation discipline:** before "fixing" a spine inconsistency, enumerate **every**
   authoritative occurrence (definitions AND theorems, not just the first), via grep. If two
   authoritative statements conflict, **add a disambiguation note — do NOT rewrite a formula**
   (rewriting one PROVED statement to match another is a semantic change that can introduce a
   third inconsistency). Never converge a summary by analogy from a single source. Cite theorems by
   name+number, not absolute line numbers — line pins drift when sections are inserted above (landing
   §0.2.5 shifted II.5/II.7 by 74 lines).
5. **If the math is NOT in the spine foundations** (foundations: Higher Category
   Theory, Homotopy Type Theory, Homological Algebra -- so e.g. **Langlands** is
   an extension, but HoTT / higher-category / homological route to existing
   sections): flag it as a **spine extension**, route to `math-prof` +
   `substrate-architect`, and defer to the Authority Firewall below so no
   authority is fabricated.

## Authority Firewall (consolidated forbidden claims)

Absorbed 2026-06-10 from the retired GT* layer skills (gtla-core,
gtfoc-obstruction, gtfda-authority, gtmur-transport, gtor-comparison,
gtta-anomalon, gttc-continuum) under the single-home ruling: math content lives
in the encyclopedia; discipline lives here. Any routed math work loads THIS
section in place of the former "routed GT* skill".

**Universal (all layers — formerly gtla-core):**

1. **NEVER** claim a proposal has authority without finite descent evidence
2. **NEVER** claim representation equivalence implies ontological equivalence
3. **NEVER** bypass terminalization to grant authority
4. **NEVER** claim continuum object (Ω_κ) membership implies authority
5. **NEVER** claim residual closure (Ω_ΛΩ) creates authority
6. **NEVER** silently mutate protected skeleton without loss ledger
7. **NEVER** claim coherence alone grants authority (coherence organizes, descent authorizes)
8. **NEVER** treat BudgetUnknown as NoRule (they are distinct terminals)
9. **NEVER** treat training loss as authority evidence
10. **NEVER** promote fallback/heuristic outputs to authority
11. **NEVER** reference downstream layers (Ω_κ, Ω_ΛΩ) in proofs for upstream layers (Ω∂ through Ω_O) — authority normalizes downward, proofs must not create circular dependencies
12. **NEVER** claim `PROVED`/`MACHINE-CHECKED` for more than the component actually verified — scope it and name the residual *declared* hypotheses ("located, not eliminated"). A check consuming pre-verified inputs certifies the classifier, not the upstream theorem
13. **NEVER** flip one status surface in isolation — discharging a theorem means reconciling all of {ledger statement block, summary row, math spine, master audit}; they routinely drift

**Layer-specific (distinctive prohibitions; the universal list always applies too):**

| Layer | Forbidden |
|---|---|
| Ω∂ (obstruction) | observers are passive — they never create obstruction; lift triggers only on context witnesses, never on obstruction mass alone; no identity without certified zero-difference; no congruence without preservation witness; no primitive-survivor naming without separability evidence; quarantined bridges never promote to theorem status; no physical/cognitive claims inside the core calculus; target-domain authority requires finite realization |
| Ω_A (authority) | fluency, confidence, majority vote, route success, and proposal membership do not imply authority; NoRule ≠ global falsity; BudgetUnknown never promotes to NoRule; an answer without a terminal tag carries no authority; descent-packet requirements are never skipped |
| Ω_χ (transport) | no free identity transport across representation change; lossy morphisms require loss ledgers; χ alone ≠ transported authority (Π_B^♯ still required); 2-cells must preserve D/V/τ/Λ/Loss; composition accumulates loss records; approximation error is never ignored |
| Ω_O (comparison) | comparison produces neither truth, consensus, nor authority; limits/colimits create no authority (component descent + certificates + loss ledgers + terminalization required); no omniversal object without construction; comparison defects carry no authority; weight-undeclared completions are ambiguous |
| Ω_κ (continuum) | authority is query-relative (`Auth_κ(X)` is shorthand for `Auth_κ(X; id)`); `Compat_χ` needs triple coherence, never pairwise certificates alone; GTTC-5 completeness is relative to the declared E_κ; certified equivalence `≃_χ` requires terminal preservation; conservativity requires `Cons_{Λ₀}(τ_I)`; renormalized transport requires the 4-component certificate |
| Ω_ΛΩ (residual closure) | anomalons create no authority; exposing residue ≠ proving the origin of a difference; CoherentUpTo(N) ≠ FullyCoherent; residuals never vanish without a ledger entry; budgeted checks never promote to global coherence; typed residue is not a metaphysical source |

## Regenerating the index

When papers are added/revised under `omega_engine/research/published/`, or the
canonical spine changes, regenerate:

    python .claude/skills/panepistimion-math-prof/regen_spine_index.py

This is **regeneration, not hand-editing** -- never edit `spine_index.md` by hand.

## Building The Finite Library

The Finite Library is generated from the ENC. It is a typed graph view for audit
and archive-safety decisions; it is not a new proof authority and it must not
upgrade theorem status.

Run the full local rail in this order:

    python .claude/skills/panepistimion-math-prof/regen_encyclopedia.py
    python .claude/skills/panepistimion-math-prof/finite_library/cli.py build
    python .claude/skills/panepistimion-math-prof/finite_library/cli.py check
    python .claude/skills/lib-encyclopedia-librarian/scripts/encyclopedia_audit.py --library-root omega_engine/research/encyclopedia/library

`finite_library check` exits `0` for clean, `1` for repairable obstructions, and
`2` for hard blockers or missing artifacts. Archive/delete/stub operations are
allowed only for source certificates with `safe_to_archive: true` and a Borges
result that does not block the operation.

If `regen_encyclopedia.py` fails on the known legacy/domain vocabulary
(`kind: doctrine`, `status: IMPLEMENTATION-CHECKED`, `lean_status: NOT-NEEDED`,
`migration: MANUAL`, or a bare non-namespaced alias — typically Kaggle/product
domain entries), do **not** hand-edit them one by one. Run the idempotent,
governance-safe conformer (it maps the legacy vocabulary to the nearest canonical
schema value — `doctrine→proposition`, `IMPLEMENTATION-CHECKED→INTERPRETIVE`,
`NOT-NEEDED→NOT-PLANNED`, `MANUAL→VERIFIED` — adding no new enum values):

    python .claude/skills/panepistimion-math-prof/conform_legacy_entries.py --check   # report / CI / pre-commit
    python .claude/skills/panepistimion-math-prof/conform_legacy_entries.py --fix     # rewrite in place

`--check` exits non-zero if any entry is non-conforming (wire it as a pre-commit
hook so domain entries are conformed before they land, instead of blocking the
shared index). regen's failure message points here automatically.

## Governance

This skill is **stable doctrine**. How autoskill is allowed to update it (and the
GT* skills) is defined in `.claude/skills/_shared/meta_skill_governance.md`.

## Related

- Doctrine: the Authority Firewall above (the seven GT* layer skills were
  retired 2026-06-10 and absorbed here); `operad-lattice` remains a live skill.
  Math content: encyclopedia `indexes/by_layer.md` + `indexes/ledgers/`.
- Witnesses: `math-prof`, `physics-prof` (dispatchable only where registered; else
  verify against the spine directly), `substrate-architect` (registered)
- Spine: **ARCHIVED-FROZEN** at
  `omega_engine/research/archive/math_spines_v002/canonical_omega_math_spine.md`
  (v1.5.2; M3 flip 2026-06-10 — the **encyclopedia is canonical**; resolve
  legacy spine citations via the archive). `regen_spine_index.py` still reads
  it for the anchors section (its glob tolerates the archive). Land NO new
  spine edits — all new mathematics is authored as encyclopedia entries.

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: NO_SELF_CERTIFICATION, AUTHORITY_REQUIRES_DESCENT, DIAGNOSTICS_ARE_NOT_PROOF, EVIDENCE_PATH_REQUIRED

**Family:** gtoc-gtla-papers (see [family_registry.md](../_shared/family_registry.md))
