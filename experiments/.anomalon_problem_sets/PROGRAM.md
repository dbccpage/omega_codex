# Anomalon Problem Sets — Condensed Program

Date: 2026-12-26. Base: main `0f9863741a3d2344439e8faa27432c5f9d47b900`.

This document is the condensate of three sources, reviewed the same day:

- `omega_engine_upgrades/` (upgrade_000, upgrade_001, upgrade_002)
- `mutation_policy.yaml`
- `open_problems.md`

Each surviving idea is stated below with its current status. Everything not
listed here was discarded; the discards are named at the end with reasons.
The three source locations are deleted in the same change that adds this
document. The ANA* problem folders are untouched; their revival analysis is
in `REVIVAL.md` in this directory.

## What survives

### P1. Fail-closed mutation policy for engine self-modification

From `mutation_policy.yaml`, stripped of its template machinery: an engine
that modifies its own artefacts operates under an explicit, machine-checkable
policy — allowed paths, per-cycle budgets, mandatory post-mutation checks,
rollback on failure, and an audit trail that records what changed.

Status: the *discipline* already exists in this repo in stronger form for
human/agent work (fail-closed evidence authority, PR gates, checker-bound
verification). What does not yet exist is a single policy artifact governing
the Omega Engine's own self-modification in those terms. That is the concrete
residue: one policy file, written against the engine's real paths and real
checkers, when self-modification is actually wired. The YAML template itself
is discarded (see below).

### P2. Prompt genealogy: record what worked, per problem class

From `omega_engine_upgrade_001.md` (the meta-loop design): route a problem by
its structure, record which prompt strategy produced a checkable result, and
reuse the record. The design doc's machinery (categorical router, tier
templates, confidence scores) is superseded — the idea survives because the
programme actually adopted it in a harder form: the Symbol Game / rewrite
protocol (LLMs make sparse checkable commitments instead of free prose) and
the Woland run discipline, where every run's actual conversations are kept in
its narrative record and the operads/antibodies learned from them stay
attached to the run. Status: absorbed; no further work owed to the source doc.

### P3. Page-curve universality in a finite toy model (computational)

From `open_problems.md` problem 3: in a finite model with a horizon
partition, pure interior states, and restriction by partial trace, compute
the radiation-entropy curve for increasing system size, normalize, and test
whether the curves converge to a universal shape. This is falsifiable,
offline, and exact-arithmetic friendly (finite-dimensional factors, rational
or algebraic entropies at small size).

Status: not done. Note the fence: `open_problems.md` refers to a
`page_curve()` implementation; no such function exists in the ANA000000004
code in this tree (verified by search of the folder), so the first step is
implementing the toy model, not running existing code. The result, whatever
it is, is a fact about the toy model — not evidence about black holes (see
REVIVAL.md, ANA000000008).

### P4. Information-losing restriction, priced exactly

From `open_problems.md` problem 1 (the "gluing anomaly"): the folder's Čech
computation only sees graph topology; the real question is what a restriction
map *loses* when it merges states. Restated in the language the repo has
since built: a report/restriction that identifies two states a demand
distinguishes has an obstruction, and the obstruction is checkable — this is
the report-decoder fiber law and the two-reports obstruction, with Lean
owners (`fm/lean/Math/InformationTheory/ReportFiberDescent.lean`;
`atlas/ANA-006-COGOPS/004_carrier_relative_first_contact/` for the transport
form). Status: the 1-categorical shadow of the question is answered by those
owners. The residue that is still concrete work: an exact-rational
information-loss functional on the finite presheaf models in ANA000000004,
tested for agreement/disagreement with the fiber obstruction on the same
carriers. Nothing stronger is claimed.

### P5. Magic Gap is a measurement, not a metaphor

From `omega_engine_upgrade_002.md` (Ω014) and the ANA000000003 papers: the
magic gap of a fermion-to-qubit encoding is a computable number, and the
estate owns real code for it — `src/review/magic_gap.rs` (grade-4 salvage
from the archive grading, PR #1635) and `src/review/meron_cluster.rs`.
Status: code exists, currently in `src/review/` awaiting a permanent home;
the open mathematical content is the Sign Problem folder's corrected
qualitative conjecture (REVIVAL.md, ANA000000003-The-Sign-Problem). The
upgrade doc's surrounding claims do not survive (below).

## What was discarded, and why

- **`mutation_policy.yaml` as a document.** A generic template for a
  hypothetical self-evolving ML system: placeholder addresses
  (`security-team@yourcompany.com`), a signature block, seccomp/SIEM/
  kill-switch machinery, and references to a shim and check scripts that do
  not exist in this repo. Only P1 survives it.
- **`omega_engine_upgrade_000.md`.** A raw session transcript (terminal log
  of an LLM working session on ANA000000001), not a specification. Its
  subject matter is the ANA000000001 folder itself.
- **`omega_engine_upgrade_001.md` as a design.** Superseded by the Symbol
  Game / Woland discipline (P2). Its reported results do not meet the
  repo's evidence standard: it lists "patterns discovered" for a Tier 0
  prompt whose own genealogy entry records 0 uses, awaiting LLM execution.
- **`omega_engine_upgrade_002.md`'s "Theory Validated" claims** (Born rule
  derived from sheaf structure, "classical limit = vanishing H¹", etc.).
  The sheaf/Born/causal bridges were refuted/bounded as stated by the
  estate's own 006 sheaf/Born/causal crosswalk (PR #1420);
  `fm/lean/Aleph/Sciences/ALEPH_OWNERS.md` records that no `*Sheaf*` owner
  exists and warns against asserting such bridges. The session-notes residue
  (build fixes, file lists) is v0-era history with no current referent.
- **`open_problems.md` problem 2** (Magic Gap as a Kan-extension universal
  property). No metric on the functor category and no universal property was
  ever supplied; in current language the question it gestures at is a
  decoder/transport existence question, which the fiber law answers in its
  domain. Nothing falsifiable remains once the rhetoric is removed.
- **`open_problems.md` as a document.** Its three problems are disposed of
  above: #1 → P4, #2 → discarded, #3 → P3. The framing letter (a model's
  reply about Jeremy's job situation) is not program content.
