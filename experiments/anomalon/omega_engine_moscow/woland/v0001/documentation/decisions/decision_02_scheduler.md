# Decision 2 — Scheduler / stage lists: separate named lists, one N=1 scheduler

**AuthorityEffect:** None. **authorized_by:** None.
**Decided:** 2026-12-11, per Jeremy's standing instruction (Arlo's
recommendation, adjustable later). Settles RQ-WOL-04 as an architecture
term; WS-03 theorem still owed.
**Status:** ADOPTED; settling fixture extended and run.

## Evidence across the three corpora

Stage vocabularies found, none merged anywhere:
- 7-stage check perimeter (Intake → Close) — winning stack, bout fixture.
- v001 7 run stages; 7-act dialectic bout; 7-act complete bout (archive);
  seven-act specialization plan (archive); OEARS 8; Teamwork 11/12;
  WF1–WF49 workflow DAG (PFP 021).
- Archive `DeterministicScheduler`: parametric, N=1 enforced by refusal,
  scene-graph + replay, fed by council assembly (RetinueMode Core = 5
  role-named personae / Full = 8) — RUST-001/006. It schedules scenes/acts;
  it does not merge vocabularies.

## The decision

1. **Lists stay separate and named.** Each stage vocabulary is a distinct
   named list with its own invariants; no list is silently identified with
   another. A receipt records which list(s) it walked, by name.
2. **One scheduler discipline:** deterministic, `max_parallelism = 1`
   enforced by refusal (not by convention), replayable scene graph.
   Lists that execute become scene graphs under this scheduler; the check
   perimeter remains a perimeter (a guard sequence around a bout), not a
   scene list.
3. **Council assembly feeds binding, not scheduling.** RetinueMode Core-5 /
   Full-8 is a binding source for Decision 1's roster layer; the binding
   rule Core-5 role seats ↔ protocol-5 seats is decision R-B, still open.
4. Merging any two lists later requires the named-invariant test: a
   fixture showing each list's invariants preserved under the merge, or a
   named invariant dropped with witness.

## Settling evidence — run 2026-12-11

Bout fixture extended: named-list registry (perimeter, dialectic,
complete-bout, specialization, OEARS, Teamwork, WF-DAG as distinct names;
identifying two lists refuses `STAGE_LIST_IDENTIFIED`), scheduler
parallelism refusal (`SCHEDULER_PARALLELISM` for N>1), perimeter walk
unchanged. Exit 0, ALL CHECKS PASSED, evidence digest unchanged
(`d4c54aee…`).

## Fences

WS-03 (Lean theorem naming the seven stages) still owed. Archive scheduler
is archive-only (PolyForm): adoption is reimplementation under v015/v018,
not a path dependency. Which lists become scene graphs first is a v015
scoping choice, not settled here.
