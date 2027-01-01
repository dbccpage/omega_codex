# Two Ships Walk: scaffold report (AuthorityEffect: None)

## Outcome

No rounds were run. This folder lands the complete 30-step walk
specification (`walk_spec.md`, TS-001…TS-030), a runner modelled on the
Regge Walk Expedition I runner (`run_two_ships_walk.py`, budget hard-set
to USD 0 so it refuses to call anything until an operator lifts it), and
this report. Spend so far: USD 0. Model calls: 0.

## Why not run

- sg0's live transport is deliberately unavailable in the harness
  (`../README.md`: `LIVE_TRANSPORT_UNAVAILABLE`); the Regge Walk's
  direct-call route was the operator's own, outside the harness.
- The operator stopped the earlier autonomous Regge Walk on token
  budget; no spend limit for this walk was given in the commission.
- The commission itself (the planning file landed by PR #1966) asks for
  the walk to be *built*; running it is a separate operator decision.

## What the walk is built to settle

Exactly one of: (a) a separating combined record (clock readings +
transported spin + Bell outcomes on one trial-ID join) that neither the
flat-space/fixed-circuit explanations nor a classical-carrier account
reproduces, on stated terms; (b) a no-separation result on those terms;
or (c) an honest UNRESOLVED naming the sticking step. The prior position
it must beat is ANA-200's own TS-V-10 (NOT DERIVED: a flat realization
of the whole joint record exists on the §7 terms), and the forcing test
it must pass is TS-017…TS-019: presentation + demand must force the
CHSH bound to exactly 2√2 — not 2, not 4 — or be recorded as forcing
nothing.

## Supports / does not support / next test

- Supports: nothing yet. A specification is not evidence.
- Does not support: any claim about gravity, carriers, or the combined
  record. None is made.
- Next test: operator sets a model and a spend limit in
  `run_two_ships_walk.py` (BUDGET_USD), runs TS-001…TS-030, and this
  report is replaced by the consolidated report in the Regge Walk
  format (outcome, move-class tally, what the walk reported, operads
  and antibodies mined, supports / does not support).
