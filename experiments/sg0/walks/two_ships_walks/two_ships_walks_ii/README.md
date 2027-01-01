# Two Ships Walk — Symbol Game Nano `two_ships_walk` (AuthorityEffect: None)

A 30-step Symbol Game Nano in `experiments/sg0`, commissioned by the
planning file `experiments/weekend_cleanup/two_ships.md` (landed in the
repo by PR #1966; deleted by the PR that lands this scaffold).

## The question

From the planning file, in the operator's terms: two ships — nothing so
far needs gravity. Flat space explains the film experiment, and a fixed
circuit matches the clock experiment's scores. ANA-200's own verdict on
the stated terms is already in its ledger (§14, TS-V-10: **NOT
DERIVED** — the whole joint record so far has one flat realization).

The walk's target is therefore exactly one of two outcomes:

1. **A separating combined record.** One single record — clock readings,
   transported spin, and Bell outcomes, joined on one trial-ID schedule —
   that *neither* the flat-space/fixed-circuit explanations *nor* a
   classical-carrier account can reproduce, stated with the exact terms
   (comparison schedule, transport class, join rule) on which the
   separation holds; or
2. **A no-separation result.** A proof, on the walk's stated terms, that
   no such combined record exists — i.e. the residual really is zero and
   the "two ships problem" is a presentation artefact on those terms.

Either outcome closes the question as posed. A walk that ends with
neither — only more structure — is a failed walk, and its REPORT must
say so.

## The operator's fences (from the planning file)

- **No quantum carrier.** There is no ontologically true "quantum
  carrier"; every record anyone holds is classical. Hilbert space is
  bookkeeping, not a place. The walk may not answer a separation demand
  by positing a non-classical carrier; it must say what, in presentation
  + demand terms, produces the correlations.
- **Presentation + demand, not ontology.** There is no ontological Bell
  problem and no ontological quantum problem on this view: a
  presentation meets a demand, and phases, rotation and azimuthal angles
  are created in meeting it. The walk's job is to make that precise
  enough to be wrong: if presentation + demand forces exactly the
  quantum CHSH bound 2√2 — not the classical 2 and not the PR-box 4 —
  the framing has content; if it forces nothing, it is a poem and the
  walk must record that.
- Ships carry no people in this walk. Qualia is out of scope by the
  operator's own instruction; the ships are clocks, spin transporters
  and Bell stations, nothing more.
- Exact rationals only in every finite check. No floating point in any
  certificate. Claim statuses are the Symbol Game set (PROVED, CHECKED,
  ASSUMED, CONJECTURE, UNRESOLVED); a finite check is evidence for its
  finite payload only.

## Status: specified, NOT RUN

This folder is the complete walk specification: `walk_spec.md` carries
the 30 step tasks (TS-001…TS-030) in the Expedition I format of
`../regge_walk/` (fixed HEADER, compact ledger, RECORD schema), and
`run_two_ships_walk.py` is the runner modelled on
`../regge_walk/run_walk.py`, with the PR #1972 review fixes: the
budget is enforced before dispatch against a conservative per-call
bound, the scheduled task is sent in every prompt (a model's
`next_prompt` is only a subordinate refinement, never a replacement),
and the host validates the TS-030 closing record against the stored
TS-026/TS-028 audit records before accepting any closing outcome.
Separation itself is defined by the TS-012 permitted-set test: a
witness must fall outside the joint records each of the flat, circuit,
and classical-carrier explanations permits — a same-report pair alone
separates nothing. No step has been executed:
sg0's live transport is deliberately unavailable (see `../README.md`),
the earlier walks were stopped on token budget by the operator, and no
spend was authorized for this pass. `summary.json` records the not-run
state; `REPORT.md` records what exists and what is owed. Running the
walk is one operator decision (model + spend limit) away.

## Layout (when run)

```
two_ships_walk/
├── README.md                  # this file
├── walk_spec.md               # the 30 step tasks, with the seed record
├── run_two_ships_walk.py      # runner (NOT RUN in this pass)
├── summary.json               # {"status": "NOT_RUN", "rounds": []}
├── REPORT.md                  # scaffold report
└── expedition_i/
    └── TS-001/ … TS-030/      # per step, when run: prompt.txt,
                               # response.md, record.json, usage.json,
                               # raw.json — exactly the regge_walk
                               # Expedition I five-file shape
```
