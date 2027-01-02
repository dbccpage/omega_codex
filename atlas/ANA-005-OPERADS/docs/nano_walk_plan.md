# Nano Plan for the 25-Step Operad Walk + Authorized-Run Package

Companion to [operad_walk_prompt.md](operad_walk_prompt.md) (the manual
path is primary; this file is the scripted alternative). **Setup only:
no provider call was made in the commission that produced this file, and
none is authorized by it.** The run executes only on Jeremy's explicit
authorization of the final command and caps below.

## Compatibility finding (not smoothed over)

Omega Engine Nano (`experiments/sg0/_omega_engines/omega_engine_nano`;
README.md, `code/cli.py`, `code/basins.py`, `code/prompts.py` read in
full; blobs identical at current main and at
`837c094e1a6eee4fd7281cf5da86831c1e2b6632`) is a Woland research harness:
the model proposes a claim + optional structured finite check; the host
checks the payload and records role/basin/full request/result/cost/
previous receipt in a hash-linked ledger; offline replay is supported;
`code/basins.py` `validate_basin_streak` refuses a 4th consecutive
dispatch in the same basin.

**A 25-step / 12-basin walk will NOT load in Nano as-is.**
`code/prompts.py`:

- `PLAN_NAMES` (lines 47–52) limits basin names to exactly
  {`Symbol Game`, `Antibody`, `Operad`, `Cross-examination`}.
- `load_plan()` (lines 58–72) parses a Markdown plan table but
  **enforces exactly 20 numbered steps in order** (lines 68–69:
  `if [step.number for step in steps] != list(range(1, 21)): raise
  ValueError("campaign requires exactly the 20 numbered steps in
  order")`). (Correction to the looser claim that the plan is
  "hard-coded": the plan file is caller-supplied — `cli.py` line 13,
  `DEFAULT_PLAN = the_two_rules/plan.md` — what is hard-coded is the
  20-step enforcement, the blind-step set, and the dependency map.)
- Blind steps are fixed at `(4, 16)` (line 66).
- `DEPENDENCIES` (lines 53–55) is the Two Rules campaign's map:
  `{6:(1,2), 9:(1,5), 10:(6,9), 11:(3,8), 13:(1,4,9), 15:(3,7,11),
  17:(9,16), 18:(12,16,17), 19:(11,15,18), 20:(4,8,12,16,18,19)}`.

### Required generalization (named open migration item — NOT done here)

In `code/prompts.py`, and nowhere else:

1. Replace the literal `list(range(1, 21))` check with a parameter
   `expected_steps` (default 20 for backward compatibility with the Two
   Rules campaign); the operad walk passes 25.
2. Extend `DEPENDENCIES` with entries for steps 21–25 (proposed:
   `21:(7,8), 22:(21,), 23:(3,13), 24:(23,18), 25:(1,…,24)` expressed
   as the full prior-step tuple the loader accepts) — or generalize it
   to be read from the plan file. Either is a code change Jeremy
   reviews; the table below assumes the existing entries for 1–20 are
   kept and 21–25 are added.
3. Parameterize the blind-step set `(4, 16)` (e.g. a loader argument);
   the operad walk proposes blind steps **(4, 16, 24)** so the final
   speculative pair is probed without prior findings, matching Nano's
   blind-step semantics (no prior findings, no repetition warning).
4. `PLAN_NAMES` needs no change: the plan table below maps all 25
   questions onto Nano's existing four basins.

Until this change lands and is validated in preview/offline mode, the
walk is **not claimed runnable** in Nano. The generalization was not
implemented in this commission: the working clone is under an
execution-risk fence (no clone code run or edited), so no preview or
offline validation was run either. Both are listed as open checks in
`operad_system_specification.md`.

## Nano plan table (load_plan row format)

Basin assignment respects the max-3-consecutive-basin streak rule
(no basin appears more than twice consecutively). "Assignment" is the
question text abbreviated; the full text lives in
`operad_walk_prompt.md` under the same question number.

| number | Basin | assignment | deliverable |
|---|---|---|---|
| 1 | Symbol Game | Q1: Is Glyph a colour, Inscription a derived list colour, or is the wire a presentation of Demand/Report/Result sorts? | Colour assignment for the Symbol Game layer |
| 2 | Symbol Game | Q2: Merge test — Glyph vs E3; exhibit a substitution legal for name-only colours that must be refused | Merge verdict + what colours carry beyond names |
| 3 | Operad | Q3: One operation schema (five-field ports, guard, effects, obligations, evidence) expressing forge, sieve, DemandRewrite.compose | Unified operation record |
| 4 | Operad | Q4: Stress the schema with the nullary meta-operad-verifier and the arity-5 omega-old-man-red-team | Schema verdict or bounded revision |
| 5 | Operad | Q5: Admissibility as port-level middle-agreement; classify field disagreements | Core admissibility rule |
| 6 | Cross-examination | Q6: Is curl a middle mismatch or a second obstruction species (residual = \|curl\|)? | Obstruction taxonomy verdict |
| 7 | Operad | Q7: Unit policy — which unit laws, which layers, which evidence class | Unit policy table |
| 8 | Cross-examination | Q8: Smallest supported triple for the slot-shift associativity check, or prove none exists yet | Associativity witness plan or named gap |
| 9 | Antibody | Q9: Taxonomy of guards — operation, port field, or admission precondition; assign every cited guard | Guard taxonomy |
| 10 | Antibody | Q10: Defence-in-depth — the REQUEST_MISMATCH downstream refusal: two guards or one guard + accident? | Guard composition rule |
| 11 | Operad | Q11: One receipt schema honouring the Lean Receipt Prop and the workflow receipt record | Receipt schema with not-attested fields |
| 12 | Cross-examination | Q12: Narrative erasure + collision-blocked replay — impossible by construction, or permanent obligation? | Receipt obligation verdict |
| 13 | Symbol Game | Q13: The seat operad — Hella/Begemot/Koroviev/Woland as operations; where does budget live? | Woland layer operation set |
| 14 | Cross-examination | Q14: Begemot constructs one candidate — does the seat operad still typecheck? Direct vs composed routes | Routing invariant or core problem statement |
| 15 | Operad | Q15: Substitution as section composition — the section for a slot, the roles of up/down | Substrate claim, bounded |
| 16 | Cross-examination | Q16: Newman measure on substitutions; the no-join fork as a substitution with no composite section | Substrate claim boundary |
| 17 | Operad | Q17: Residual policy — exact vs contractive vs unknown; which residual vocabulary survives | Residual policy |
| 18 | Antibody | Q18: Classify "exhausted" (Two Rules) — residual zero, refusal, or third state? | Residual policy amendment or refusal |
| 19 | Operad | Q19: Enrichment (costs, grades, lifecycle) as an orthogonal axis — still the same operad? | Enrichment design + first non-corpus sentence marked |
| 20 | Cross-examination | Q20: Budget — guard, obligation, or colour? Defend against the dispatch-once failure | Budget placement decision |
| 21 | Operad | Q21 (speculative): Homotopy-coherent extension — associators as operations; a receipt for an associator | PROPOSAL: coherence extension |
| 22 | Cross-examination | Q22 (speculative): Does coherence dissolve the no-join fork obstruction — progress or loss? | PROPOSAL: coherence verdict |
| 23 | Operad | Q23 (speculative): Self-hosting operad — operation records as colours, admission as the composition guard | PROPOSAL: self-hosting design |
| 24 | Antibody | Q24 (speculative): Would admission-guarded self-hosting have refused bulk ingest DEF-OP-01? The AlephIR Lift-without-Forget probe | PROPOSAL: self-hosting stress verdict |
| 25 | Cross-examination | Q25: Cross-basin synthesis — recheck the three worked workflows; final attempt to break the three strongest surviving rules | Revised spec + decision log + workflow recheck |

## Ready-to-authorize run package (SETUP ONLY — do not execute)

Model: `deepseek/deepseek-v4.1-flash-1214` — the model ID in Nano's
README at `837c094e` (advertised there: 393,216 max completion tokens,
1,048,576 context). No newer DeepSeek model ID was found in the corpus
at the working head during setup; if the provider listing has moved on
by run time, Jeremy picks the successor at authorization.
Tokens: `--max-output-tokens 393216` — the model's advertised maximum
(Jeremy's direction: "use max tokens for the model").
Cap: `--max-usd 0.50` — **set by Jeremy** (2027-01-01 18:29 EST), the
binding number. Per-call: `--max-call-usd 0.02`, derived as
$0.50 ÷ 25 steps (derivation labelled; not a second Jeremy-set figure).
Note Nano's own caveat: cost caps are retrospective (checked from
recorded costs), not provider-enforced.
Ledger: a fresh path under `experiments/sg0/` named for this walk:
`experiments/sg0/operad_walk_2027/ledger.jsonl` (created by the run;
nothing at that path was created during setup).
API key: `OPENROUTER_API_KEY` is sourced at run time from Jeremy's
local `.env` (his statement, 2027-01-01 18:29 EST). It was not read,
searched for, or recorded during setup, and must never be pasted in
chat. If the run environment lacks it, the run does not start — that
is a run-time fact, not a setup blocker.

```bash
# SETUP ONLY — do not run until Jeremy authorizes this exact command.
# Prerequisite: the prompts.py generalization above has landed.
set -a; source .env; set +a   # provides OPENROUTER_API_KEY from Jeremy's local .env
python -m omega_engine_nano.code.cli openrouter \
  --model deepseek/deepseek-v4.1-flash-1214 \
  --plan atlas/ANA-005-OPERADS/docs/nano_walk_plan.md \
  --steps 25 \
  --max-output-tokens 393216 \
  --max-usd 0.50 \
  --max-call-usd 0.02 \
  --ledger experiments/sg0/operad_walk_2027/ledger.jsonl
```

(Flag names follow the Nano README's openrouter shape; `--plan` and
`--ledger` spellings to be confirmed against `code/cli.py` at run time
— the setup verified the mode name `openrouter` and the existence of
`--max-usd`/`--max-call-usd` requirements on the relay path from the
README and connector reads, and lists exact-flag confirmation as part
of the pre-run preview step.)

**Zero-cost validations still owed before any paid run** (none run in
this commission, clone under execution-risk fence): (1) implement the
`prompts.py` generalization; (2) `preview` mode against the plan table
above — shows the 25 requests, no calls; (3) `offline` mode with the
scripted fixture — zero cost. Only then does the command above go to
Jeremy for his explicit go.
