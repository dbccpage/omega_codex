# Rung 6 — Forced Mandate, Situated Inquiry, Proxy Lock (`T-21`, `T-22`, `T-23`)

- **Rung ID:** `ANA-007-R6`
- **Purchases:** `T-21` FORCED-COLLECTIVE-ACTION, `T-22` SITUATED-INQUIRY-4E, `T-23` PROXY-LOCK
- **Holds On (Terms):** Rung 5's stable 5-v-5 split
- **AuthorityEffect:** None.

## Five-Step Transfer Table

| Step | Held from previous | Purchase | Construction | New capability | Residue (still unreachable) |
| --- | --- | --- | --- | --- | --- |
| 1 | stable split | — (counterfactual) | rerun R0–R5 with rung-6/7 purchases withheld | the event log holds zero physical events | this is a negative result, not a capability |
| 2 | stable split | `T-21` FORCED-COLLECTIVE-ACTION | proposals `P1`/`P2`; authorization denied; abstention absent; tally 5–5; choice mandatory | a mandatory unresolved decision (claims 210 / 230) | report-level deadlock only |
| 3 | mandate | `T-22` SITUATED-INQUIRY-4E | reports indexed to the inquiring situation; authority index-local (claim 110) | situated records; no global index | no substrate for the deadlock to act on |
| 4 | mandate | `T-23` PROXY-LOCK | the proxy assertion is locked; grievance targets the holder | escalation with an address (claims 120 / 220) | escalation is still a report event |
| 5 | all above | — | the deadlock sits at 5–5 with every path internal-blocked | the pre-conflict state, fully specified | bodies not yet purchased |

## Claim Cards

**ANA-007-C23**
- claim: rerunning rungs 0–5 with the rung-6/7 purchases withheld, the event log holds zero physical events — physical conflict is not implied by anything so far.
- buys: — (counterfactual check; no new Term)
- countermodel: none needed — this is itself the negative witness; the log contains only report / polarity / kernel / escalation-class events.
- obstructs: any derivation of the fight from R0–R5 machinery.
- witness: Python receipt `R6-C23` (the scan is executed in the script).

**ANA-007-C24**
- claim: the mandate forces exactly one of `{P1, P2}` with authorization denied and abstention absent from the option set; the tally ties 5–5 and the decision stays unresolved and yet mandatory (claims `210_technological_choice_and_authority`, `230_matching_warrant_to_mandate`).
- buys: `T-21`
- countermodel: the abstention-legal purchase (control 1) — the forced choice voids; the deadlock never becomes mandatory (Lean `Cosmos.control1_peace`).
- obstructs: internal voiding of the mandate.
- witness: Python receipt `R6-C24`.

**ANA-007-C25**
- claim: inquiry is situated (claim `110_situated_inquiry_coupling_feedback_and_retained_distinctions`): the same content under two situations gets two index-local records, none global.
- buys: `T-22`
- countermodel: a view-from-nowhere purchase — one global index for all 10 observers collapses the polarity layer into a single report; the factions lose their epistemic ground.
- obstructs: global-index authority records.
- witness: Python receipt `R6-C25`.

**ANA-007-C26**
- claim: with the proxy locked, disagreement escalates to the proxy holder (`O1`), not to the item (claims `120_…suppression_of_correction`, `220_circulation_and_shared_warrant`).
- buys: `T-23`
- countermodel: free proxy retraction — A drops ¬P at no cost and the escalation loop breaks.
- obstructs: re-targeting escalation back to the item while the lock holds.
- witness: Python receipt `R6-C26`.

## Discriminating Pair `(x, y)`

- `x` = the collective decision under `T-21` (option set `{P1, P2}`); `y` = the same decision under the countermodel purchase (abstention legal).
- `R(x) = R(y)` — identical tally (5–5), identical proposals, identical authorization refusal.
- `A(x) ≠ A(y)` — `x` is mandatory-and-unresolved; `y` is legal-and-void.

## Lower-Bound Quadruple

task: void the forced choice by internal acts on the locked proxy · comparison class: all internal acts available to either faction · cost measure: re-openings of the item · bound: **0** (suppression is absorbing; only the abstention purchase voids the mandate).
