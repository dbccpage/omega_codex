# Rung 7 — Embodiment, Rule-224 Deadlock, the Fight, and the Four Controls (`T-24`..`T-28`)

- **Rung ID:** `ANA-007-R7`
- **Purchases:** `T-24` EMBODIMENT, `T-25` VETO-DEADLOCK-224, `T-26` EXIT-COST-ORDER, `T-27` INJURY-MARGINAL, `T-28` NEG-CONTROL-PROTOCOL
- **Holds On (Terms):** Rung 6's report-level deadlock
- **AuthorityEffect:** None. The fight event below is a formal transition on purchased bodies; it carries no assertion about real persons, teams, or events.

## Five-Step Transfer Table

| Step | Held from previous | Purchase | Construction | New capability | Residue (still unreachable) |
| --- | --- | --- | --- | --- | --- |
| 1 | report deadlock | — (attempt) | a physical event from the deadlock alone | refused: the deadlock has no substrate | no bodies exist |
| 2 | report deadlock | `T-24` EMBODIMENT | bodies `b_i` (member 7 = 6, others 8); utilities `u_F1 ⊥ u_F2` | a substrate the deadlock can act on | no decision rule yet |
| 3 | embodiment | `T-25` VETO-DEADLOCK-224 | zero-veto passage; every proposal vetoed | the council deadlock (claim 224) | exit still unpriced |
| 4 | deadlock | `T-26`, `T-27` | `c_exit = 12 > c_conflict = 5`; injury margin `b_j < b_needed = 7` | exit priced above fighting; the injury witness is member 7 | the fight transition not yet fired |
| 5 | all conditions | `T-28` NEG-CONTROL-PROTOCOL | the fight event fires once; then the four single-flip controls rerun | the fight is witnessed as purchased and optional | nothing: the ladder is complete |

## Claim Cards

**ANA-007-C27**

- claim: bodies with finite budgets and orthogonal faction utilities are purchases: `u_F1(P1) > 0 > u_F2(P1)` and `u_F2(P2) > 0 > u_F1(P2)` — each collective proposal is strictly worse for the other faction.
- buys: `T-24`
- countermodel: the no-bodies world — the conflict has nothing to consume; proposers walk away from statements at zero cost.
- obstructs: physical conflict without an embodiment purchase.
- witness: Python receipt `R7-C27`.

**ANA-007-C28**

- claim: under rule 224 (zero-veto passage) with orthogonal utilities, every proposal is vetoed: `passes(P1) = passes(P2) = false` — the 10-subject council deadlock.
- buys: `T-25`
- countermodel: a simple-majority purchase — P1 passes 5-to-5-with-vetoes-ignored; the deadlock dissolves and coercion is purchased instead.
- obstructs: deadlock-free collective decision without a new rule purchase.
- witness: Lean `Cosmos.veto_deadlock` (axioms: none); Python receipt `R7-C28`.

**ANA-007-C29**

- claim: the fight transition fires exactly once, under the joint conditions deadlock ∧ forced ∧ `c_exit > c_conflict` (here `12 > 5`); it carries `authority: "None"` and is a purchased transition, not a theorem.
- buys: `T-26` (with `T-21`, `T-24`, `T-25` held)
- countermodel: `c_exit < c_conflict` (control 2) — the faction splits peacefully; the fight does not fire (Lean `Cosmos.control2_peace`).
- obstructs: deriving the fight from the deadlock alone.
- witness: Python receipt `R7-C29` (the event log holds exactly one physical event).

**ANA-007-C30**

- claim: the fight consumes budget from every participant; the weakest body sits below the requirement — `b_7 = 6 < b_needed = 7` — and is the injury witness; a strong member (`b = 8`) is not injured.
- buys: `T-27`
- countermodel: uniform budgets ≥ the requirement — strain without a named injury witness.
- obstructs: injury talk without an embodiment and margin purchase.
- witness: Lean `Cosmos.weakest_injured`, `Cosmos.strong_uninjured` (axioms: none); Python receipt `R7-C30`.

**ANA-007-C31**

- claim: the four negative controls each flip exactly one purchase and rerun the same machinery — C1 abstention legal (`T-21` withheld), C2 cheap exit (`c_exit < c_conflict`), C3 probe with symmetric burden (`T-19` flipped), C4 external audit window (`T-23` suspended) — and every control horizon is fight-free.
- buys: `T-28`
- countermodel: none — this card is itself the non-necessity record; its countermodel role is played against any claim that the fight follows from R0–R6.
- obstructs: necessity claims for the conflict; single-condition shortcuts.
- witness: Lean `Cosmos.control1_peace`..`control4_peace` (axioms: `propext`); Python receipt `R7-C31`.

## Discriminating Pair `(x, y)`

- `x` = member 7 (budget 6); `y` = member 1 (budget 8).
- `R(x) = R(y)` — both appear as participants in the same fight event with the same per-participant cost.
- `A(x) ≠ A(y)` — `x` sits below the requirement and is the injury witness; `y` is not injured.

## Lower-Bound Quadruple

task: fire the fight from a strict subset of {deadlock, forced, dear exit, no probe, no audit} · comparison class: all single-condition deletions of the five jointly necessary conditions · cost measure: fight firings · bound: **0** — every deletion is fight-free; `fight_fires_closed` needs all five.
task: fire the fight from a strict subset of {deadlock, forced, dear exit, no probe, no audit} · comparison class: all single-condition deletions of the five jointly necessary conditions · cost measure: fight firings · bound: **0** — every deletion is fight-free; `escalation_closed` needs all five.
