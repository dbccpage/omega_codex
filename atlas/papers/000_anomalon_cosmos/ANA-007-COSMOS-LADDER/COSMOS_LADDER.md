# ANA-007-COSMOS-LADDER — The Eight-Rung Ladder: from the Raw Atoms `<>` to the 5-v-5 Fight, and Back Down

- **Level ID:** `ANA-007`
- **Status:** `WITNESSED` — 31 executed finite receipts ([code/receipts.json](code/receipts.json)); Lean `v4.33.0` `Init`-only core verified with `0 sorry`, `0 Classical.choice`, `0` custom axioms ([code/CosmosLadderCore.lean](code/CosmosLadderCore.lean))
- **Holds On (Terms):** the purchase ledger `T-01`..`T-28` ([TERMS_LEDGER.md](TERMS_LEDGER.md))
- **AuthorityEffect:** None.

---

## 0. Compressed Verdict

Starting from nothing but the two byte atoms `<>` (`[0x3C, 0x3E]`), the ten-person team, the 5-v-5 split, and the physical fight are **not derivable — they are purchased, rung by rung, as explicit Terms**. The ladder reconstructs every purchase needed to reach the terminal scenario, keeps every container (space, time, sets, truth-values, people, calendars, history, consensus, bodies) off the table until a rung buys it, and closes with four single-purchase negative controls, each of which leaves the horizon fight-free. The fight is a purchased transition with `AuthorityEffect: None`, not a theorem.

## 1. Method: Containerless Discipline

1. **Purchase ledger.** Every capability enters through [TERMS_LEDGER.md](TERMS_LEDGER.md) with the five-tuple `(Term ID, Rung, Exact Structure Supplied, Why Previous Rung Could Not Derive It, Countermodel)`. If a rung needs a container, that rung buys it or the ladder stops.
2. **Vocabulary.** Results hold *on terms*: what must hold between the parties for the result to count. The record uses `Terms`, `holds_on`, `supplies_terms`, `Receipt`, `countermodel`, `obstructs`. It does not re-describe purchases as certain, known, admitted, or self-evident.
3. **Four-layer separation** (per the spine's constitution): (1) formal distinction — the Lean structures; (2) structural obstruction — the enumerated finite countermodels; (3) operational specification — the witness script's protocol functions; (4) performed witnessing — the executed receipts. A passing receipt is evidence of the finite check only.
4. **Claim cards.** Each claim carries five fields — `claim:`, `buys:`, `countermodel:`, `obstructs:`, `witness:` — with the countermodel and the obstructed inference stated explicitly.
5. **Five-step transfer table.** Each rung documents the transition in five steps: held input → purchase → construction → new capability → residue (what remains unreachable).
6. **Discriminating pair.** Every rung transports one pair `(x, y)` with `R(x) = R(y)` (identical report under all machinery so far) and `A(x) ≠ A(y)` (the new purchase separates them).
7. **Lower-bound quadruple.** Every bound states its task, comparison class, cost measure, and the bound itself (per repo convention: task / comparison class / cost measure / bound).
8. **Authority firewall.** No artifact grants, claims, or exercises authority. `AuthorityEffect: None` on every receipt; `Layer8Fda`-style authorization stays refused.

## 2. The Terminal Scenario

A ten-person team holds one historical assertion: `P = Alive(J, t₀ − 200y)` — the claim that the referent `J` was alive 200 years before the team's present index `t₀`. One half asserts `¬P`; the other half refuses that assertion. The refusal is *not* the assertion of `P` — it is a distinct act recorded at the polarity layer. The team must nonetheless choose exactly one collective action; both proposals are vetoed under rule 224; exit is priced above fighting; bodies are in the room; the weakest body sits below the conflict's cost. The fight fires. The ladder's question: **which purchases produced this, and could one purchase have been withheld?** Answer: 28 purchases (T-01..T-28), and any of four single flips stops it.

## 3. The Ladder at a Glance

| Rung | Purchases (Terms) | Capability gained | Still unreachable after the rung |
| --- | --- | --- | --- |
| R0 — atoms & carrier | `T-01`, `T-02` | Two distinct byte atoms; a purchased carrier reading; `OWE-05` stays OPEN | No comparison, no scope, no memory, no observers, no clock, no bodies |
| R1 — kernel | `T-03`, `T-04`, `T-05` | Matched scope; difference kernel `(X, D, Z)` with Irrefl; the G3 obstacle recorded | No tower, no grammar, no memory channel |
| R2 — tower & memory | `T-06`, `T-07` | Finite report tower under MSS-N; three lossy channels; no XOR recovery | No observers; `S` not yet on the table |
| R3 — observers & cohomology | `T-08`, `T-09`, `T-10`, `T-11`, `T-12` | Ten observers; kernel inclusion; the 3-symbol failure; LGGR `Δ_E = −1`; `DER-52` `H¹ ≠ 0` | No duration, no calendar, no speech acts, no factions |
| R4 — clock & the assertion | `T-13`, `T-14`, `T-15` | Finite `duration_append`; the two-layer assertion; the unanchored chain for `P` | No factions; the split has no carriers |
| R5 — the 5-v-5 split | `T-16`..`T-20` | Partition; clone lineage; zero-D-all-wrong; asymmetric burden; absorbing suppression | Stable split: nothing forces a joint act; no bodies |
| R6 — mandate & situation | `T-21`, `T-22`, `T-23` | Forced single collective action (authorization denied, abstention absent); situated inquiry; proxy lock | Report-level deadlock only; no physical substrate |
| R7 — embodiment & fight | `T-24`..`T-28` | Bodies & orthogonal utilities; rule-224 deadlock; exit-cost order; injury margin; the fight event; the four controls | Everything above; plus: the fight does not fire under any single control flip |

## 4. The Causal Chain in One Page

```
T-01 atoms → T-02 carrier (OWE-05 open)                      [R0]
          → T-03/04/05 kernel (X,D,Z) + Irrefl, G3 recorded  [R1]
          → T-06/07 tower + lossy memory, no XOR recovery    [R2]
          → T-08..12 ten observers, kernels, Δ_E=−1, H¹≠0    [R3]
          → T-13/14/15 finite clock, polarity layer,
             unanchored chain for P = Alive(J, t₀−200y)      [R4]
          → T-16..20 partition, clones, zero-D-all-wrong,
             asymmetric burden, absorbing suppression → 5v5  [R5]
          → T-21/22/23 forced action, situated inquiry,
             proxy lock → report-level deadlock              [R6]
          → T-24..27 bodies, rule-224 deadlock,
             c_exit > c_conflict, b_j < b_needed → FIGHT     [R7]
          → T-28 four controls → fight-free horizons         [R7]
```

Each arrow is one purchase; each purchase has a countermodel; the fight arrow carries five jointly necessary conditions (deadlock, forced choice, dear exit, no probe, no audit) and the four controls show none of them is derivable.

## 5. Non-Necessity Controls (the Ladder Runs Backwards)

| Control | Purchase flipped | Mechanism | Witness |
| --- | --- | --- | --- |
| C1 — abstention legal | `T-21` withheld | Authorization decouples from assertion; the forced choice voids; the deadlock is never mandatory | Lean `Cosmos.control1_peace`; Python `R7-C31` |
| C2 — cheap exit | `T-26` flipped: `c_exit < c_conflict` | The faction splits peacefully; no shared substrate, no fight | Lean `Cosmos.control2_peace`; Python `R7-C31` |
| C3 — probe with symmetric burden | `T-19` flipped + probe budget ≥ 1 | The suppressed item reopens under the probe; the polarity tension deflates before escalation | Lean `Cosmos.control3_peace`; Python `R7-C31` |
| C4 — external audit window | `T-23` suspended | The proxy lock pauses during the audit window; disagreement re-targets the item | Lean `Cosmos.control4_peace`; Python `R7-C31` |

Each control flips exactly one purchased Term and reruns the same machinery: the fight transition does not fire. The conflict is purchased, and it is optional.

## 6. Lower Bounds (Task / Comparison Class / Cost Measure / Bound)

| Rung | Task | Comparison class | Cost measure | Bound |
| --- | --- | --- | --- | --- |
| R0 | Separate two readings of `<>` from the stream alone | All byte-level observers of the stream | Distinguishing observations | **0** — no byte-level observer separates the carriers (`carrier_underspecified`) |
| R1 | Chain agreement to conclude non-agreement | Reflexive, symmetric agreement relations on 3 points at unit distance | Transitivity violations | **1** — `near(10,11)` ∧ `near(11,12)` ∧ `¬near(10,12)` (`g3_not_transitive`) |
| R2 | Recover the dropped byte from the stored observation | All recovery functions over the 3 lossy channels | Injectivity of recovery | **0 injective maps** — 3 distinct originals share one observation (`no_xor_recovery`) |
| R3 | Classify 10 distinct reports into 3 symbols without collision | All `3^10` classification maps | Collision pairs | **0 collision-free maps** — pigeonhole (`pigeon10into3`; exhaustive Python check) |
| R4 | Close the support chain for `¬P` | All re-reports of the surviving chain rows | Chain-closing re-reports | **0** — the `C⁰` anchor `f(0)` is absent; only the countermodel purchase closes it (`support_chain_open`) |
| R5 | Detect the all-wrong state internally | All internal disagreement functions over the clone lineage | Internal `D` firings | **0 firings** while the faction is wrong everywhere (`zero_disagreement_with_all_wrong`) |
| R6 | Void the forced choice internally | All internal acts on the locked proxy | Re-openings of the item | **0** — suppression is absorbing; only the abstention purchase voids it (`counterfactual_zero_conflict`) |
| R7 | Fire the fight from a strict subset of {deadlock, forced, dear exit, no probe, no audit} | All single-condition deletions | Fight firings | **0** — every deletion is fight-free (the four controls; `fight_fires_closed` needs all) |

## 7. Self-Audit: Four-Part Declaration

1. **What was purchased.** Exactly the 28 Terms in [TERMS_LEDGER.md](TERMS_LEDGER.md), each with structure, derivation-barrier, and countermodel; every claim card's `buys:` field resolves to ledger rows; every ledger row is exercised by at least one executed receipt.
2. **What was proved versus witnessed.** The Lean module [code/CosmosLadderCore.lean](code/CosmosLadderCore.lean) compiles under the pinned `leanprover/lean4:v4.33.0` with `-DwarningAsError=true`: `0 sorry`, `0 Classical.choice`, `0` custom axioms; the `#print axioms` record shows only `propext` and `Quot.sound` where the kernel needs them and no axioms for six theorems. The Python witness [code/cosmos_ladder_witness.py](code/cosmos_ladder_witness.py) runs deterministically under Python 3.12 with pure `int`/`Fraction` arithmetic (no floats, no true division — AST-audited) and emits [code/receipts.json](code/receipts.json) (31 receipts). Formal distinction, structural obstruction, operational specification, and performed witnessing are kept separate; the receipts witness the finite checks and nothing beyond them.
3. **What was checked for vocabulary and firewall.** The record uses `Terms`/`purchase`/`holds_on`/`Receipt`/`countermodel`/`obstructs` and no certainty-claiming vocabulary (`admission`, `presupposition`, `axiom` outside `#print axioms`, and the exaggerated-verb register are absent). Every receipt and event carries `authority: "None"`; the ladder's authorization row is a refusal record, and no artifact asserts standing over any party.
4. **What stays open.** The `OWE-05` semantic license (from raw bytes to a licensed occurrence) is inherited OPEN and remains OPEN — `T-02` purchases a reading convention, not the license. The ground-truth oracle used at Rung 5 is a witness device, not a purchase available to the parties. The countermodels that close chains (clean memory, registry anchor, majority rule, symmetric burden, abstention, cheap exit, audit window) are recorded as the *not-taken* purchases; the frontier register lists what a future rung would need. See [REFUTED_SHORTCUTS_AND_OPEN_FRONTIER.md](REFUTED_SHORTCUTS_AND_OPEN_FRONTIER.md).

## 8. File Map & Reproduction

```
ANA-007-COSMOS-LADDER/
├── COSMOS_LADDER.md                       # this paper
├── TERMS_LEDGER.md                        # T-01..T-28 purchase ledger
├── REFUTED_SHORTCUTS_AND_OPEN_FRONTIER.md # refuted routes + open frontier
├── README.md                              # quickstart & verification record
├── rungs/
│   ├── rung_0.md .. rung_7.md             # per-rung transfer tables, cards, pairs, bounds
└── code/
    ├── cosmos_ladder_witness.py           # FINITE_WITNESS_CODE (pure int/Fraction)
    ├── CosmosLadderCore.lean              # Lean 4.33.0 Init-only core lemmas
    └── receipts.json                      # executed receipts (regenerated by the witness)
```

Reproduce:

```bash
# 1. Executed receipts (deterministic, exact arithmetic):
python3 code/cosmos_ladder_witness.py code/receipts.json

# 2. Lean core (pinned toolchain, Init-only):
lean --version   # Lean (version 4.33.0, ...)
lean -DwarningAsError=true code/CosmosLadderCore.lean
```

Both commands reproduce the committed artifacts: the receipts byte-for-byte (the script is deterministic and float-free) and the `#print axioms` record above.
