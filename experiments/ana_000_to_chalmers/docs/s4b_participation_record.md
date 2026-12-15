# S4b participation record

**AuthorityEffect:** None. **Base commit:** `b22e001fd996014edbd541f32450516130f83bb3`. `discharges_obligation` is false. The capstone remains `UNRESOLVED`.

The question is whether a participant in the existing S4b model can use a measurement of the shared geometry to choose a later action, and what that establishes about participation and presence.

## What the participant measures

The participant reads `readout_enclosure` from `solve_edge_for_inlet`. That value is an outward rational enclosure of the model quantity `2 + 2 Re(z)` on the solved offset bracket. `evaluate` stores `phase_readout` at the bracket endpoints, and those endpoints lie in the enclosure. `readout_enclosure` recomputed on the same bracket matches the stored enclosure.

This is a certified interval for a model quantity. It is a reader of that interval. The repository run does not supply a single-shot detector click, an expectation of a random instrument, or an outcome law. Disjoint enclosures separate the two model quantities as intervals. They do not assign a single-shot decision error. No new instrument was added.

The decision policy receives the enclosure, or no enclosure, together with the two published bands. The inlet label, fixture index, bracket, residual, gravity, and stress stay outside the policy.

## Pre-registered task

The task, actions, and score were fixed before the comparison.

| Item | Rule |
| --- | --- |
| Task | `select_published_readout_class` |
| Actions | `QUERY_CLASS_0`, `QUERY_CLASS_1`, `ABSTAIN` |
| Bands | The two solved enclosures, ordered by increasing lower endpoint. Class 0 is the lower enclosure. |
| Policy | Abstain if the record is missing or fits a number of bands other than one. Otherwise name the unique containing band. |
| Score | 1 if the action names the class of this preparation's own enclosure. 0 otherwise, including abstention. |
| Held fixed | The preparation, its detector enclosure, and the policy. |
| Varied | The record given to the policy: genuine, erased, or exchanged. |

A separate leak control ignores the record and returns the preparation's own class. It is not the participant policy. Its score is 1 on every row, including erasure and exchange.

## Reproduction

From the repository root:

```powershell
py -3.12 -m unittest discover -s experiments/ana_000_to_chalmers/code/python -p test_s4b_participation_record.py
py -3.12 experiments/ana_000_to_chalmers/code/python/s4b_participation_record.py
```

The unittest run on this worktree reported 8 tests OK in 21.592 seconds. The script prints the table and the JSON report. The fresh solve matched `evidence/s4b_inlet_solve_fixture.json` and did not rewrite it.

## Solved pair

Both preparations use sheet `sector_wise_short_arc`, inlet face fixed by the solver, and 64 equal boundary squares. The interior edge is `(6, 15)`. Its squared interval differs between the brackets.

| Inlet | Bracket | Class | Certified readout |
| --- | --- | --- | --- |
| `349/10` | `[507/5120, 162241/1638400]` | 0 | `[10787549788969/9223372036854775808, 24890832102031/18446744073709551616]` |
| `166/5` | `[326001/1638400, 163001/819200]` | 1 | `[372742480573539/18446744073709551616, 379398173488497/18446744073709551616]` |

The upper end of class 0 is below the lower end of class 1.

## Retained, erased, and exchanged

| Preparation | Mode | Supplied record | Action | Score | Leak-control score |
| --- | --- | --- | --- | --- | --- |
| `349/10` | retained | class 0 enclosure | `QUERY_CLASS_0` | 1 | 1 |
| `349/10` | erased | none | `ABSTAIN` | 0 | 1 |
| `349/10` | exchanged | class 1 enclosure | `QUERY_CLASS_1` | 0 | 1 |
| `166/5` | retained | class 1 enclosure | `QUERY_CLASS_1` | 1 | 1 |
| `166/5` | erased | none | `ABSTAIN` | 0 | 1 |
| `166/5` | exchanged | class 0 enclosure | `QUERY_CLASS_0` | 0 | 1 |

On exchange the participant's action is the class of the supplied record. The score against the preparation's own class is 0. The leak control scores 1 on that same row. The choice followed the record.

The two enclosures are the class bands, so a retained enclosure selects its own class by that construction. The exchange row holds the preparation fixed while the other record changes the action. The retained certified model record controls a declared query selector. Instrument-generated outcomes, retained-correction dynamics, and execution of the selected query remain open.

## Frame change and the clock control

Both participants receive the same calibration string: `sector_wise_short_arc; flat-limit holonomy -1; support 2+2 Re(z)`.

S4b's passive action on this readout multiplies the enclosure by `|3/5 + i 4/5|^2`. That factor equals 1, so each enclosure is unchanged and the later query agrees. Changing the inlet separates the enclosures, and the queries differ.

At offset `507/5120`, the selected-sheet point enclosure selects `QUERY_CLASS_0`. The flipped-bond enclosure at that same offset selects `ABSTAIN`.

Transformations this S4b code actually runs:

- The selected short-arc sheet and the readout `2 + 2 Re(z)`.
- The constant spin-plane factor above, which fixes that real enclosure.
- Conjugation of the rational return `R(3/5, 4/5)^6` by `[[3/5, -4/5], [4/5, 3/5]]` in `rational_return_controls`. On this run `frame_covariance` is true, and the conjugated return still distinguishes reversal. That return is a different carrier from the inlet spin product.

`flip_first_lift` changes the first spin factor. It is a sheet change. The opposite-sheet functional `2 - 2 Re(z)` is a different function of the same spin.

Chandrasekaran, arXiv:2611.34924v1, (3.59)–(3.60), asks a measurement report to keep the same smeared support and polarization and to match local frames by a covariantly constant Lorentz map. This experiment does not build that map. The finite-dimensionality claim in that paper is unused.

The clock control is separate from S4b. On four bins, the state of winding `n` has amplitude `(1/2) i^{n k}`. Every winding has clock weights `(1/4, 1/4, 1/4, 1/4)`. The overlap of winding 0 with itself is 1, and the overlap of winding 0 with winding 1 is 0. A clock-only report collides on those two states, while the phase index does not. This is a finite model of (2.14a–c): the states `h(u*) exp(2 π i n F(u*))` share a clock distribution and are orthogonal. The phase index stands in for the distinction (2.15) names. The control does not reproduce the continuum inner product.

## Presence

The public transcript contains the task, the instrument kind, the calibration, all six replay rows (including the retained record and the later action), and the two frame images. Two extensions add stalk `false` and stalk `true`. Their public fields match. No constitutive law is proposed.

The defeating control is the same transcript: a map that separates the extensions reads the stalk bit, and every function of the public fields agrees. This repeats the product-projection argument for the present JSON transcript. It does not supply a typed adapter to `phenomenal_presence_independent_of_public_operational_theory`, and it is not a new Lean proof. `OWE-11005` stays open.

## Verdicts

**G5.** SCOPED. The retained certified interval selects the later query. Erasure abstains and scores 0. On exchange the action is the query of the supplied record, and the score against the preparation's own class is 0. The retained certified model record controls a declared query selector. Instrument-generated outcomes, retained-correction dynamics, and execution of the selected query remain open.

G5 checks all six rows against the published bands. Each inlet keeps its class and detector enclosure across the three modes. The supplied record must equal the full enclosure of the same preparation on retention, be absent on erasure, and equal the other preparation’s full enclosure on exchange. The checker runs the policy on each supplied record and recomputes both scores. Replacing the two exchanged records with `[1, 1]` makes the policy abstain and yields `CHECK_FAILED` for the recorded queries.

G6 compares both rational endpoints of each frame image with its selected enclosure. Replacing each enclosure with its midpoint preserves both query labels and fails this check. The four-bin clock check separately compares the selected states for equal clock reports and unequal phase indices.

**G6.** SCOPED. The SO(2) factor `|u|^2 = 1` leaves both certified readouts, and therefore the later query, unchanged. Changing the inlet separates the readouts. The flipped-bond sheet does not agree with the selected sheet. The 4-bin clock control is a colliding pair for a clock-only report. S4b does not implement the Lorentz matching in (3.60).

**G7.** UNDERDETERMINED ON THE DECLARED CLASS. One public transcript, including the retained records and later actions, is shared by stalk false and stalk true. No constitutive law is proposed. A separator of those two extensions has to read the stalk. `OWE-11005` stays open.

## Where the conclusions come from

| Source | What it supports here |
| --- | --- |
| Existing S4b solver and fixture | Shared 64 boundary squares, the two brackets, the selected sheet, and the two disjoint certified readouts. |
| `rational_return_controls` | Frame covariance for conjugation of `R(3/5, 4/5)^6`. |
| Policy introduced in this run | The later task, the three actions, the score, abstention on an empty record, and the exchange result. |
| Finite 4-bin clock | The colliding clock-only report. It is not an S4b observable. |
| Still open | A single-shot outcome law, execution of the selected query, retained-correction dynamics, an enclosure of the residual derivative, local uniqueness, Lorentz frame matching (3.60), a constitutive stalk law, and one G1–G8 capstone receipt. |
