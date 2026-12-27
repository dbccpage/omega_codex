# What "Witnessed" Adds to "Different"

> After this page you can picture the difference between two things that merely differ and two things whose difference has been tested, recorded and kept. You also get a map of the largest body of work in the repository, the Witnessed Difference Programme.

## The toy
Take two small boxes with lids, such as matchboxes or tins. Put a coin in one and a button in the other, and tape the lids shut. Nobody may look inside. The boxes are different, but so far that is only a claim. Now you will shake them and listen.

## Play with it
1. Shake box one, then box two. Listen. If one rattles sharply and one thumps dully, you have a test whose outcome differs.
2. Write down what you heard, for example "A: sharp, B: dull". You now have a record of the outcomes, which is more than the sound that faded away.
3. Put the paper in a drawer. Tomorrow, take it out and compare it with a fresh shake. If the notes still match the boxes, the record was kept.
4. Now try to fail. Put a second coin in box two, so that both boxes hold one coin and a button. Shake both. If you cannot hear a difference, the boxes may still differ in some way, but you have no witnessed difference. Your test did not separate them.
5. Fail again. Shake the boxes, hear a difference, and write nothing down. Tomorrow you cannot say which box rattled which way. The difference happened, but nothing kept it.
6. Fail a third way. Write your notes in a code you forget. The record exists but cannot be read again.

## What you just noticed
A difference can be claimed, tested, recorded and kept, and these are separate things. The programme's own phrase for the ladder has five rungs: an **interaction** (you shake), a **registration** (you write it down), a **typed witness** (the note is tied to a stated claim, here "A and B sound different"), a **re-comparison** (you check the note later) and an **evaluator's acceptance** (a stated rule says "accepted"). I have merged these into three plain parts: a test whose outcome differs, a record of the outcome, and a way to keep that record. This three-part wording is my reading of the programme, not a quotation from it.

When one rung is missing, the programme wants you to say which one. The observation-ladder level lists eight ways an attempt can stop, such as "no registration" or "no retention". Steps 5 and 6 are those two.

## What the project actually establishes
The programme asks how much structure can be made explicit when you start from an exhibited difference and refuse to bring in an observer, a clock, a probability space, a quantum state or an authority relation. Each step beyond the start has a declared price.

| Item | Kind | Status | Where |
| --- | --- | --- | --- |
| In a relation with an irreflexive law, related ends are unequal (`irrefl_witness_ne`) | formal distinction | PROVED | `fm/lean/PrimitiveDifference.lean` (named in the research map) |
| No rule that treats every element alike can pick one element of a bare finite set (`no_fully_invariant_point`, ledger row WDP-CH03-P01) | structural obstruction | PROVED (`theorem no_fully_invariant_point` exists in `fm/lean/Math/WitnessedDifference/Symmetry.lean`; I did not read its proof) | ledger row in the atlas |
| If a report gives the same answer for two inputs, any target that differs on them cannot be computed from the report alone | structural obstruction | ARGUED in the research map; the Bool countermodel in `ObserverDescent` shows that compatibility alone does not force admissibility | `dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md`, `fm/lean/Math/WitnessedDifference/ObserverDescent.lean` |
| An observation receipt with five fields (WDP-CH12-D01) | operational specification | A written definition. It says what a record must contain. | Level 11 |
| An event `supply "<>"` kept in a recorded history and replayed | operational specification (recording rule) | PROVED for the stated replay interface | `fm/lean/WitnessedDifference/GenesisConstruction.lean` |
| A person or instrument actually performing a test | performed witnessing | None was found in the files read for this page. The monograph's own nonclaim says a formal witness is not experience or agency (WDP-CH00-N02). | ledger, atlas |

## What this does not say
- Not one table row is a performed witnessing. The Lean files check written statements, and their headers say so.
- A formal distinction, a structural obstruction, an operational specification and a performed witnessing are four different things. A proof of the first three does not give you the fourth.
- Calling something a witness gives it no authority. The ledger's nonclaim says no proof, test or status confers authority (WDP-CH00-N03).
- The programme does not derive all of its structure from the starting difference (WDP-CH00-N01). Windows, weights, observers and probabilities are declared inputs.
- `GenesisConstruction` says it does not formally verify either Rust implementation and does not derive incidence from the spelling of `<>`.
- "Succession" in `RelationalRetention` is generated reachability. Its header says it is not physical time.

## The map: stages and Lean themes
The register in the programme README runs from Level 00 to Level 23 and a terminal Level 100. In order, the stages are:

1. **Admitted cut** (Levels 00 to 04). A finite package is declared. Residuals, retention and finite cochains are added, each with a price.
2. **Order and number** (Levels 05 to 08). Succession, duration, multiplicity and finite probability, each as a declared addition.
3. **Observers** (Levels 09 to 14). Presentation, memory, observation, measurement, self-reference and authority as separate layers.
4. **Diagnostics and audits** (Levels 15 to 18). Histories, weighted sums and an audit of what a quantum reconstruction would still owe.
5. **Scope** (Levels 19 to 21). Relative completeness, falsifiers and open obligations.

This table samples ten Lean modules. The folder holds many more.

| Theme | Plain meaning | Example module |
| --- | --- | --- |
| Finite distinction | Tell states apart by what a readout shows, step by step | `FiniteDistinction` |
| Retention | Keep a difference available later | `RelationalRetention` |
| Behavioral quotient | Merge states no test can separate | `BehavioralQuotient` |
| Descent | Local pieces that agree may still fail to glue | `ObserverDescent` |
| Counting cost | Price a difference by counting | `CountingCost` |
| Counting failure | Where counting alone breaks | `CountingFailure` |
| Readout plurality | Several readouts can pass the same checks | `ReadoutPlurality` |
| Bookkeeping obstruction | Which re-labelings counting allows | `BookkeepingObstruction` |
| Two moves | Two admitted laws and what follows | `TwoMoves` |
| Genesis record | Keep the literal first inscription in a history | `GenesisConstruction` |

The last five counting-related rows continue on [the next page](07b_way_of_seeing.md).

## Try this next
Make a third box that rattles exactly like box one, and ask: is that a witnessed sameness? The programme says a failed test only shows the items are not interchangeable under that test. For a harder variant, let two friends each shake and write notes, and see when their notes can be merged. That is the gluing question in `ObserverDescent`.

## Words used here
- **Witnessed difference**: a difference that has a test, a record of the outcome, and a way to keep the record.
- **Residual**: the part of a declared defect that no admissible repair removes (Level 01).
- **Retention**: keeping a difference available for later use; the programme says it is not free (Level 02).
- **Typed witness**: a record tied to a stated claim and a stated role, so it cannot be swapped for another role without an explicit adapter.
- **Fiber**: all inputs that give the same report.
- **Declared**: put in by choice and named, not derived.

## Where this lives
- Programme README (`../../../8_witnessed_difference_programme/README.md`, historical path, not in current tree)
- Level 00, the admitted cut (`../../../8_witnessed_difference_programme/levels/level_00_admitted_cut.md`, historical path, not in current tree)
- Level 02, nonselection and retention (`../../../8_witnessed_difference_programme/levels/level_02_residuals_obstructions.md`, historical path, not in current tree)
- Level 11, the observation ladder (`../../../8_witnessed_difference_programme/levels/level_11_linear_sensing_projection.md`, historical path, not in current tree)
- Atlas README (`../../../../atlas/archive/001_witnessed_difference_programme/README.md`, historical path, not in current tree)
- Claim ledger (`../../../../atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme_claim_ledger.md`, historical path, not in current tree)
- [Research map](../../../../dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md)
- Lean folder (`../../../../lean4/WitnessedDifference/`, historical path, not in current tree)
