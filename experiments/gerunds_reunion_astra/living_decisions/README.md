# The green lamp and the ship’s reserve

**Claim under test.** Two crews can both report “green” accurately, face the same energy balance, and seal opposite commands. In this example the distinction lost from their joint color report is whether a correction reached both decision makers in time. The difference costs three units of reserve over one ship-clock interval.

This is a companion experiment to the [full Living Decision](living_decision_derivation.md). A and B still deliberate on the ship. C, on the distant platform, can classify the light and send a message. Here the decision concerns a local operation. Bob’s interlock, the Bell inputs and the T06 score belong to the [coordination experiment](../derivations/README.md#the-living-decision).

## What can the crew spend?

**ASSUMED.** Before the latch the collector has recorded this trial’s intercepted energy. Its conversion guarantee makes half that amount usable within the one-hour ship-clock budget. The circuit computes the display from that record, the guarantee and its wiring. The crew starts with 7 stored units, spends 3 on life support and must leave at least 4. The operation costs another 3. Conserving costs zero. The crew seeks to complete the operation when it can certify the reserve floor and to conserve otherwise. Exactly 4 meets the agreement.

| Intercepted | Usable | After proceeding | After conserving | Can they proceed? |
| ---: | ---: | ---: | ---: | --- |
| 4 | 2 | 3 | 6 | No |
| 6 | 3 | 4 | 7 | Yes |

Two clicks carrying 2 and 2 units fail the threshold. Two carrying 2 and 4 meet it. One carrying 6 does too. A click counter loses the energy distinction the crew needs. Falling below 4 here means breaking the reserve agreement. The example establishes no physiological time of death.

## What does green tell them?

A and B independently name the lamp before discussing the code. With sufficient energy represented by 1, green by 1, and inverted wiring by 1, the ordinary and inverted displays obey $d=x\oplus k$. The code concerns this local energy predicate. The original Bell task supplies its own cue.

| Energy for the operation | Code in force | Display | Command with correct code |
| --- | --- | --- | --- |
| Sufficient | Ordinary | Green | Proceed |
| Insufficient | Ordinary | Red | Conserve |
| Sufficient | Inverted | Red | Proceed |
| Insufficient | Inverted | Green | Conserve |

In a separate control, choose green or red by a fair draw independent of the two equally frequent energy states. Conditional on either observed color, both energy states carry half the weight. Even perfect color naming gives any color-only energy classifier accuracy 1/2. Without the equal weights, independence still leaves the energy distribution at its prior value. With only the four possibilities and no weights, either energy state remains possible at each color. Conserving meets the reserve in both states. Learning of disconnection withdraws the forecast, including on trials when conserving happens to be unnecessary.

## When a correction changes a command

On trial 7 the collector recorded 4 units, maintenance inverted the wiring, and A and B independently named the lamp green. They had already jointly authorized the ordinary-code command. B can relay the maintenance notice and A can inspect its trial number and origin. A can still call the lamp green when she retracts her forecast about the operation.

**ASSUMED.** A current, authenticated notice accurately describes the wiring. Its issue at tick 4, its transit to B, and the two ticks for B’s relay and A’s inspection use one calibrated ship clock. The original joint authorization stays in force until both accept a revision whose inspection finishes **at or before the latch**. Neither person has a unilateral veto under this agreement. Disputed color names or a confirmed disconnection trigger the agreed fallback to conserve.

| Notice transit | B receives notice | A finishes inspection | Fixed latch | Sealed action | Remaining reserve |
| ---: | ---: | ---: | ---: | --- | ---: |
| 3 | 7 | 9 | 9 | Conserve | 6 |
| 8 | 12 | 14 | 9 | Proceed | 3 |

Both histories have the same 4-unit input, inverted wiring, `("green", "green")` report and original authorization. Inspection at tick 9 qualifies at the inclusive boundary. In a separate control, moving only the first row’s latch to tick 8 leaves B holding the notice at tick 7, before A can finish at 9. The existing joint command then proceeds. C’s calibrated spectral record can check the displayed color. A maintenance correction still needs a timely path to the decision makers.

**PROVED UNDER TERMS.** A function of the two names alone takes the same value on these two “green, green” rows. Their sealed commands and final balances differ. Thus neither quantity factors through the name pair on this finite class. This applies the existing report-descent criterion. The new witness specifies whose correction was available and its material consequence. [Earlier report-descent application](../derivations/README.md#which-branch-can-the-crew-justify-locally)

## What counts as seeing the color correctly?

Predeclare the optical reference, its red/green bands and the correction that relates C’s received spectrum to the ship’s emitted spectrum. Record each person’s name before revealing the other’s. On a balanced red/green pair, two always-green responders agree twice and each matches the reference once. A perfect score on 20 predeclared trials has probability 1 in 1,048,576 for one person making independent fair guesses. That calculation tests the specified guessing law. A person with difficulty distinguishing this pair still participates in seeing and naming.

For a separate appearance test, hold the measured target spectrum fixed, vary the surround, counterbalance presentation order and ask each person to select a matching comparison sample. For reflected surfaces, document illumination and reflectance as well. Two samples can both be called green and elicit different matches. A reproducible within-person change would challenge a model in which that target spectrum alone fixes the match. The Rust control uses invented match records to check this comparison, including a changed-target exclusion. A human result requires observations. [Virtanen, Olkkonen and Saarela on illumination and reflectance judgments](https://pmc.ncbi.nlm.nih.gov/articles/PMC12063707/)

## What supplies the energy, and what remains open?

**REPORTED.** Hawking’s calculation relates the temperature of a neutral, nonrotating black hole to inverse mass, $T_H=\hbar c^3/(8\pi G M k_B)$. A colder environment at fixed mass does not raise this temperature. Quantum fields on a classical geometry can be described through local observables even without a preferred particle description. A detector’s coupling and motion matter to its record. To realize the proposed ship one would still need a source mass, collection geometry, background, conversion losses and usable output sufficient for the interval. The values 4 and 6 are stipulated ledger inputs. A classical source could drive the same lamp. [Hawking on radiation and mass loss](https://authors.library.caltech.edu/records/2wsvj-qrt68) · [Wald on fields in curved spacetime](https://arxiv.org/abs/gr-qc/0608018)

Tipler’s collapsing-universe proposal, Deutsch’s discussion of computational and subjective duration, and Dyson’s open-universe scenario motivate asking how long life can continue under given physical terms. Here the clock measures one hour. Relating computations completed in that hour to its lived duration would require a further argument. [Tipler’s account](https://math.tulane.edu/~tipler/summary) · [Deutsch, chapter 14](https://math.tulane.edu/~tipler/physicist.html) · [Dyson’s finite-resource question](https://doi.org/10.1103/RevModPhys.51.447)

**OPEN.** In the proposed episode A sees green, fears spending the reserve, asks B for a reason and revises her decision. The finite record explains why the correction warrants a different action. It leaves open what the green looks like to A, whether B’s experience matches hers, and how A lives through the revision. Agreement, error and additional repetitions cannot discriminate accounts that predict identical records for every intervention used here.

## Evidence and provenance

**CHECKED BY EXACT COMPUTATION.** The [seven Rust controls](../code/rust/tests/lamp_and_reserve.rs) cover agreement and accuracy, synthetic appearance matches, the fair-guess count, both working codes, the balanced disconnected control, correction timing and the finite energy ledger. The [replay instructions](../powershell/README.md#lean-replay) run these with the earlier Living Decision tests. The [current replay receipt](lamp_module_replay.json) records the seven lamp controls, their inputs and tool versions. The [prior replay](lamp_replay.json) retains its original module paths. The report-descent argument here is the two-row paper proof above.

The standalone [reading copy and audited source at the integration base](https://github.com/dbccpage/omega_codex/tree/30e1715c395061dca93b15ff8178bd6c267e8f79/experiments/living_decision) moved here together. The [original audited text](living_decision_derivation_audited_source.md) is the byte-identical source for the [six-prompt audit](living_decision_reasoning_and_timing_audit.md). The [source guide](../docs/README.md) locates its earlier archive path. The worked lamp episode adapts the supplied November 20 note on color trials, misleading displays and a Hawking-powered ship. Its local ticks, energy values and inclusive latch are terms chosen for this finite test.
