# The green lamp and the ship’s reserve

**Claim under test.** Two crews can both report “green” accurately, face the same energy balance, and seal opposite commands. In this example the distinction lost from their joint color report is whether a correction reached both decision makers in time. The difference costs three units of reserve over one ship-clock interval.

This is a companion experiment to the [full Living Decision](living_decision_derivation.md). A and B still deliberate on the ship. C, on the distant platform, can classify the light and send a message. Here the decision concerns a local operation. Bob’s interlock, the Bell inputs and the T06 score belong to the [coordination experiment](../derivations/living_decision_derivation.md).

## What can the crew spend?

**ASSUMED.** Over the next hour of ship time, the crew starts with 7 units stored, spends 3 on life support and promises to leave at least 4. Performing the operation costs another 3. Conserving costs zero. Half the intercepted energy becomes usable during this interval. The display is driven by the predicate “performing the operation leaves at least 4.” Exactly 4 is sufficient.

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

On trial 7 the intercepted energy is 4 and maintenance has inverted the code. Both see green. A proposes proceeding under the ordinary-code agreement. B says maintenance changed the wiring. A asks to see the notice, inspects its trial number and origin, and agrees to conserve. She can still call the lamp green. What she retracts is her forecast that the operation will leave the reserve intact.

**ASSUMED.** The corrections used here accurately describe the current wiring. Their issue and transit times have been referred to one calibrated ship-clock schedule. A notice issued at tick 4 reaches B after 3 ticks. B’s relay and A’s inspection take 2 more. A current, authenticated notice can enter the joint commitment when inspection finishes **at or before** the latch. Stale or unauthenticated notices leave the original agreement in force. Disagreement in the color names or a confirmed disconnection leaves the energy question unresolved and the agreed fallback is to conserve.

| Local latch | What the crew can use | Sealed action | Remaining |
| ---: | --- | --- | ---: |
| 8 | Both names and the original agreement. B has the notice, A has yet to finish inspecting it. | Proceed | 3 |
| 9 | Both names and the inspected correction. | Conserve | 6 |

Holding the latch fixed at 9 also gives the pair. A transit of 3 ticks permits the revision and a transit of 8 ticks puts the notice beyond the decision. Both trials count. The planet’s calibrated spectral record supplies a check on the displayed color. A message about maintenance needs its own source and timely delivery. No one gains access to it simply because C holds a record elsewhere.

**PROVED UNDER TERMS.** A function of the two names alone takes the same value on these two “green, green” rows. Their sealed commands and final balances differ. Thus neither quantity factors through the name pair on this finite class. This applies the existing report-descent criterion. The new witness specifies whose correction was available and its material consequence. [Earlier report-descent application](../derivations/living_decision_derivation.md#which-branch-can-the-crew-justify-locally)

## What counts as seeing the color correctly?

Predeclare the optical reference, its red/green bands and the correction that relates C’s received spectrum to the ship’s emitted spectrum. Record each person’s name before revealing the other’s. On a balanced red/green pair, two always-green responders agree twice and each matches the reference once. A perfect score on 20 predeclared trials has probability 1 in 1,048,576 for one person making independent fair guesses. That calculation tests the specified guessing law. A person with difficulty distinguishing this pair still participates in seeing and naming.

For a separate appearance test, hold the measured target spectrum fixed, vary the surround, counterbalance presentation order and ask each person to select a matching comparison sample. For reflected surfaces, document illumination and reflectance as well. Two samples can both be called green and elicit different matches. A reproducible within-person change would challenge a model in which that target spectrum alone fixes the match. The Rust control uses invented match records to check this comparison, including a changed-target exclusion. A human result requires observations. [Virtanen, Olkkonen and Saarela on illumination and reflectance judgments](https://pmc.ncbi.nlm.nih.gov/articles/PMC12063707/)

## What supplies the energy, and what remains open?

**REPORTED.** Hawking’s calculation relates the temperature of a neutral, nonrotating black hole to inverse mass, $T_H=\hbar c^3/(8\pi G M k_B)$. A colder environment at fixed mass does not raise this temperature. Quantum fields on a classical geometry can be described through local observables even without a preferred particle description. A detector’s coupling and motion matter to its record. To realize the proposed ship one would still need a source mass, collection geometry, background, conversion losses and usable output sufficient for the interval. The values 4 and 6 are stipulated ledger inputs. A classical source could drive the same lamp. [Hawking on radiation and mass loss](https://authors.library.caltech.edu/records/2wsvj-qrt68) · [Wald on fields in curved spacetime](https://arxiv.org/abs/gr-qc/0608018)

Tipler’s collapsing-universe proposal, Deutsch’s discussion of computational and subjective duration, and Dyson’s open-universe scenario motivate asking how long life can continue under given physical terms. Here the clock measures one hour. Relating computations completed in that hour to its lived duration would require a further argument. [Tipler’s account](https://math.tulane.edu/~tipler/summary) · [Deutsch, chapter 14](https://math.tulane.edu/~tipler/physicist.html) · [Dyson’s finite-resource question](https://doi.org/10.1103/RevModPhys.51.447)

**OPEN.** In the proposed episode A sees green, fears spending the reserve, asks B for a reason and revises her decision. The finite record explains why the correction warrants a different action. It leaves open what the green looks like to A, whether B’s experience matches hers, and how A lives through the revision. Agreement, error and additional repetitions cannot discriminate accounts that predict identical records for every intervention used here.

## Evidence and provenance

**CHECKED BY EXACT COMPUTATION.** The [seven Rust controls](../code/rust/tests/lamp_and_reserve.rs) cover agreement and accuracy, synthetic appearance matches, the fair-guess count, both working codes, the balanced disconnected control, correction timing and the finite energy ledger. The [replay instructions](../powershell/README.md#lean-replay) run these with the earlier Living Decision tests. The [lamp replay receipt](lamp_replay.json) records the test names, inputs and tool versions.

The standalone [reading copy and audited source at the integration base](https://github.com/dbccpage/omega_codex/tree/30e1715c395061dca93b15ff8178bd6c267e8f79/experiments/living_decision) moved here together. The [original audited text](living_decision_derivation_audited_source.md) also remains at the [line-cited archive path](../docs/living_decision_derivation_audited_source.md). The worked lamp episode adapts the supplied November 20 note on color trials, misleading displays and a Hawking-powered ship. Its local ticks, energy values and inclusive latch are terms chosen for this finite test.
