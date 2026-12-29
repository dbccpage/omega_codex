# Passage tallies and testimony at reunion

The encounter paper asks when a count measures a participant's elapsed time and what a record can establish about the way that participant lived the encounter. At DAG revision `d1a9429d`, DER-13003 supplies the walk comparison, DER-13004 gives the test for recovering a readout from shared reports, and DER-15022 applies that test to allowed continuations. The two constructions below use those inputs. [DAG snapshot](https://github.com/dbccpage/omega_codex/blob/d1a9429d3284d9dffec6d759096a55f25f3584a6/dag/derivation_dag.json) · [Encounter paper, §7](../paper.md#7-limits-and-further-tests)

## When does a passage tally measure elapsed time?

**OWE-11003.** At departure and reunion the two participants match the events on their sheets. Each keeps the identity of the clock carried, the ordered endpoints of every leg, the clock readings there, and the rule for translating a signal record into integer ticks $w(e)$. They agree on a positive duration $h$ per tick and compare their carried clocks against that unit. For an ideal clock with readings $C_i$ in seconds, the check on each forward leg $e=(a,b)$ of participant $i$ is

$$C_i(b)-C_i(a)=h\,w(e)>0.$$

The readings must be available independently of the rule being tested. Summing over consecutive legs cancels the intermediate readings, giving $hW(p_i)=C_i(\mathrm{reunion})-C_i(\mathrm{departure})$. Each clock's arbitrary origin cancels too. Conversely, a rule that measures elapsed time on every allowed passage must pass the single-leg check. This permits two people at the same reunion to have different total readings. On a real clock the parties would record calibration errors and infer a strict ordering only if the error bound on the difference excludes zero. DER-13003 supplies the signed comparison $W(p)-W(q)=W(p\,q^{-1})$. A traveler who turns around adds another forward clock increment. [Walk tally derivation](../../../dag/derivations/12_reasoning/der_13002_report_descent.md) · [Matched clock readings](../../../lean4/WitnessedDifference/ClockComparison.lean)

**One signal record, three orderings.** Record the increments $(u,v)$ of two directed signal counters on each leg. In counter coordinates the stay-at-home twin goes from $(0,0)$ through $(5,5)$ to $(10,10)$. The traveler goes through $(2,8)$ to the same reunion. Both parties see the same four leg records under every proposed rule. Each rule agrees that a balanced leg $(k,k)$ lasts $k$ ticks.

| Ticks assigned to a leg $(u,v)$ | Home, $(5,5)+(5,5)$ | Traveler, $(2,8)+(8,2)$ | Traveler minus home |
| --- | ---: | ---: | ---: |
| Minimum | $5+5=10$ | $2+2=4$ | $-6$ |
| Arithmetic mean | $5+5=10$ | $5+5=10$ | $0$ |
| Maximum | $5+5=10$ | $8+8=16$ | $+6$ |
| Geometric mean | $5+5=10$ | $4+4=8$ | $-2$ |

Choosing the product means supplying the metric rule $(\Delta\tau/h)^2=uv$ on each uniform leg and taking its positive square root. For example, this is the flat spacetime interval when $hu=\Delta t-\Delta x/c$ and $hv=\Delta t+\Delta x/c$. The minimum, mean and maximum rows show exactly what signal counting and agreement on balanced clocks leave free. Applying the geometric mean to the *journey totals* would erase the turn and give both twins ten ticks.

**A finite model with gravity.** Take two ten-second intervals of Schwarzschild coordinate time. Supply the exterior metric of a static spherical mass $M$ as an additional physical term. At fixed areal radius $r>r_s=2GM/c^2$, its static clock rate is $N(r)=\sqrt{1-r_s/r}$. For a leg at that radius with constant speed $v$ measured by a local static observer, the elapsed time is

$$\Delta\tau=N(r)\sqrt{1-v^2/c^2}\,\Delta t.$$

At $r=4r_s/3$, $N=1/2$. One twin hovers. The other travels a fixed-radius arc at $3c/5$ and retraces it at the same speed, with an idealized instantaneous turn. They depart and reunite together. With $h=1$ second the leg tallies are $(5,5)$ and $(4,4)$ respectively, giving ten and eight elapsed seconds. To isolate the gravitational term, compare stationary dwells of ten coordinate seconds at $4r_s/3$ and $25r_s/9$. They give five and eight proper seconds. The common coordinate interval and the radius-dependent rate are explicit terms of that comparison. Applying it to actual clocks requires their calibration. [Stationary clock model](derivations.md#case-m-schedule) · [Exact finite checks](../code/python/test_encounter_targets.py)

## When does a record support a claim about someone's experience?

**OWE-11004.** A and B agree to test the claim “I felt unsure whether Bob had C's cue when we sealed our command.” They identify A as the speaker, the trial and latch she is referring to, when she answers, and which records she has seen. A records her answer before the joint review. B can check its source and event, read it back to A, and retain any correction with its own date. A can say *yes*, *no*, *cannot tell*, or *I noticed that only later*. The last two leave the claim about the latch unsettled. An endorsed answer supports an attribution to A on the shared term that her own account is evidence about that occurrence. For example, if A uses a dedicated key to mark moments of felt uncertainty, two dated presses that she subsequently confirms support the specific claim that A reported two such moments.

To use a record as a proxy, both parties must also fix a prediction before hearing A's answer. For a tally, specify the clock or counter, interval and threshold (for example, two or more marks predict *yes*). For an ambiguity flag, name the report family and the particular question it leaves unresolved, then specify which flag value predicts *yes*. For a fresh predicate $P$, specify what observation sets it, when, and which answer it predicts. For example, let $P$ record that A asked B to repeat the timing explanation before the latch, and test the prediction that she felt unsure. Without such a term $P$ may be empty or full on exactly the same records. Keep the prediction and A's answer separately. A contrary definite answer is a counterexample to an exact reading on those trials. A matching prediction supports that reading only over the cases checked. [DER-13004 on recoverable tallies, ambiguity flags and fresh predicates](../../../dag/derivations/12_reasoning/der_13004_report_closure.md)

**The additional-report test.** Use the paper's two possible offsets of Bob's cutoff. In the packet for joint review, first show only the green cue, the same crew latch and a tally of two marks. Call these fields $F$. Then add the authenticated pulse bit $S$ identifying the offset. Compare both packets against A's *same sealed answer about the original latch*. Her reaction to opening the packet would be a new occurrence. These four rows are possible histories for testing the inference.

| Common packet $F$ | Added bit $S$ | Did C's cue reach Bob by cutoff? | A's sealed answer |
| --- | ---: | --- | --- |
| Green, latch, two marks | 0 | No | Yes |
| Green, latch, two marks | 0 | No | No |
| Green, latch, two marks | 1 | Yes | Yes |
| Green, latch, two marks | 1 | Yes | No |

The first and third rows agree on $F$ and differ on delivery. Within each value of $(F,S)$ all rows agree on delivery, so the extra report removes that ambiguity. In the first row the delivery-ambiguity flag goes from one to zero while A's sealed answer stays *yes*. The first two rows also agree on the refined packet and differ on A's answer. Thus no decoder of those packet fields, including the tally or either version of the flag, can recover her answer on all four rows. Appending A's answer makes her testimony recoverable by both parties. [Two-offset timing control](derivations.md#which-branch-can-the-crew-justify-locally) · [Executable four-row control](../code/python/test_encounter_targets.py)

DER-15022 gives a parallel two-state example. The same transmitted symbol is compatible with two different profiles of allowed next moves. A single supplementary bit distinguishes the profiles. Learning which move was possible, identifying the move A actually made, and hearing what it was like for her each require different evidence. The four histories above are stipulated. A participant trial would need A's own response before anyone could attribute felt uncertainty to her on these terms. [DER-15022 on continuation recovery](../../../dag/derivations/08_spine/der_15022_continuation_recovery.md)
