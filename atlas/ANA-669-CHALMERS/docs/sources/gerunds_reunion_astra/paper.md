# Reunion after unequal durations

*What clocks, cameras, and local decisions can establish*

## Abstract

A ship’s crew reunites with a planet observer after their clocks have accumulated different durations. Which ship events can the planet’s camera reconstruct, and what could the crew have inferred before acting? We study those questions with stationary clocks, light signals, and a decision with a deadline. In one benchmark, a two-hour recording samples light emitted over forty Julian years. At thirty frames per receiver second, neighbouring frames sample ship events 97.4 minutes apart. In a four-person coordination task, a specified entangled pair wins with probability $17/20$, while every setting-independent, noncommunicating local classical strategy wins with probability at most $3/4$. In a second schedule, two offsets of the distant partner’s clock fit the same cue, crew clock, and shared calibration, yet select opposite branches of his program. One retained bit from a pretrial pulse distinguishes the two. With the fixed entangled pair and Bob’s specified program, the best guaranteed success over the crew’s binary qubit measurements in the absence of that bit is $11/16$ for zero and $13/18$ for one. These are consequences of specified worldlines, records, and agreements. How a person experiences recognizing a reason and revising a commitment remains an open question.

## 1. The question at reunion

Imagine that A kept a return beacon running for someone she hoped to see again. B tended it on the same ship, through the same forty years. A might describe those years as keeping a promise. B might describe them as captivity. On the planet, a camera has been recording for two hours. Reading the two clocks, reconstructing the events that sent light to the camera, and understanding what A or B lived through each require different evidence.

A practical version of the question arises *before* reunion. A and B see a green cue. Their partner Bob, at a distant station, will use one procedure if the authenticated cue reaches him before his cutoff and another if it arrives late. A and B must seal their own command first. They can agree on what they see and still have to ask which procedure the evidence warrants.

We call a target **recoverable from a report** when every history compatible with that report gives the same target value. The report available at a deadline can include an earlier agreement, a calibrated clock reading, and an authenticated message. We can therefore compare records that differ by a single entry and ask when the warranted action changes.

The contribution of this paper is a set of worked encounters in which signal propagation, the records available at commitment, and a specified decision policy jointly determine which actions are feasible and what they can achieve. The stationary clock relation, report-recovery criterion, and CHSH comparison are established ingredients. The four benchmarks put them to different uses.

| Benchmark | What varies or is compared | Essential terms | What it establishes |
| --- | --- | --- | --- |
| V and H, the camera | Clock-rate ratios of $175{,}320$ and $20$ | Stationary dwell, specified optical path, declared recording rule | The span of emitted events sampled in two receiver hours |
| M, the coordination task | Quantum and local tables with identical single-wing statistics | C observes the cabin. Decision windows are spacelike, settings fresh and independent, and the command policy fixed. | Joint success with timely records and commands |
| The Living Decision | Crew evidence and Bob’s programmed cutoff | C creates the fresh cue. The stations are supported, Bob follows his specified program, and the clock and calibration model is declared. | Which branch the crew can infer and what it can guarantee |
| The reserve lamp | Transit time of a wiring correction | The energy record precedes the latch. A conversion guarantee and prior authorization govern the reserve case. | Which command the same color reports can accompany |

## 2. What two hours of film can contain

Let $M$ denote the ship and $P$ the planet camera. During the specified dwell both are stationary in a Schwarzschild exterior. On a chosen optical path the coordinate flight time is a constant $\mathcal T$. Write the station clocks as $\tau_i(t)=N_it+\beta_i$, where $N_i=\sqrt{1-r_s/r_i}$, $r_s=2GM_G/c^2$, and $M_G$ is the source mass. Light received at coordinate time $t$ left at $t-\mathcal T$. Eliminating $t$ gives

$$
\tau_M^{\rm emit}=R\,\tau_P^{\rm receive}
 +\beta_M-R\beta_P-N_M\mathcal T,\qquad R=N_M/N_P.
$$

The slope gives the duration of the source interval. The offset identifies *which* interval it was. The recording may start with events that took place well before the camera opened. Images of the later reunion require light from that later event. [Schwarzschild geometry](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S6.html)

| Two-hour camera dwell | Ratio $R$ | Ship time spanned | Ship time between samples at 30 receiver frames/s |
| --- | ---: | ---: | ---: |
| V | $175{,}320$ | 40 Julian years | $5{,}844$ s, or 97.4 min |
| H | $20$ | 40 hours | $2/3$ s |

Both recordings contain 216,000 frames at the stated rate. A clock dial can advance through whole revolutions between samples. Recovering the intervening events requires further constraints on the source and the recording apparatus. The ratio also describes a dwell. A full round trip adds the positive proper duration of each travel leg to the reading on that traveller’s clock.

An integrated exposure gives a concrete failure of recovery. Divide one receiver frame into four equal bins. The affine clock map sends them to four equal source-time bins of 1,461 seconds each in V. Let the calibrated pixel sum their on/off brightness, with one count per illuminated bin. In one history the four bins read $(1,1,0,0)$ and in another $(0,0,1,1)$. All other frames are dark. The complete two-hour films agree, including a count of 2 in the selected frame. The light was on throughout the first half in just one history. A second exposure restricted to that half, at the same gain, gives 2 and 0. The instantaneous-shutter model has a different witness. A hand can rise and return strictly between two shutter openings while every sampled position agrees with a motionless hand. Integrating over that interval can detect the change. [Exposure and shutter controls](code/python/test_replay.py)

There is a physical price for placing stationary clocks close together at a large rate ratio. Let $\ell$ be outward proper radial distance and $a$ the proper acceleration needed to hold a station. The identity $d\log N/d\ell=a/c^2$ gives $D_1\ge c^2\log(R)/a_{\max}$ when acceleration is capped throughout the interval. Here $D_1$ is proper separation on the static radial slice. The bound applies to supported radial clocks in this exterior. At a one-$g$ cap it gives about 11.70 light-years in V and 2.90 in H. A different itinerary requires its own worldline integral and optical calculation. [Distance and travel claims](paper_claim_ledger.md#gr-dist)

A second hovering thought experiment, B1, illustrates the difference between a transported spectrum and a decoded label. Its lower clock advances five seconds for every six on the upper clock. Light emitted upward at 540 nm reaches the upper station at 648 nm. With the source encoding and transfer known, a reader can still infer the source label GREEN. What colour that person sees calls for a separate appearance match. [B1 geometry and optical calculation](docs/laboratory_and_space_tests.md#b1)

## 3. What a shared report determines

Let $H$ be the histories allowed by the terms, $q(h)$ the report available to a participant, and $f(h)$ the answer sought. A decoder on the reports that actually occur exists exactly when

$$
q(h)=q(h')\quad\Longrightarrow\quad f(h)=f(h').
$$

A decoder takes a single value on each report, which proves necessity. Conversely, take any history producing that report and return its target value. The implication makes the choice immaterial. For a finite set of histories, if $k$ different target values occur within one report, a truthful additional label needs at least $k$ possible values there. That bound counts distinguishable messages for exact recovery on those histories. [Report-descent result](../../lean4/Reasoning/ReportDescent.lean) · [Record and continuation claims](paper_claim_ledger.md#gr-side)

### The lamp and the ship’s reserve

The ship starts the hour with 7 energy units, needs 3 for life support, and must keep 4 in reserve. Its collector has already recorded 4 more units, half guaranteed usable within the hour. Conserving leaves $7+2-3=6$. Proceeding costs another 3. A and B have jointly authorized proceeding on an ordinary green indication. On this trial the wiring is inverted, and each independently names the lamp green.

A maintenance notice issued at ship tick 4 identifies the inversion. B relays the authenticated notice to A. Their joint check takes two ticks after B receives it. Their agreement requires both to accept a revision by the latch at tick 9, inclusive.

| Notice transit (ticks) | B receives the notice | Joint check finishes | Sealed command | Remaining reserve |
| ---: | ---: | ---: | --- | ---: |
| 3 | 7 | 9 | Conserve | 6 |
| 8 | 12 | 14 | Proceed | 3 |

The two histories give the same pair of color names. They give different commands and balances, which proves that neither quantity factors through the names. If the lamp is instead disconnected and its color is independent of two equally frequent energy states, each state remains equally likely at either color. An appearance comparison needs observations of the participants. A proposed physical collector would have to supply the usable energy stipulated here. [Finite lamp controls](code/rust/tests/lamp_and_reserve.rs)

## 4. A coordination task with the same local statistics

In case M, A and B share a cabin and receive one fresh bit $x$. At the other wing Bob receives $y$. C films the cabin from a third station. Both inputs are uniform, mutually independent, and independent of preparation and any shared classical randomness. The optical path to C is causal. The two input-to-commitment windows at the opposing wings are spacelike on the specified schedule. A and B have 92.12 proper seconds to act and Bob has about 96.04. An early disclosure of a current bit would invalidate that comparison. [Worldlines, timing tolerances, and relay control](docs/derivations.md#case-m-schedule)

The rescue controller uses the original bits and the commands actually sealed, $a$ and $b$. A successful trial requires $a\oplus b=xy$ and timely delivery of the required records. A refusal, missing command, or missed gate counts as a failed issued trial. In the ideal comparison the two wings commit their measured outcomes and deliver all records. Distinguishing the displayed cue, chosen setting, outcome, and final command is essential to stating this policy. Three readouts distinguish whether the controller’s operation succeeded, whether the participant’s stated inference was correct, and whether the participant endorsed the operation. A refusal can lose an issued trial after a correct inference. A command can succeed even when the reason given for it rests on a false premise.

On the state $|\Phi^+\rangle=(|00\rangle+|11\rangle)/\sqrt2$, take the crew observables $A_0=Z$, $A_1=X$ and Bob’s $B_0=(3Z+4X)/5$, $B_1=(3Z-4X)/5$, with $+1$ encoded as command zero. Both single-qubit marginals are uniform. The correlators $E_{xy}=\mathrm{tr}(A_x^T B_y)/2$ determine the cell probabilities $[1+(-1)^{a+b}E_{xy}]/4$.

| Inputs $xy$ | $E_{xy}$ | Quantum winning weight out of 20 | Matched local winning weight out of 20 |
| --- | ---: | ---: | ---: |
| 00 | $3/5$ | 16 | 16 |
| 01 | $3/5$ | 16 | 16 |
| 10 | $4/5$ | 18 | 14 |
| 11 | $-4/5$ | 18 | 14 |

A deterministic local strategy must choose four response bits $a_0,a_1,b_0,b_1$. XORing the four desired parity equations makes every response bit occur twice, while the four right sides XOR to one. At most three equations can hold. Constant zero attains three, and mixing strategies independently of the settings preserves the bound. The displayed local table also attains it with the same uniform single-wing marginals as the quantum table. The quantum success rate is $68/80=17/20$, a gain of $1/10$ over $60/80=3/4$. The denominator 80 expresses the ideal probabilities on a common scale. An experimental success rate would require issued trials and a record of every outcome. [Matched local witness](lean4/T06Verified.lean) · [Payoff derivation and controls](docs/derivations.md#case-m-payoff)

This is a second kind of obstruction. Every displayed quantum context has nonnegative cell weights. The parity bound excludes a *single setting-independent local model* reproducing all four contexts. By contrast, the lamp proof exhibits two ordinary histories with the same report and different targets. Each argument specifies the object whose existence is at issue. The CHSH inequality and the formulation of nonlocal games supply the comparison with earlier work. [Clauser et al.](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.23.880) · [Cleve et al.](https://arxiv.org/abs/quant-ph/0404076)

<a id="the-living-decision"></a>

## 5. The Living Decision

In this schedule C creates the fresh cue. The parties have agreed what Bob will do at his cutoff. If he has authenticated $x$, he sends $xy$, for which the matching crew command is zero. Otherwise he measures his half of the pair, for which the matching crew procedure is the measurement indexed by $x$. If the crew chooses the wrong procedure, the unmatched quantum output is unbiased and success falls to $1/2$.

Place the source C, crew L, and Bob R at areal radii $100,200,400$ in units of $r_s$. Use $T_0=r_s/c=10{,}000$ seconds and $s=t/T_0$. The stations are supported on a common radial line. Integrating the radial null equation gives the earliest flight time between outward radii $u<v$ as

$$
d(u,v)=(v-u)+\log\!\frac{v-1}{u-1}.
$$

For every future causal segment, $ds\ge |d(u+\log(u-1))|$. The triangle inequality across segments gives the same end-to-end lower bound for a relay, and the direct ray attains it. C issues $x$ at zero. The crew receives it at $100.698185$ and latches its command at $101$. Seeing the cue and making a decision take place within about 50.18 minutes on their clock.

| Event at R | Time $s$ with the reference clock zero |
| --- | ---: |
| Bob checks for an authenticated $x$ and generates $y$ | 300.5 |
| Bob seals $b$ | 300.51 |
| Earliest direct source cue | 301.393842 |
| Earliest crew command sent at its latch | 301.695657 |
| Interlock scores the two commands and original inputs | 302 |

Bob has 99.87 seconds on his clock between cutoff and latch. At the stated gate, all four records can be present. Moving only the interlock to $301.5$ loses every issued trial because the crew command is still in flight. It does not suffice that the original source cue has arrived. [Timing proof and gate controls](docs/derivations.md#2-when-can-bob-first-receive-the-cue)

Local use and delivery to the interlock have separate deadlines. Bob uses $y$ at the cutoff to choose his measurement setting or compute $xy$. Having $y$ by that cutoff, inclusive, makes his procedure possible even if the record reaches the gate later. A $y$ first available after the cutoff makes that prescribed choice unrealizable. If Bob had $y$ in time but its record never reaches the gate, the choice was possible and the issued trial still fails. The crew likewise needs $x$ by its local choice for an $x$-indexed measurement. A precommitted constant zero is independent of that input. Both procedures still require the original authenticated $x$ at the scoring gate. [Interlock controls](code/rust/tests/living_decision.rs)

### What can the crew infer before committing?

The crew can use its cue, clock, and calibration sheet before it seals its command. In the two stipulated schedules with the same radius labels and local proper-clock programs, a calibrated first-light reading at L differs by 4,461.24 crew seconds between the stationary Schwarzschild and inertial-flat cases. The respective readings in units of $T_0$ are $\sqrt{199/200}\,[100+\log(199/99)]$ and $100$. Symmetric closed uncertainty intervals of radius $e$ are disjoint exactly when $2e$ is smaller than their exact separation. This test requires a launch epoch, a calibrated crew clock, and a bound on how late it logged the first light. A later frame of a continuing broadcast introduces its own age uncertainty.

The branch rule compares *usable authenticated arrival* with Bob’s cutoff in each compatible history. In the curved reference schedule the earliest light misses the cutoff by 8,938.42 coordinate seconds. In the inertial-flat comparison the direct cue precedes the cutoff by 1,241.40 seconds. Inferring actual communication there also requires delivery and authentication within that margin. More generally, one accelerated flat arrangement fits all six directed clock transfers and frequency ratios of the curved arrangement. A crew accelerometer with absolute error at most $0.18\ \mathrm{m/s^2}$ separates the stated curved prediction from the stationary common-boost class that fits the C–L transfers on exact clock data. The optical record alone therefore leaves a geometry choice open. [Flat fit](docs/derivations.md#the-same-six-light-transfers-in-an-accelerated-flat-apparatus) · [Acceleration bound](docs/derivations.md#a-local-acceleration-measurement)

Now keep the curved geometry and change only Bob’s stable clock zero. On its normalized display $s-\delta$, Bob’s cutoff always reads $300.5$, with $\delta\in\{0,1\}$. The crew’s original local records can agree in both histories. The arrival $301.393842$ misses the cutoff $300.5$ when $\delta=0$ and precedes $301.5$ when $\delta=1$. This counterexample applies even after the crew has seen its cue.

One earlier observation suffices. An authenticated pulse issued by Bob’s clock at display $-102$ reaches the crew at $98+\delta+\log(399/199)$ in coordinate units. Comparing its arrival with the crew mark corresponding to $s=99$ distinguishes the offsets before the fresh cue. With no distinguishing value the two histories share a report and select opposite branches. Thus one bit of retained information is both sufficient and necessary for exact branch recovery on this pair. The original report supplies no probability weights for the two offsets. [Two-offset calculation](docs/derivations.md#which-branch-can-the-crew-justify-locally)

**What the pulse assumes about rate.** Keep the propagation fixed and compare $c_0(s)=s$ with $c_1(s)=(805/807)(s+102)-102$. Both clocks display $-102$ at $s=-102$. The calibration pulse leaves at the same event and produces the same crew observation. The display cutoff $300.5$ occurs at $s=300.5$ on the first clock and $s=301.5$ on the second. The source cue arrives between them. The inference from one pulse in the preceding example used the common clock rate.

Two distinct exact pulses repair this ambiguity for an affine clock $c(s)=a s+b$. Subtract the calibrated propagation delay from each reception to obtain emission epochs $s_1,s_2$. For pulse labels $v_1,v_2$, the rate is $(v_2-v_1)/(s_2-s_1)$ and $b=v_1-a s_1$. The second display label $-101$ separates these two clocks by $2/805$ coordinate units at emission. For a pulse at display $v$ with emission epoch in $[t_-,t_+]$ and a positive rate bounded throughout by $[a_-,a_+]$, a later display cutoff $D$ lies in $[t_-+(D-v)/a_+,\,t_++(D-v)/a_-]$. At $v=-102$, exact emission time $-102$ and rates from $805/807$ to $1$, the resulting interval is $[300.5,301.5]$. The two clocks above realize opposite branches. With uncertain timestamps or rates, a cutoff range that straddles arrival leaves the forecast unresolved unless other records exclude a history. [Exact calibration controls](code/python/test_replay.py)

### Choosing a policy under uncertainty

Let $\kappa_x$ be the crew’s conditional probability, *if its evidence warrants one*, that Bob received the cue early. In each branch the shared state and readout are as specified, $y$ is uniform, branch membership does not select outcomes, and the crew chooses before inspecting its outcome. With equal other costs, the objective is success on all issued trials. The following conditional payoffs follow by summing the two rows for each observed cue.

| Crew and Bob | Given $x=0$ | Given $x=1$ |
| --- | ---: | ---: |
| Both use communication | 1 | 1 |
| Procedures differ | $1/2$ | $1/2$ |
| Both measure | $4/5$ | $9/10$ |

Sending zero has value $(1+\kappa_x)/2$. Measuring has value $4/5-3\kappa_0/10$ for zero or $9/10-2\kappa_1/5$ for one. Measuring wins strictly below $3/8$ and $4/9$, respectively, with a tie at equality. The same credence can justify different actions for different observed cues.

When both offsets fit and no branch weights are supplied, maximize the **worse** of the two branch payoffs. A binary measurement on the crew’s qubit has effects $(I\pm M)/2$, with $M=m_0I+\boldsymbol m\cdot\boldsymbol\sigma$ and $|m_0|+\|\boldsymbol m\|\le1$. Its early-branch success is $(1+m_0)/2$. On the late branch the value is $(1+r_xm_{\rm axis})/2$, with $(r_0,r_1)=(3/5,4/5)$ and axis $Z$ or $X$. To guarantee $(1+z)/2$ on both branches requires $m_0\ge z$ and $m_{\rm axis}\ge z/r_x$, whence $z\le r_x/(1+r_x)$. Randomizing locally between sending zero and measuring along the axis attains equality.

| Cue already seen | Probability the crew sends zero in the mixture | Guaranteed success |
| --- | ---: | ---: |
| $x=0$ | $3/8$ | $11/16$ |
| $x=1$ | $4/9$ | $13/18$ |

Choosing a rule *before* a uniform cue against one common unknown offset gives a different optimum, $23/32$. One attaining rule sends zero with probability $7/8$ when $x=0$ and always measures when $x=1$. The adversary must use the same offset for both cue values in this comparison. [Optimization over all binary qubit measurements and the pre-cue bound](docs/derivations.md#which-branch-can-the-crew-justify-locally)

Allow the delivery branch to depend on the cue while preserving the conditional state, uniform $y$, and the same payoff rule. For the preceding $7/8,0$ policy the early and late values at $x=0$ are $15/16$ and $43/80$. At $x=1$ they are $1/2$ and $9/10$. Enumerating the four branch maps gives the following uniform averages.

| Bob’s branch at $x=0$ | Bob’s branch at $x=1$ | Common-offset attaining policy | Cue-specific robust mixtures |
| --- | --- | ---: | ---: |
| Early | Early | $23/32$ | $203/288$ |
| Late | Late | $23/32$ | $203/288$ |
| Early | Late | $147/160$ | $203/288$ |
| Late | Early | $83/160$ | $203/288$ |

For independently selectable branches, the least uniform payoff of a given policy is the average of its two cue-wise minima. Each minimum is bounded by the corresponding post-cue optimum above. Using the attaining mixture on each cue reaches their average, $(11/16+13/18)/2=203/288$, against every map. The $23/32$ guarantee therefore depends on requiring the same branch at both cue values. [Exact enumeration](code/python/test_replay.py)

## 6. The decision as it is lived

On a green trial A first expects Bob to have C’s bit. B points to the authenticated pulse and asks which prediction A would retract if Bob’s cutoff were a full unit later. At $301.5$ Bob could have C’s original bit. The crew’s sealed command would still be in flight. A can distinguish the two packets, endorse measuring at the actual cutoff, and remain afraid that the interlock will reject what they send. The exchange is a specified episode. The two arrival times explain which forecast the correction warrants. The account of A’s endorsement and fear supplies further human terms. [The exchange and what it leaves open](docs/derivations.md#which-forecast-does-a-retract)

A separate lamp agreement permits a participant to withhold endorsement. Hold fixed a red report, a timely authenticated inversion notice, and six intercepted energy units. The corrected forecast says that proceeding leaves exactly the four-unit reserve. Two participants can draw that correct inference while one authorizes proceeding and the other refuses. The controller scores a completed operation in the first history and a failed issued trial in the second. Conversely, a participant who claims eight units were collected also predicts a sufficient reserve and can seal the same successful command. The claim about the energy record is false. These histories distinguish the correctness of the forecast, the truth of its stated premise, and consent to act. They specify a refusal rule distinct from the standing authorization in §3. [Endorsement and actual-command control](code/rust/tests/lamp_and_reserve.rs)

Jeremy’s hypothesis of *adverbial priority* begins with experiencing as it occurs. On this proposal redness is a distinction articulated within experiencing. Naming and distinguishing are themselves acts someone undergoes. A calculus adequate to that proposal would have to preserve organization as well as names. A red circle beside a green square and a green circle beside a red square supply the same list of colors and shapes. Reversing who fears whose departure changes the direction of a relation. Seeing a lamp, remembering it, and thinking about it change the mode. A list can stay fixed while each of these distinctions changes. [Source of the hypothesis and binding examples](docs/README.md#naming-and-adverbial-priority-in-the-source-discussion) · [Claim and open experiential question](paper_claim_ledger.md#gr-owe-11004)

A and B can likewise share a clock without sharing what tending the beacon meant to them. A future account would have to explain how one person takes up a particular reason, can correct an earlier judgment, and can distinguish understanding from endorsement. The camera, command logs, and success counts constrain when a change could have happened. A participant’s report and the terms for interpreting it would supply evidence of a different kind.

## 7. Limits and further tests

The camera benchmarks concern stationary dwells. For OWE-11003, a tally measures elapsed time when its increments agree leg by leg with the participant's calibrated clock. The same twin signal counts give a shorter trip, a tie or a longer trip under three rules that agree on balanced clocks. A finite out-and-back example gives ten and eight seconds on a supplied Schwarzschild rate law. Calibration along a general trajectory remains open. The model of local inference assumes specified clocks, worldlines, and channels. A physical test would need measured timing errors, authentication delays, and an independently characterized energy supply for the lamp example. A changed override or loss policy must score the same original inputs across all issued trials. These tests could change the numerical operational conclusions. [Clock terms and twin comparison](docs/tally_and_experience.md#when-does-a-passage-tally-measure-elapsed-time)

What it is for A to see green, understand B’s reason, or live the decision as fidelity or captivity remains open (OWE-11004). A and B can test a narrower claim by recording A's own answer about felt uncertainty at the latch before opening a supplementary report. The report resolves whether the cue reached Bob. Either answer from A is compatible with that delivery record. [Participant terms and four possible histories](docs/tally_and_experience.md#when-does-a-record-support-a-claim-about-someones-experience) · [Open questions and past controls](docs/encounter_register.md#verdict-and-remaining-questions)

### Proposed laboratory and space studies

In the docking task, A and B must choose a red or green cradle before its identity is revealed. The eight docking studies (L1–L8) vary the colour encoding, active inspection, posture, division of evidence, correction channel, shared ledger, retained summary, or training. Each has an observable comparison that could challenge its model. For example, two packets that currently recommend green can require opposite actions when one input is reset. With exact deterministic answers and no fresh information, retaining the present answer takes two distinguishable records. Adding a reset of the preparation input raises that to four. Allowing each of the three inputs to be reset independently raises it to eight. How people actually answer is an empirical question. [Human protocols and record minima](docs/laboratory_and_space_tests.md#l1)

P1 would first measure a quantum-clock readout at independently calibrated proper-time differences, then couple that apparatus to the human decision. With a fixed visibility and residual phase, a blind binary commitment and the stated conditional independence, predicted success is $(1+V\cos(\epsilon)C)/2$, where $C$ measures alignment with the favoured choice. S1 would extend the comparison to remote clocks or memories on different worldlines while the two participants discuss together. The flight design and its sensitivity remain open. [Decision law](docs/laboratory_and_space_tests.md#decision-law) · [Laboratory apparatus](docs/laboratory_and_space_tests.md#p1) · [Space extension](docs/laboratory_and_space_tests.md#s1)

A ninth study asks a different question. Each person explores a colour pad. The pair votes SAME if the pads respond alike to a push, or DIFFERENT if one tint deepens while the other fades. Reversing both the pad response and the movement can preserve every displayed frame while changing what a new push would do. With the supplied illustrative calibration, the joint verdict contrast is 2.351 for the curved-clock quantum model and 1.663 for a shared classical rotor. A flat-clock model gives a zero total by cancellation. Using only resting hue or only signed colour change gives zero in each individual setting. The four setting means distinguish these predictions. [SAME/DIFFERENT protocol and replay](docs/laboratory_and_space_tests.md#l9)

## Data and code availability

The [reader notebook](jupyter_notebooks/reunion.ipynb) and [standard-library Python replay](code/python/replay.py) reconstruct the camera spacing, timing and clock-offset cases, quantum payoff, decision guarantees, and reserve histories. The [worked derivations](docs/derivations.md) give the continuous proofs, refinements for visibility and loss, and the source of each example. The [claim ledger](paper_claim_ledger.md) records their individual terms and limits. The [laboratory appendix checks](code/python/test_laboratory_benchmarks.py) reproduce the finite decision and retention examples and B1’s static clock and wavelength ratios.

The two stored scoped replays cover 56 distinct Lean declarations across their overlapping targets. The Living Decision receipt includes both compiled T06 tables and 25 named Rust tests. The original T03 control fails at its recorded line 59. The continuous qubit optimum, accelerated-flat construction, and claim about occurring experience have distinct standing in the ledger. Those receipts record earlier runs on the sources identified by their digests. The [decision-review replay](docs/evidence/decision_review_replay.json) separately records the new exact Python controls and the two updated Rust suites. The three renamed verbatim Lean controls retain their original bytes. [Formalization guide](lean4/README.md) · [Rust controls](code/rust/tests/README.md) · [Replay receipts](docs/evidence/README.md) · [Checker defects](docs/review_findings.md)

## References

1. David Tong. *General Relativity*, §6.1, “The Schwarzschild Solution.” The stationary clock and radial propagation calculations use this metric. [Author’s lecture notes](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S6.html)
2. John F. Clauser, Michael A. Horne, Abner Shimony, and Richard A. Holt (1969). “Proposed Experiment to Test Local Hidden-Variable Theories.” *Physical Review Letters* 23, 880. [Publisher](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.23.880)
3. Richard Cleve, Peter Høyer, Ben Toner, and John Watrous (2004). “Consequences and Limits of Nonlocal Strategies.” The cooperative-game formulation supplies the comparison with local strategies. [Author manuscript](https://arxiv.org/abs/quant-ph/0404076)
