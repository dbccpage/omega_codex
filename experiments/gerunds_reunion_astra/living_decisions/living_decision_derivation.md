# The Living Decision

## A single derivation joining gravitational causality, quantum coordination, and embodied reasoning

**Original derivation written November 19, 2026. Reading text revised November 20, 2026.**  
**For Jeremy. The [project claim ledger](../paper_claim_ledger.md) records the integrated results.**

The [audited source](living_decision_derivation_audited_source.md) preserves the exact text cited by the [six-prompt audit](living_decision_reasoning_and_timing_audit.md).

This document develops the encounter already proposed in our conversation. Its organizing question is:

> What must an account preserve when people experience a presentation, reason about what another person can know, and commit an action whose consequences depend on quantum correlations and relativistic signal propagation?

The result is a concrete conditional derivation. In one specified geometry, two people have about fifty minutes to deliberate together. Their distant partner has about one hundred seconds. Relative to the fixed-position inertial control, the Schwarzschild schedule changes whether the fresh input arrives before his cutoff. A differently accelerated flat apparatus reproduces the same clock and spectral record. Correctly interpreting that information boundary and implementing the existing quantum procedure gives an ideal success probability of **17/20**. A particular mistaken prediction about his information produces a mismatched policy with success **1/2**. The best noncommunicating classical strategy is bounded by **3/4**.

The account also identifies a precise experiential target: someone apprehends why the distant partner cannot know the input yet, revises an expectation, remains afraid or uncertain, and commits. The operational calculation constrains this episode without deriving its occurring or felt character from a success bit.

“Perfect” here means a proposed target whose connections, assumptions, counterexamples, and remaining obligation are explicit. It does not mean that this document has solved consciousness or derived a quantum theory of gravity.

## 1. One encounter and four people

Use the source name **G** for the gravitational body, avoiding confusion between the original black-hole label B, local person B, and distant Bob.

| Location | People and role | What occurs there |
| --- | --- | --- |
| S1, denoted L | A and B, near one another | They attend to a cue, compare interpretations, assess reasons, choose a procedure, and commit action a. Together they form one Bell wing. |
| S2 at location P, denoted C | The filming observer | C generates the current optical task cue and films S1 through the gravitational channel. |
| S3, denoted R | Bob | He receives his own fresh task input y, determines whether x has arrived, and commits action b. R names his station, not another person. |
| Central source G | No additional observer | Its specified exterior geometry determines clocks, light paths, and tidal conditions. |

For the exact calculation, **P is the designated location of a supported platform or ship**. An ordinary planet is not assumed to hover. Replacing the supported worldline with an orbiting planet requires its orbital motion and a revised light-path calculation. That extension does not alter what the present benchmark asks about people.

The local crew sees a red/green distinction and must also make the further coordination decision. Keep these separate:

- x: the source's task condition, encoded optically;
- u: the input the crew actually interprets and uses to select a measurement;
- a: the locally committed coordination action;
- y and b: Bob's input and committed action.

Green/go and red/stop may be a learned local convention. They cannot simultaneously fix a in advance and leave a as the output of the specified quantum procedure. The additional decision Jeremy proposed supplies the coordination action.

### The lived scene

Suppose A is afraid and B hesitates. They both recognize the displayed cue. A initially thinks Bob will receive its source input before he must act:

> “Then we should send zero and let him combine the two inputs.”

B challenges the arrival estimate:

> “That estimate ignored the gravitational transfer time. Under the calibrated geometry, the input reaches him after his cutoff. He will use the quantum fallback.”

They inspect the calibration and clock evidence, question its provenance, and decide whether to accept it. A can distinguish the cue, understand the calculation, endorse the procedure, and still be frightened. Those are different aspects of the same occurrence.

This is a stipulated human vignette, not an empirical report of an experiment already performed. The people are admitted as experiencing participants. Their experience is among the things the eventual theory must recover; it has not been proved by giving them actor IDs. The complete exchange appears in [§11](#which-forecast-does-a-retract), where B poses a second cutoff without giving its verdict.

## 2. Declared terms

The derivation uses the following assumptions. Making them explicit prevents familiar mathematics from receiving credit for conclusions smuggled into the setup.

1. **Geometry.** A stationary Schwarzschild exterior describes the relevant region. Ships are supported at fixed radii, with negligible backreaction for this calculation. The exterior is unobstructed along the stated channels.
2. **Causal propagation.** Signals and relays remain inside the metric's causal cones. There are no additional shortcuts or previously available copies of the fresh inputs.
3. **Inputs.** x and y are independently uniform bits, independent of the shared preparation and any prior classical strategy variables. Bob's y is generated at the stated event. C's x is first generated at its stated event, not earlier offstage.
4. **Quantum apparatus.** One entangled pair is distributed before the inputs. Its state and local measurement frames are calibrated as specified below. Quantum memory, signal reception, support, shielding, and life support are apparatus assumptions; current engineering capability is not claimed.
5. **Actions.** a and b become physically fixed at their commitment events. Later communication cannot revise those actions. A mutable log or an unenforced promise would not satisfy this term.
6. **Trial accounting.** Every initiated trial remains in the operational accounting. Refusal, no detection, timeout, and loss receive a declared output or count as failure. The ideal 17/20 value assumes the specified complete implementation; default outputs do not automatically preserve it.
7. **Consequence.** A prearranged rescue interlock accepts the two actions exactly when a XOR b equals xy. Its evaluation occurs in a common causal future. The rule is an engineered mission premise, not a universal law of survival.
8. **Human occurrence.** The scene includes actual attending, distinguishing, reasoning, and committing. The mathematical account must state what it explains of these activities and what it has left as a term.

No independent observer confers existence on A and B's deciding. C's later recording is another situated source of evidence. Their agreement about a cue also does not, by itself, establish its source fidelity or identical felt appearance.

## 3. General relativity supplies a usable human schedule

### 3.1 Metric, clocks, and station positions

Write the exterior metric as

\[
ds^2=-N(r)^2c^2dt^2+N(r)^{-2}dr^2+r^2d\Omega^2,
\qquad N(r)=\sqrt{1-r_s/r},\qquad r_s=2GM/c^2.
\]

For a supported static clock, dτ=N(r)dt. This is a specified physical model and clock calibration, not an inference that a coordinate system supplies a universal experienced present. The standard Schwarzschild exterior and its null structure are described in [P1–P2].

Set

\[
T_0=r_s/c=10{,}000\ \mathrm{s}.
\]

| Station | Radius | Lapse |
| --- | --- | --- |
| C, the deeper filming observer | 100 r_s | N_C=√(99/100) |
| L, the co-deciding crew | 200 r_s | N_L=√(199/200) |
| R, Bob | 400 r_s | N_R=√(399/400) |

Thus r_s=2.99792458×10¹² m. The source mass is of order 10⁹ solar masses; the exact calculation uses r_s and does not depend on a measured mass for a named astronomical object.

The clocks are prepared with offsets corresponding to t=0. This is a declared stationary synchronization convention. Each participant's actions are programmed against their own proper clock. The causal conclusions below do not depend on treating the coordinate label t as a privileged present.

### 3.2 Derive the light-travel time

For a radial null ray, set ds²=0 and dΩ=0:

\[
\frac{dt}{dr}=\frac{1}{c(1-r_s/r)}
\]

for outward propagation. Integrating between radii α_i r_s and α_j r_s, with α_j>α_i, gives

\[
\mathcal T_{ij}
=T_0\left[\alpha_j-\alpha_i+
\ln\frac{\alpha_j-1}{\alpha_i-1}\right].
\]

Let d_ij=𝒯_ij/T₀. Our values are

\[
\begin{aligned}
d_{CL}&=100+\ln(199/99)=100.698184974590\ldots,\\
d_{LR}&=200+\ln(399/199)=200.695656592165\ldots,\\
d_{CR}&=300+\ln(399/99)=301.393841566755\ldots.
\end{aligned}
\]

Notice d_CL+d_LR=d_CR. Radial propagation along the same outward ray attains the earliest arrival; relaying or waiting cannot improve it.

### 3.3 Event schedule

| Event | Coordinate time t/T₀ |
| --- | ---: |
| C first generates x and broadcasts its optical encoding outward | 0 |
| A and B receive x at L | 100.698184974590… |
| A and B commit a | 101 |
| C receives the first image of their deliberation | 201.396369949180… |
| C receives the image of their commitment | 201.698184974590… |
| Bob generates y and applies his x-arrival cutoff | 300.5 |
| Bob commits b | 300.51 |
| The earliest source message carrying x reaches Bob | 301.393841566755… |
| The crew's committed action, sent directly, reaches Bob | 301.695656592165… |
| A future interlock at Bob's station can evaluate all four values | 302 |

The source broadcast is sampled at L without preventing its continuing toward Bob. Finite packet duration, reception, and measurement latency must fit within the stated windows. The idealized calculation uses sharp events; the strict margins permit bounded apparatus errors, but no particular hardware error budget is asserted here.

The crew's proper decision interval is

\[
\Delta\tau_L=N_L(101-d_{CL})T_0
=3010.595423\ldots\ \mathrm{s},
\]

about **50.18 minutes**. Bob's interval is

\[
\Delta\tau_R=N_R(300.51-300.5)T_0
=99.874922\ldots\ \mathrm{s}.
\]

The full protocol spans weeks because the stations are far apart. These are actual local intervals available for deliberation; no femtosecond detector window is being renamed a human decision.

### 3.4 Prove that current information cannot arrive in time

The critical source event is C's creation of x at t=0. Checking only its later reception by A and B would miss a potential communication channel.

Here,

\[
300.51<d_{CR}=301.393841566755\ldots.
\]

Even the deliberately transmitted source copy reaches Bob **8838.416 coordinate seconds after his commitment**, or about **8827.361 seconds on his clock**.

The largest time separation between any event in the crew's input-to-commitment interval and any event in Bob's input-to-commitment interval is

\[
(300.51-d_{CL})T_0
=199.811815025410\ldots T_0
<d_{LR}T_0.
\]

Those entire intervals are mutually spacelike. Bob's fresh y cannot reach the crew before a; neither the crew's current input nor its action can reach Bob before b.

For a general causal path in this exterior,

\[
dt\geq\frac{|dr|}{c(1-r_s/r)}.
\]

Angular excursions and radial backtracking add time. Every x-dependent relay begins in the causal future of C's generation event, so none beats the direct radial ray. The camera has its film before Bob decides, but forwarding the first image reaches Bob only at 502.790211515935… T₀. The film cannot supply his missing information in time.

These orderings have elementary rational certificates, independent of decimal rounding. Convexity of 1/u gives

\[
\ln(199/99)\leq\frac{100}{2}\left(\frac1{99}+\frac1{199}\right)
=\frac{14900}{19701}<1,
\]

so the crew receives its input before 101 T₀. Also,

\[
\ln(399/99)\geq\frac{300}{399}=\frac{100}{133}>\frac{51}{100},
\]

so x reaches Bob after 300.51 T₀. The first bound is deliberately loose; precise values describe the available human interval.

### 3.5 Support, tides, and distance definitions

The static proper acceleration follows from the metric:

\[
a(r)=\frac{c^2r_s}{2r^2N(r)}
=\frac{c}{2T_0\alpha^2N(\alpha)}.
\]

| Station | Supporting proper acceleration | Radial tidal differential across 2 m |
| --- | ---: | ---: |
| C | 1.506514 m/s² | 2.0×10⁻¹⁴ m/s² |
| L | 0.375681 m/s² | 2.5×10⁻¹⁵ m/s² |
| R | 0.093802 m/s² | 3.125×10⁻¹⁶ m/s² |

These values remove the particular problem of destructive tidal gradients or enormous hovering accelerations. They are not a complete habitat or propulsion design. Life support, radiation environment, fuel, and quantum storage remain specified resources.

On the stationary spatial slice,

\[
D_1^{\mathrm{proper}}=\int_{100r_s}^{200r_s}\frac{dr}{N(r)}
=100.348460389\ldots r_s.
\]

A primitive in dimensionless radius is

\[
F(\alpha)=\sqrt{\alpha(\alpha-1)}+
\ln(\sqrt\alpha+\sqrt{\alpha-1}).
\]

For D₂, specify the convention. C's areal radius is 100 r_s; its coordinate gap above the horizon is 99 r_s; its proper distance to the horizon on this slice is 102.491966557… r_s. These are different quantities. A static observer's radar distance to another station is c N_i 𝒯_ij, another explicit convention.

## 4. Gravity changes which procedure is feasible

### 4.1 The contingency agreed before separation

Bob cannot be assigned a new policy by a conversation he cannot receive. Everyone therefore agrees in advance:

- **Communicating branch C:** if Bob has authenticated current x by his cutoff, he computes b=xy. The matching crew action is a=0.
- **Quantum branch Q:** if Bob has not received x by the cutoff, he uses the quantum measurement prescribed by y. The matching crew procedure uses the interpreted x to choose its measurement and commits the resulting bit.

The crew must infer which branch the geometry, clock program, and apparatus permit. Its belief does not make Bob receive a message. In the actual idealized geometry, the arrival flag is false: Bob takes Q.

### 4.2 A precisely defined flat comparison

Replace the Schwarzschild exterior with Minkowski spacetime while retaining the radial position values, source time origin, protocol, and **programmed proper-clock deadlines**. This changes the physical setup; it is not a coordinate transformation of the same spacetime.

The crew's flat commitment time becomes

\[
t^{\mathrm{flat}}_{L,a}/T_0=N_L101
=100.747183583463\ldots.
\]

Bob's flat cutoff and commitment become

\[
\begin{aligned}
t^{\mathrm{flat}}_{R,y}/T_0&=N_R300.5=300.124139940459\ldots,\\
t^{\mathrm{flat}}_{R,b}/T_0&=N_R300.51=300.134127432636\ldots.
\end{aligned}
\]

Flat source-to-Bob transit takes 300 T₀. Current x now arrives **1241.399 seconds before Bob's cutoff**. The crew receives x before its own deadline as well. With the matching communicating policy, a=0 and b=xy satisfy the task with certainty.

The critical flat ordering can be checked without square-root approximation:

\[
\frac{399}{400}(300.5)^2>300^2,
\qquad
\frac{199}{200}(101)^2>100^2.
\]

Thus GR has a consequential job in the selected encounter: it changes current information availability and the appropriate procedure. Bell advantage itself can exist in flat spacetime. This calculation does not establish that every flat arrangement permits communication, or that a single timing discrepancy uniquely identifies curvature.

The crew can also notice that its own cue arrived later than the flat model predicts. The mistaken flat expectation below is an uncorrected-model control, not an equally successful fit to all the observations.

### 4.3 What the timing record identifies

A second flat comparison allows the platform trajectories and placement to vary. Three stationary common-boost orbits with a transverse separation can reproduce all six earliest clock maps $R_{ij}(u)=(N_j/N_i)u+T_0N_jd_{ij}$ for every emission, the frequency ratios, the camera timing and Bob’s late branch. The earlier fixed-position inertial control still gives early receipt. The simultaneous accelerated fit is an application of known light-transfer constructions. Its existence is proved analytically and its parameters were evaluated numerically. [Construction and sources](../derivations/README.md#the-same-six-light-transfers-in-an-accelerated-flat-apparatus)

For a stationary common-boost Minkowski apparatus fitting the reciprocal C–L timing and frequency ratio, the vacuum null interval bounds the L acceleration by $a_{\min}=c\log(N_L/N_C)/(T_0N_Ld_{CL})\approx0.7517924009\,\mathrm{m/s^2}$. Arbitrary constant transverse separation can only increase the required boost scale. Supported Schwarzschild predicts $a_S\approx0.3756809518\,\mathrm{m/s^2}$. At exact clock-transfer calibration, uniform readout separation follows for absolute error $\epsilon<(a_{\min}-a_S)/2\approx0.1880557246\,\mathrm{m/s^2}$. A $0.18\,\mathrm{m/s^2}$ error budget and $0.56\,\mathrm{m/s^2}$ threshold suffice. This discriminator addresses the declared stationary class. [Lemma, exact certificate and scope](../derivations/README.md#a-local-acceleration-measurement)

## 5. The quantum resource and the exact advantage

### 5.1 Reuse the existing T06 realization

Use the entangled state

\[
|\Phi^+\rangle=(|00\rangle+|11\rangle)/\sqrt2
\]

and observables

\[
A_0=Z,\qquad A_1=X,\qquad
B_0=(3Z+4X)/5,\qquad B_1=(3Z-4X)/5.
\]

Here A₀ and A₁ are measurements at the local crew's station; B₀ and B₁ are Bob's. Map a sign +1 to bit 0 and −1 to bit 1. Each observable squares to I, so these are valid binary projective measurements.

For Φ⁺, the XX and ZZ correlators equal 1 and the cross correlators vanish. Therefore

\[
(E_{00},E_{01},E_{10},E_{11})
=\left(\frac35,\frac35,\frac45,-\frac45\right).
\]

The corresponding probability rows, in output order (00,01,10,11), are

| Inputs xy | 20 P(a,b|x,y) |
| --- | --- |
| 00 | (8,2,2,8) |
| 01 | (8,2,2,8) |
| 10 | (9,1,1,9) |
| 11 | (1,9,9,1) |

Every marginal is 1/2. Bob's setting cannot signal a new message to the crew by changing its local output distribution. The quantum resource supplies useful joint correlations, not early access to Bob's current y. [P3–P4]

### 5.2 Derive the success probability

The mission compatibility predicate is

\[
W(a,b,x,y)=[a\oplus b=xy].
\]

For uniform independent inputs,

\[
p_W=\frac12+\frac18(E_{00}+E_{01}+E_{10}-E_{11}).
\]

Our resource has S=14/5, hence

\[
\boxed{p_Q=17/20=0.85.}
\]

For a deterministic noncommunicating classical strategy, the four desired equations are

\[
a_0\oplus b_0=0,\quad a_0\oplus b_1=0,\quad
a_1\oplus b_0=0,\quad a_1\oplus b_1=1.
\]

XOR all four: the left side is 0 and the right side is 1. They cannot all hold. At most three of the four equally likely inputs succeed; mixtures of such strategies cannot exceed that bound. Thus

\[
\boxed{p_{\mathrm{local\ classical}}\leq3/4.}
\]

The ideal quantum advantage is **1/10**, ten percentage points. This particular rational strategy is slightly below the optimal CHSH quantum value; maximizing a familiar bound is not the new target. The standard CHSH game and classical comparison are given in [P3].

These are probabilities across the stated ensemble. They do not imply exactly seventeen successes in every twenty attempts, and one rescue does not constitute an empirical Bell violation.

### 5.3 Robustness of the prescribed procedure

Let $\alpha$ be the actual probability of authenticated early receipt by Bob, with the same independent uniform inputs and shared preparation in either branch. Bob sees the flag. The crew sees $x$ and always measures. The original exact schedule has $\alpha=0$. Across all initiated trials the best classical score is $(3+\alpha)/4$ and the prescribed quantum score at visibility $v$ is $1/2+7v(1-\alpha)/20$. Its advantage requires $7v(1-\alpha)>5(1+\alpha)$, with a tie at $19/24$ for $v=1,\alpha=1/6$. If the flag is drawn from $x$ alone with fresh randomness independent of $y$ and the shared resources, the early rates $1/4$ at $x=0$ and $3/4$ at $x=1$ give classical and fixed ideal scores $15/16$ and $53/80$.

Under a different advance agreement Bob can use the crew’s same basis when early and XOR his outcome with $xy$. The ideal amended score is $17/20+3\alpha/20$, with an advantage $(1-\alpha)/10$. The canonical agreement retains the crew’s reason to switch policies. Actual $\alpha$, subjective $\kappa_x$ and local randomization have different roles. [Proof and trial terms](../derivations/README.md#early-arrival-and-visibility-under-the-prescribed-agreement)

## 6. The reasoning error has a calculable consequence

In the actual GR schedule, Bob takes Q. If the crew incorrectly expects the communicating branch, it sets a=0. Bob's quantum marginal is uniform, so

\[
P(a\oplus b=xy\mid x,\ \text{crew uses constant zero},\ \text{Bob takes Q})=1/2.
\]

This value also holds if the crew discards its measurement outcome and always sends zero. When both wings use Q and the crew actually measures $a=0$, the conditional success is $4/5$ for $x=0$ and $9/10$ for $x=1$.

| Complete situation | Ideal task success |
| --- | ---: |
| Actual GR; correctly coordinated T06 procedure | 17/20 |
| Actual GR; best noncommunicating classical strategy | At most 3/4 |
| Actual GR; crew assumes communication, sets a=0; Bob takes Q | 1/2 |
| Declared flat counterfactual; both use the communicating branch | 1 |

Two different improvements appear here. The quantum resource provides 3/4→17/20. Correcting the specified mismatch provides 1/2→17/20. Combining those comparisons would misstate what the theorem proves.

### 6.1 What uncertainty warrants after the cue has been seen

Let κ_x be the crew's credence, after the cue and its other evidence, that Bob has received x by his cutoff. This is an epistemic quantity, not an extra force or a measure of how uncertainty feels.

For this decision calculation, each contemplated branch preserves the declared quantum state and Bob's unbiased quantum marginal; y remains uniform conditional on the evidence, x, **and the contemplated branch**. The branch does not select favorable preparations or outcomes and is independent of the crew's choice or intervention. The crew chooses before looking at the relevant quantum outcome. Success and failure have the same values across the compared procedures, and omitted costs are held equal.

The conditional quantum success values are

\[
p(Q,Q\mid x=0)=4/5,\qquad p(Q,Q\mid x=1)=9/10.
\]

Either mismatch gives 1/2; coordinated communication gives 1. Consequently,

\[
\begin{aligned}
p_C(x)&=(1+\kappa_x)/2,\\
p_Q(0)&=4/5-3\kappa_0/10,\\
p_Q(1)&=9/10-2\kappa_1/5.
\end{aligned}
\]

The warranted choice, for this objective and protocol, is

\[
\boxed{x=0:\ Q\succ C\ \Longleftrightarrow\ \kappa_0<3/8},
\qquad
\boxed{x=1:\ Q\succ C\ \Longleftrightarrow\ \kappa_1<4/9}.
\]

At credence 0.4, for example, x=0 favors the constant action while x=1 favors the quantum measurement. **The recognized distinction and uncertainty about another person's information jointly affect what action the stated reasons support.**

With accepted ideal GR terms, κ₀=κ₁=0 and Q is favored for both inputs. An incorrect credence changes the crew's expectation; it does not change the actual geometry or Bob's reception.

Averaging before x is known gives a different threshold, 7/17, for choosing between two whole input-independent policies. Using that averaged threshold after the crew already knows x would discard relevant information. This is a substantive check on the reasoning model.

### 6.2 Optimality within the fixed quantum decision problem

The conditional thresholds are stronger than an arbitrary comparison between two named buttons. Under the fixed Φ⁺ resource and Bob protocol, they optimize over every binary measurement on the crew's qubit.

Write its binary observable as

\[
M=m_0 I+\boldsymbol m\cdot\boldsymbol\sigma,
\qquad |m_0|+\|\boldsymbol m\|\leq1.
\]

The constraint is equivalent to both eigenvalues lying in [−1,1], as required for a binary POVM. Put r₀=3/5, r₁=4/5; the relevant component is m_z for x=0 and m_x for x=1. Direct substitution gives

\[
p_x(M)=\frac12+\frac12\left[
\kappa_xm_0+(1-\kappa_x)r_xm_{\mathrm{axis}}
\right].
\]

Therefore

\[
\max_M p_x(M)=\frac12+\frac12
\max\{\kappa_x,(1-\kappa_x)r_x\}.
\]

The maximum is attained by M=I, the constant-zero action, or by the appropriate Z/X measurement. Their transition occurs at κ_x=r_x/(1+r_x), giving 3/8 and 4/9. This is optimality for the declared single-resource, fixed-Bob problem; changing the rescue objective, available information, or shared resources changes the optimization.

The calculation supplies a reason relative to an endorsed objective. It does not prove that participants must accept that objective, that the mission is legitimate, or that fear disappears when a policy is optimal.

### 6.3 Local warrant and a guarantee without a branch prior

The crew has its cue and clock readings, the calibration material it actually retained, B’s objection and its part in the prior agreement. The claimed fresh source, worldlines, propagation to Bob, Bob’s clock zero and faithful execution of the contingency require grounds. The exact terms imply late receipt. If only Bob’s stable normalized display is relaxed to $s-\delta$, $\delta\in\{0,1\}$, the same original local evidence supports either cutoff, 300.5 or 301.5. Bob respectively measures or communicates. Neither possibility carries a probability from the evidence alone.

An authenticated pulse from that same clock at display $-102$ reaches L at 98.695657 or 99.695657, before the fresh cue. Retaining which side of the local $99N_LT_0$ mark it falls on distinguishes the two offsets. One retained bit is sufficient and minimal on those calibration and propagation terms. Without it, after observing $x=0$ commit zero with probability $3/8$, otherwise measure $Z$, guaranteeing $11/16$ in either model. For $x=1$ the mixture is $4/9$ zero and otherwise $X$, guaranteeing $13/18$. The binary-measurement bound in §6.2 proves sharpness. Before observing a uniform cue against one common offset, the separate optimum is $23/32$. [Report-descent application and minimax proof](../derivations/README.md#which-branch-can-the-crew-justify-locally)

## 7. Presentation, color, calibration, and information loss

### 7.1 Color belongs to a situated encounter

The source may encode x=0 and x=1 using narrow optical packets centered at 530 nm and 650 nm. These are physical code specifications. They do not identify a spectrum with felt greenness or redness, or assume that A and B have identical experiences.

For the static channel,

\[
\nu_L/\nu_C=N_C/N_L,
\qquad
\lambda_L/\lambda_C=N_L/N_C=\sqrt{199/198}.
\]

The received centers are approximately 531.337 nm and 651.639 nm. They remain well separated. This design does not claim that gravitational transport swaps red and green or makes these two codes indistinguishable. [P1]

The activity can include seeing the indication, attending to its difference, recognizing a code, questioning an interpretation, and proposing an action. An adjectival description such as “red” records a distinction within that activity. **Adverbial priority is the hypothesis being investigated**, not a theorem already extracted from the wavelength formula.

In the [ship’s reserve experiment](README.md), A and B retain the same color name through a maintenance correction. The code, the arrival of the correction and the energy ledger determine what the name can warrant at commitment.

### 7.2 The calibration condition

Let e encode the source bit, T_g transport its signal under the specified geometry, and d represent the interpretation actually used to select the local measurement. The implemented setting map is

\[
h=d\circ T_g\circ e.
\]

Preserving the task distinction means

\[
\boxed{d\circ T_g\circ e=\operatorname{id}_{\{0,1\}}.}
\]

This equation constrains an operational interpretation; it is not a definition of the whole activity of understanding. A and B can agree on an incorrect h. Agreement alone does not prove calibration.

For the fixed T06 observables and original scoring predicate,

\[
p_h=\frac12+\frac{
E_{h(0),0}+E_{h(0),1}+E_{h(1),0}-E_{h(1),1}}8.
\]

| Implemented map h(0),h(1) | Success |
| --- | ---: |
| (0,1): preserved distinction | 17/20 |
| (1,0): reversed use of settings | 1/2 |
| (0,0): both treated as zero | 13/20 |
| (1,1): both treated as one | 7/10 |

These are fixed-procedure controls, not universal optimized bounds for all possible corrections. A known reversal is invertible. A consistent renaming of the input labels, settings, and scoring predicate changes no probability.

### 7.3 A genuine obstruction when the distinction has been discarded

Within the actual noncommunicating branch, suppose the crew's entire causal access to fresh x factors through a constant retained report. The shared preparation is independent of x, Bob has only y and that preparation, and there is no other x-channel affecting either action. Then the effective behavior cannot depend on x:

\[
P(a,b\mid x,y)=P(a,b\mid y).
\]

Thus E₀₀=E₁₀ and E₀₁=E₁₁, so

\[
S=2E_{00}\leq2,\qquad p_W\leq3/4.
\]

This holds even with a quantum shared resource. It is a general information-loss statement; the 13/20 and 7/10 entries above are specific performances below that ceiling.

Later calibration cannot reconstruct x from a retained bit that is identical for both source conditions. Retain a distinguishing spectrum, calibrate before coarse classification, or obtain new evidence. This is an application of the existing report-descent criterion, not a fresh derivation of experiencing.

For a projection π:H→R and a target f:H→Y, a decoder on π(H) exists with f=f̄∘π exactly when f is constant on every fiber of π. That criterion identifies what an available report can support. It does not establish what a person's experience consists of.

### 7.4 An explicit interpretation-error budget

Let ε₀=P(u=1|x=0) and ε₁=P(u=0|x=1). Classical preprocessing draws the implemented setting from the cue before measurement. Given $x$ it uses neither Bob’s input nor the preparation. Conditional on the actual settings, the apparatus samples the Born law:
$$
P(u,a,b\mid x,y)=P(u\mid x)\,P_{\rm Born}(a,b\mid u,y).
$$
The fixed T06 procedure satisfies

\[
p=\frac{17-3\epsilon_0-4\epsilon_1}{20}.
\]

Its advantage over 3/4 persists exactly when 3ε₀+4ε₁<2. For symmetric errors, ε<2/7. These parameters describe the implemented interpretation channel; they are not units of presence or measurements of qualia.

## 8. Human life and institutional commitments have a physical place

At t=302 T₀, an interlock at Bob's station can have received x and the crew's fixed a, while already holding y and b. It can evaluate W using entirely ordinary causal processes. Rescue authorization, resource release, and their later effects occur from there through causal channels.

The mission must provide enough reserves for these later effects. “Rescue” names the stipulated successful mission consequence, conditional on the remaining apparatus and survival premises. The parity predicate is not a claim that nature generally makes survival a CHSH game.

The institutions in this small encounter are concrete: who authenticated the source, who agreed to the code, who set the deadline, who can revise an instruction, and whether a participant endorsed the risk. Those facts affect whether a received presentation warrants an action. A camera does not settle all of them.

If rescue and failure have values U_R>U_F and other costs are equal, the ideal quantum improvement over the local classical optimum supplies

\[
\Delta\mathbb E[U]=\frac1{10}(U_R-U_F).
\]

That expresses a consequential reason available to the people. It does not exhaust responsibility, consent, loyalty, dread, or the meaning of living through the decision.

Refusal is a possible human act. Once a trial has started, its physical and statistical treatment must be declared. Removing refusals or missed detections from the denominator and retaining 17/20 would change the experiment. A theory of the human activity must be able to describe refusal without erasing its occurrence or laundering it into successful compliance.

## 9. What the film contains, and what it does not undo

C is deeper than L, preserving the direction of the original reunion story. In a stationary channel, equal coordinate separations between source events produce equal coordinate separations between their received images, shifted by the constant propagation delay. Therefore

\[
\frac{\Delta\tau_C}{\Delta\tau_L}=\frac{N_C}{N_L}
=\sqrt{198/199}=0.997484272744\ldots.
\]

The crew lives **3010.595423 seconds** during the chosen episode. C's received recording spans **3003.021586 seconds** on C's clock. With adequate reception and sampling, it records the visible deliberation running correspondingly faster. The shorter recording does not subtract seconds from the crew's local life.

The recording is not the earlier occurrence. Playing it is another event. A fine recording can preserve much more information than a tally, but the statement that it captures the felt character of the original deciding requires a justified interpretation, not just more frames.

### Preserve the original forty-year/two-hour case

The present benchmark uses a modest ratio to supply a complete supported-station schedule. The original extreme case remains a separate parameter regime:

\[
R=\frac{40\times365.25\times24\ \mathrm{h}}{2\ \mathrm{h}}=175{,}320.
\]

For the corresponding stationary emission window, one frame per source minute requires

\[
f_C=R/60=2922\ \mathrm{frames/s}
\]

at the receiver, with 21,038,400 frames over the two receiver hours. Frame rate, exposure duration, image resolution, photon flux, and source-window arrival offset are separate requirements. Sampling each minute is not a complete record of everything occurring between samples.

The frequency shift also scales by R for light falling from the faster clock to the slower one. An ordinary visible-light camera is not automatically an adequate detector in that extreme regime. None of those qualifications licenses saying the person's forty years “did not really happen.”

The alternative forty-hours/two-hours version has ratio 20. It must not be substituted silently for the forty-year case.

### A useful answer to “can D₁ become almost trivial?”

For the supported static Schwarzschild family,

\[
d\ell=dr/N,\qquad
\frac{d\ln N}{d\ell}=\frac{a(\ell)}{c^2}.
\]

Hence for an outer/inner stationary clock-rate ratio R,

\[
\ln R=\int_{\ell_{\rm in}}^{\ell_{\rm out}}
\frac{a(\ell)}{c^2}\,d\ell.
\]

If supporting proper acceleration is bounded by a_* throughout that radial segment,

\[
\boxed{D_1^{\mathrm{proper}}\geq c^2\ln R/a_*.}
\]

Schwarzschild hovering acceleration decreases outward, so a bound on the inner station suffices. At R=175,320 and the chosen design bound a_*=10 m/s²,

\[
D_1^{\mathrm{proper}}\geq1.08519009\times10^{17}\ \mathrm m
\approx11.47\ \text{light years}.
\]

This is a necessary, generally non-sharp bound in the stated static family, not a sufficient construction or a universal minimum for moving or orbiting observers. It concerns stationary dwell rates, not automatically travel-inclusive reunion totals. It shows why extreme clock ratios, gentle static support, and a tiny proper gap cannot all be demanded together under these terms.

## 10. The combined conditional result

**Living-decision proposition.** Under the declared geometry, independent-input, quantum-apparatus, commitment, and consequence terms:

1. The full current-input-to-commitment intervals are causally isolated between the two Bell wings, despite the source trying to transmit x outward.
2. The participants have nonzero human deliberation intervals: about fifty minutes for the local pair and one hundred seconds for Bob.
3. Correct calibration preserves the local task distinction through optical transport and interpretation.
4. The prescribed quantum procedure attains 17/20; noncommunicating local classical strategies attain at most 3/4.
5. The specified wrong prediction about Bob's information yields a mismatched procedure with success 1/2.
6. Conditional on the stated epistemic model and fixed resource, the recognized cue and credence about Bob's information determine an optimal local binary measurement through the thresholds 3/8 and 4/9.
7. The committed actions can acquire their stipulated human consequence in a common causal future, with no instantaneous remote referee.
8. The camera records a transformed, delayed presentation of the episode. Its duration does not replace the participants' proper duration or establish an identity between a report and experiencing.

**Proof.** Items 1–2 follow from the integrated null propagation, clock calibration, and strict inequalities in §3. Item 3 is the operational commuting condition instantiated by the calibrated source channel in §7. Items 4–5 follow from the explicit state, observables, classical parity contradiction, and unbiased marginals in §§5–6. Item 6 follows from the binary-observable optimization in §6.2. Item 7 follows from the commitment events and arrival times at the specified interlock. Item 8 follows from stationary propagation and the source/receiver lapse ratio. No step identifies those operational quantities with felt experience. ∎

This is a composition of established mathematical structures and a new explicit application to our encounter. It should not be advertised as a novel fundamental law or as proof that every human decision requires curvature and entanglement.

## 11. The remaining experiential derivation, located precisely

The target is now a particular transition in a particular life:

> A comes to apprehend why Bob cannot yet know x; A revises an expectation, remains afraid, endorses or contests the objective, and acts with B.

The calibration and decision equations constrain what changes when A acts on different reasons. They do not yet explain the occurring character of apprehending, fearing, recognizing, or deciding.

Under the human terms of this encounter, A’s uptake of B’s timing reason changes the forecast on which she acts. The decision theorem establishes the consequences of that revised forecast. The causal attribution to A’s apprehension is an episode-specific term. The same tested distribution is available to controllers operating the apparatus under the same local information restrictions. Their experiential status remains open.

### Which forecast does A retract?

This is one specified exchange on a green ($x=0$) trial. A and B have their authenticated source receipt, the agreed route and rate calibration, and the pretrial pulse from Bob’s stable cutoff clock. It arrived before their local 99 mark. The actual cutoff is 300.5 and their latch is 101, in units of $T_0$.

**A:** “Green. I was going to authorize zero. I expected Bob to have C’s bit by his cutoff.”

**B:** “Our signed calibration pulse arrived before the 99 mark. Here are the source time, our latch time and the two flight times. Compare both packets with the actual cutoff. Then suppose Bob’s cutoff were $301.5T_0$. Which forecast would you change, and on what ground?”

**A:** “C sent the bit at zero. It reaches Bob at $301.393842T_0$. Our command can leave only when we latch it at 101. Its flight takes $200.695657T_0$, so it reaches him at $301.695657T_0$. At 300.5 he lacks both. I withdraw my original prediction that he already has C’s bit. At your later cutoff I would retract ‘he still lacks C’s bit’ and keep ‘he still lacks our latched command.’ The packets leave different places at different times.”

**B:** “We still have the actual cutoff. Do you endorse authorizing the agreed measurement with me?”

**A:** “Yes. I endorse it. I’m still afraid the interlock will reject what we send. For this green cue, let’s set $Z$ and authorize the bit we actually get.”

**B:** “I agree.” They set the one crew instrument, measure once, and latch its result at 101.

| Cutoff being considered | Source packet $x$ | Packet carrying the latched $a$ |
| --- | --- | --- |
| Actual $300.5T_0$ | In transit | In transit |
| Hypothetical $301.5T_0$ | Arrived | In transit |

**Mathematical consequences (PROVED UNDER TERMS).** The two arrival times force the table. The actual late branch favors measuring for either cue when its terms are warranted. For either locally observed $a$, the ideal late T06 rows give $P(\mathrm{reject}\mid x=0,a)=1/5$ and $P(\mathrm{reject}\mid x=1,a)=1/10$. At each fixed $a$ the failure weights over the two equiprobable $y$ rows are 4 and 2, respectively, out of 20 units with that $a$. The danger A names in this exchange remains possible after the command is fixed.

**Human terms (ASSUMED).** In this encounter A takes B’s reason as her ground, endorses their act, and fears rejection. She and B share one Bell wing. The same arrival comparison is compatible with A contesting their objective or fearing B’s committing them against her wishes. A successful interlock would leave that objection outstanding.

**Explanatory bridge (OPEN).** At cue zero, one controller can lower its $2/5$ estimate on receiving B’s correction and another at a preset tick. If delivery coincides with the tick both revise and choose $Z$. Withhold the correction and the first retains $2/5$ and sends zero, while the second still measures. Likewise, copying the answer about the source into both packet forecasts gets Bob’s branch right at both cutoffs and fails the last cell. Selective retraction tests which distinction A’s answer tracks. Her experiencing and endorsement are terms of this exchange. Explaining how apprehending B’s particular reason moved *this person’s* forecast, and how she lives through fearing and endorsing the act, remains owed. The test carries no conclusion about experiencing in a controller.

A candidate calculus should satisfy five requirements here:

| Requirement | What a proposed bridge must earn |
| --- | --- |
| Occurrence | Distinguish the current attending or apprehending from a stored description, later reading, or copied report. |
| Situated content | Explain how the color distinction, source interpretation, and understanding of Bob's possible knowledge belong to the activity. Avoid equating all three with a wavelength label. |
| Reason-sensitive transition | Constrain how new calibration evidence, a changed deadline, a rejected source, or a changed objective alters subsequent activity. |
| Intersubjectivity | Describe A and B attending and correcting together without inferring identical experience from agreement or granting C a privileged viewpoint. |
| Felt character | State what the theory says about being afraid, seeing, hesitating, or deciding, and why that follows from its principles rather than from a field already labeled “presence.” |

These requirements permit a future physical, process-based, relational, or other justified bridge. They presuppose neither reduction nor irreducibility. Adding arbitrary phenomenal labels to formally identical records would show only that those labels are unconstrained by that signature; it would not prove that real physical duplicates have different experiences.

The appropriate tests change meaningful conditions: move a cutoff across the light-arrival boundary; change the code consistently; reveal a source-authentication failure; retain or discard distinguishing evidence; contest the rescue objective; distinguish a fear that persists after understanding from failure to understand. These probe the proposed account of reasoning. They are not a questionnaire that grants someone permission to be experiencing.

## 12. Boundaries that keep this derivation finite

- **GR and QM are both operationally present.** The specified metric changes information availability; the quantum state changes attainable coordination. The gravitational field itself is not quantized here.
- **The horizon is not essential to this result.** The same exterior calculation applies outside a suitable spherical source. Hawking radiation, entropy bounds, and evaporation would add different physical obligations and do not enter this proof.
- **The people's histories have a spacetime representation.** Their bodies trace worldtubes; chosen three-dimensional sections describe spatial configurations. That representational fact does not settle the metaphysical status of spacetime or identify the represented lives with a coordinate diagram.
- **All-channel loss and robustness remain explicit.** The exact result uses ideal qubits and implementation. A realistic experiment needs its actual detection, memory, timing, and refusal model; no generic efficiency number is silently substituted.
- **One Bell orientation suffices for this witness.** S=14/5 excludes the relevant local classical class. We do not need to solve every local-polytope completeness or real-valued reconstruction problem to establish this particular advantage.

## 13. Relationship to the existing work

The original standalone pass independently checked the finite matrices and arithmetic and supplied paper derivations. Its claims about repository verification came from the next-ten consolidation. The current integration reuses the repository’s existing Bell and report-descent results and distinguishes them from the new finite checks.

| Existing material | Use here |
| --- | --- |
| T06 / TsirelsonOperatorSOS rational realization | Reuse the state, observables, table, and exact Bell score. |
| ChshRepairFloor and Bell comparison work | Reuse the local bound and relevant comparison witness; no new completeness campaign is required. |
| G01, T09, ClockComparison | Reuse metric and causal-envelope methods; the present schedule adds full human decision intervals. |
| ReportDescent, SequentialRetention, SideRecordMinimum | Apply existing criteria to discarded distinctions; do not rename them a proof of experience. |
| OccurrenceLadder and the prior T01–T04 discussion | Keep source occurrence, transmission, later reading, calibration, and quantum-clock extensions distinct. |
| OWE-11003 | The present clock calibration is scoped to the declared Schwarzschild model; it does not close every physical-calibration obligation. |
| OWE-11004 | The experiential bridge is concentrated on apprehending, revising, co-deciding, and living through this exact episode. It remains open. |

The [encounter consumer](../lean4/LivingDecision.lean) connects the existing quantum table and finite timing certificates to the conditional decision rule. The [claim ledger](../paper_claim_ledger.md) records the evidence and scope for the integrated results.

## 14. Evidence and verification

**November 19, 2026 standalone checks.** The original run checked the exact 4×4 density matrix, binary observables, all sixteen outcome probabilities, normalization, unbiased marginals, S=14/5, the 17/20 payoff, all sixteen deterministic local classical strategies, four interpretation maps, mismatched-branch payoffs, conditional decision thresholds, and a rational grid for the setting-error identity. The GR values were evaluated with 60-digit decimal arithmetic; the decisive event inequalities also have the rational analytic certificates shown in §3.4 and §4.2.

The full binary-POVM optimization, all-path causal argument, report-descent implication, and static-support distance bound are paper proofs in this document. Finite arithmetic checks do not independently establish the empirical metric, the engineered survival rule, or experiencing.

Appendix A preserves the original arithmetic checker and Appendix B its reported output.

**Integration evidence.** The [integration audit replay](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/living_decision_audit_receipt.json) records 36 existing Lean declarations, both compiled T06 tables and 18 Rust tests. New exact checks include the two clock offsets and calibration bit, packet retractions, cue-conditional minimax and rejection risk, the pre-cue comparison, 256 flagged classical policies, 25 rational visibility/arrival cases, the correlated flag and amended protocol, and the conservative acceleration margin. The three-platform numeric fit is floating-point. Its existence proof, the common-boost acceleration lemma and full measurement-class minimax are paper deductions. The A–B exchange specifies human terms and leaves the explanatory bridge open. [Integrated derivation and evidence](../derivations/README.md#verification-and-provenance)

The [module replay](lamp_module_replay.json) repeats the 36 declaration checks and both compiled table checks on the PascalCase sources. It records 25 Rust tests, including the seven lamp controls.

### Primary references

- **[P1]** David Tong, *General Relativity*, §1, “Geodesics in Spacetime,” including gravitational clock rates and frequency shifts: https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S1.html
- **[P2]** David Tong, *General Relativity*, §6, “Black Holes,” including the Schwarzschild exterior and radial null/tortoise-coordinate construction: https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S6.html
- **[P3]** Richard Cleve, Peter Høyer, Ben Toner, John Watrous, *Consequences and Limits of Nonlocal Strategies*, §3.1: https://cs.uwaterloo.ca/~watrous/Papers/NonlocalGames.pdf
- **[P4]** Nicolas Brunner et al., *Bell nonlocality*, including the local, quantum, and no-signalling sets: https://arxiv.org/html/1303.2849v3

### Project sources used

- The visible conversation, including Jeremy's adverbial-priority hypothesis and the local pair/camera/distant-Bob encounter.
- `next_ten_consolidated.md`, the previously delivered consolidation, especially its T06 summary and encounter specification. Its repository claims remain attributed to their reported source status.
- `CODEX_HANDOFF_revised_encounter.md`, the earlier handoff; this document supplies a specific derivation rather than another work-order pack.

The physical benchmark, conditional policy analysis, and proofs above are the present synthesis. They do not claim that the same statements have already been merged into Omega.

## Appendix A. Reproducible independent checker

Copy the following block into a Python 3.11+ file and run it. It uses only the standard library. It prints the exact rational results and high-precision geometry values. The source is included here to keep this derivation in one document.

```python
"""Independent encounter checks. Standard library only; no repo/Lean/Rust claim.

Exact Fraction arithmetic checks the quantum state, probabilities and finite laws.
Decimal at 60 digits evaluates GR quantities; the decisive timing inequalities
also have rational analytic certificates below, not just decimal comparisons.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from itertools import product
import json

getcontext().prec = 60


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def scale(a, c):
    return [[c * v for v in row] for row in a]


def add(a, b):
    return [[x + y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def kron(a, b):
    return [[x * y for x in ar for y in br] for ar in a for br in b]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


I = eye(2)
Z = [[F(1), F(0)], [F(0), F(-1)]]
X = [[F(0), F(1)], [F(1), F(0)]]
A = [Z, X]
B = [scale(add(scale(Z, 3), scale(X, 4)), F(1, 5)),
     scale(add(scale(Z, 3), scale(X, -4)), F(1, 5))]
rho = [[F(0) for _ in range(4)] for _ in range(4)]
for i, j in product((0, 3), repeat=2):
    rho[i][j] = F(1, 2)
assert trace(rho) == 1 and mul(rho, rho) == rho
for o in A + B:
    assert mul(o, o) == I


def projector(o, outcome):
    return scale(add(I, scale(o, (-1) ** outcome)), F(1, 2))


P = {}
for x, y, a, b in product(range(2), repeat=4):
    P[x, y, a, b] = trace(mul(rho, kron(projector(A[x], a),
                                            projector(B[y], b))))
    assert P[x, y, a, b] >= 0
for x, y in product(range(2), repeat=2):
    assert sum(P[x, y, a, b] for a, b in product(range(2), repeat=2)) == 1
    for a in range(2):
        assert sum(P[x, y, a, b] for b in range(2)) == F(1, 2)
    for b in range(2):
        assert sum(P[x, y, a, b] for a in range(2)) == F(1, 2)
E = [[sum((-1) ** (a + b) * P[x, y, a, b]
           for a, b in product(range(2), repeat=2))
      for y in range(2)] for x in range(2)]
assert E == [[F(3, 5), F(3, 5)], [F(4, 5), F(-4, 5)]]
S = E[0][0] + E[0][1] + E[1][0] - E[1][1]
assert S == F(14, 5)


def payoff(mapping):
    return sum(P[mapping[x], y, a, b]
               for x, y, a, b in product(range(2), repeat=4)
               if a ^ b == x * y) / 4


map_values = {str(m): payoff(m) for m in product(range(2), repeat=2)}
assert map_values == {'(0, 0)': F(13, 20), '(0, 1)': F(17, 20),
                      '(1, 0)': F(1, 2), '(1, 1)': F(7, 10)}
classical_values = [F(sum((a[x] ^ b[y]) == x * y
                           for x, y in product(range(2), repeat=2)), 4)
                    for a in product(range(2), repeat=2)
                    for b in product(range(2), repeat=2)]
assert max(classical_values) == F(3, 4)
conditional_q = [sum(P[x, y, a, b]
                     for y, a, b in product(range(2), repeat=3)
                     if a ^ b == x * y) / 2 for x in range(2)]
assert conditional_q == [F(4, 5), F(9, 10)]
thresholds = [1 - F(1, 2) / v for v in conditional_q]
assert thresholds == [F(3, 8), F(4, 9)]
assert 1 - F(1, 2) / F(17, 20) == F(7, 17)

# Setting-error formula, checked on a nontrivial rational grid.
for e0, e1 in product([F(0), F(1, 7), F(2, 5), F(1)], repeat=2):
    observed = F(0)
    for x, y, u, a, b in product(range(2), repeat=5):
        err = (e0, e1)[x]
        weight = (1 - err) if u == x else err
        if a ^ b == x * y:
            observed += weight * P[u, y, a, b] / 4
    assert observed == (17 - 3 * e0 - 4 * e1) / 20

# Mismatched branch: either party's quantum marginal is unbiased.
for x in range(2):
    p_cq = sum(sum(P[0, y, a, x * y] for a in range(2))
               for y in range(2)) / 2
    p_qc = sum(sum(P[x, y, 0, b] for b in range(2))
               for y in range(2)) / 2
    assert p_cq == p_qc == F(1, 2)

# All classical single-setting strategies; general quantum bound is in the paper.
single_setting = [F(sum((a ^ b[y]) == x * y
                        for x, y in product(range(2), repeat=2)), 4)
                  for a in range(2) for b in product(range(2), repeat=2)]
assert max(single_setting) == F(3, 4)

# Analytic certificates: ln(v/u) <= (v-u)(1/u+1/v)/2 for 1/t convex;
# ln(v/u) >= (v-u)/v. These imply the required strict event order.
ln_cl_upper = F(100, 2) * (F(1, 99) + F(1, 199))
ln_cb_lower = F(300, 399)
assert ln_cl_upper == F(14900, 19701) < 1
assert ln_cb_lower > F(51, 100)
# Squared comparisons certify the proper-deadline-preserving flat order.
assert F(199, 200) * 101 ** 2 > 100 ** 2
assert F(399, 400) * F(601, 2) ** 2 > 300 ** 2

c = D(299792458)
T0 = D(10000)
rs = c * T0
N = {name: (1 - D(1) / alpha).sqrt()
     for name, alpha in [('C', D(100)), ('L', D(200)), ('Bob', D(400))]}


def delay(a, b):
    return D(b - a) + (D(b - 1) / D(a - 1)).ln()


dCL, dLB, dCB = delay(100, 200), delay(200, 400), delay(100, 400)
tol = D('1e-52')
assert abs(dCL + dLB - dCB) < tol
assert dCL < 101 < D('300.5') < D('300.51') < dCB
assert D('300.51') - dCL < dLB
assert N['L'] * 101 > 100
assert N['Bob'] * D('300.5') > 300
assert 101 + dLB < 302
tauL = N['L'] * (101 - dCL) * T0
tauC = N['C'] * (101 - dCL) * T0
tauBob = N['Bob'] * D('0.01') * T0
wave_factor = N['L'] / N['C']
assert tauC < tauL and wave_factor > 1


def spatial_primitive(alpha):
    u = D(alpha)
    return (u * (u - 1)).sqrt() + (u.sqrt() + (u - 1).sqrt()).ln()


R = D(175320)
amax = D(10)
year_seconds = D('365.25') * 24 * 3600
light_year = c * year_seconds
support_min = c * c * R.ln() / amax
assert D(40) * year_seconds / (2 * 3600) == R


def fmt(x):
    return str(x)


result = {
    'scope': 'Independent finite rational and decimal checks; no Lean/Rust build or repository audit.',
    'status': 'PASS',
    'quantum_exact': {
        'correlators': [[str(x) for x in row] for row in E],
        'probability_rows_00_01_10_11': [
            [str(P[x, y, a, b]) for a, b in product(range(2), repeat=2)]
            for x, y in product(range(2), repeat=2)],
        'S': str(S), 'quantum_payoff': str(payoff((0, 1))),
        'classical_max_over_16': str(max(classical_values)),
        'conditional_quantum_payoffs_x0_x1': list(map(str, conditional_q)),
        'policy_thresholds_after_x': list(map(str, thresholds)),
        'policy_threshold_before_x': '7/17',
        'interpretation_maps': {k: str(v) for k, v in map_values.items()},
        'mismatched_policy_payoff': '1/2',
        'setting_error_formula_grid': 'PASS',
        'all_marginals': '1/2',
    },
    'rational_timing_certificates': {
        'ln_199_over_99_upper': str(ln_cl_upper),
        'ln_399_over_99_lower': str(ln_cb_lower),
        'cb_minus_commit_lower_seconds': str((ln_cb_lower - F(51, 100)) * 10000),
        'squared_flat_deadline_checks': 'PASS',
    },
    'geometry_decimal_60_digits': {
        'rs_metres': fmt(rs), 'lapses': {k: fmt(v) for k, v in N.items()},
        'delays_in_T0': {'CL': fmt(dCL), 'LB': fmt(dLB), 'CB': fmt(dCB)},
        'crew_proper_seconds': fmt(tauL), 'bob_proper_seconds': fmt(tauBob),
        'camera_proper_seconds': fmt(tauC),
        'source_arrival_after_Bob_commit_coordinate_seconds': fmt((dCB - D('300.51')) * T0),
        'source_arrival_after_Bob_commit_proper_seconds': fmt(N['Bob'] * (dCB - D('300.51')) * T0),
        'flat_arrival_before_Bob_cutoff_seconds': fmt((N['Bob'] * D('300.5') - 300) * T0),
        'flat_crew_commit_in_T0': fmt(N['L'] * 101),
        'flat_Bob_cutoff_in_T0': fmt(N['Bob'] * D('300.5')),
        'flat_Bob_commit_in_T0': fmt(N['Bob'] * D('300.51')),
        'camera_first_image_in_T0': fmt(2 * dCL),
        'camera_last_image_in_T0': fmt(101 + dCL),
        'camera_first_forwarded_to_Bob_in_T0': fmt(2 * dCL + dCB),
        'crew_commit_received_Bob_in_T0': fmt(101 + dLB),
        'wavelength_multiplier': fmt(wave_factor),
        'received_nm': {'x0': fmt(530 * wave_factor), 'x1': fmt(650 * wave_factor)},
        'proper_distance_CL_in_rs': fmt(spatial_primitive(200) - spatial_primitive(100)),
        'proper_distance_C_to_horizon_in_rs': fmt(spatial_primitive(100)),
        'accelerations_m_s2': {
            name: fmt(c / (2 * T0 * D(alpha) ** 2 * N[name]))
            for name, alpha in [('C', 100), ('L', 200), ('Bob', 400)]},
        'radial_tides_over_2m_m_s2': {
            name: fmt(D(2) / (D(alpha) ** 3 * T0 ** 2))
            for name, alpha in [('C', 100), ('L', 200), ('Bob', 400)]},
    },
    'original_extreme_case': {
        'rate_ratio': fmt(R), 'one_frame_per_source_minute_receiver_fps': fmt(R / 60),
        'frame_count_40_Julian_years': fmt(40 * year_seconds / 60),
        'static_support_bound_m_at_10_m_s2': fmt(support_min),
        'static_support_bound_light_years': fmt(support_min / light_year),
    },
}
print(json.dumps(result, indent=2))
```

## Appendix B. Selected output of the checker

```json
{
  "status": "PASS",
  "scope": "Independent finite rational and decimal checks; no Lean/Rust build or repository audit.",
  "quantum_exact": {
    "correlators": [
      [
        "3/5",
        "3/5"
      ],
      [
        "4/5",
        "-4/5"
      ]
    ],
    "probability_rows_00_01_10_11": [
      [
        "2/5",
        "1/10",
        "1/10",
        "2/5"
      ],
      [
        "2/5",
        "1/10",
        "1/10",
        "2/5"
      ],
      [
        "9/20",
        "1/20",
        "1/20",
        "9/20"
      ],
      [
        "1/20",
        "9/20",
        "9/20",
        "1/20"
      ]
    ],
    "S": "14/5",
    "quantum_payoff": "17/20",
    "classical_max_over_16": "3/4",
    "conditional_quantum_payoffs_x0_x1": [
      "4/5",
      "9/10"
    ],
    "policy_thresholds_after_x": [
      "3/8",
      "4/9"
    ],
    "policy_threshold_before_x": "7/17",
    "interpretation_maps": {
      "(0, 0)": "13/20",
      "(0, 1)": "17/20",
      "(1, 0)": "1/2",
      "(1, 1)": "7/10"
    },
    "mismatched_policy_payoff": "1/2",
    "setting_error_formula_grid": "PASS",
    "all_marginals": "1/2"
  },
  "rational_timing_certificates": {
    "ln_199_over_99_upper": "14900/19701",
    "ln_399_over_99_lower": "100/133",
    "cb_minus_commit_lower_seconds": "321700/133",
    "squared_flat_deadline_checks": "PASS"
  },
  "selected_geometry": {
    "crew_proper_seconds": "3010.59542309293577197146923108339864765471411621895380146587",
    "bob_proper_seconds": "99.8749217771908945789019116402914359893128805832071826889155",
    "camera_proper_seconds": "3003.02158613062321077224162143307959910437299761534542686316",
    "source_arrival_after_Bob_commit_coordinate_seconds": "8838.41566755273529657191360443378262405266579120823380044000",
    "flat_arrival_before_Bob_cutoff_seconds": "1241.39940458638209600244479075765147885206152537583980191000"
  },
  "original_extreme_case": {
    "rate_ratio": "175320",
    "one_frame_per_source_minute_receiver_fps": "2922",
    "frame_count_40_Julian_years": "21038400.00",
    "static_support_bound_m_at_10_m_s2": "108519009088612166.155601547144485966577915591309842991551753",
    "static_support_bound_light_years": "11.4704683114187885259024758705378123779517846389746082424318"
  }
}
```
