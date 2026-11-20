# The Living Decision — independent audit results

Companion to [The Living Decision](living_decision_derivation_audited_source.md). Section references marked § refer to that derivation. Its SHA-256 at the time of the audits was `e93bf7cb2c160d112af372a53609a0f8c5f9c6ec8de226f6f38624a301e9e799`.

**PROVED UNDER TERMS** marks a deduction. **CHECKED BY EXACT COMPUTATION** marks an executed finite calculation. **ASSUMED** marks terms of the encounter, **REPORTED** marks what a source says was done, and **OPEN** marks what the evidence leaves unresolved.

1. [Reasoning and policy selection](#1-reasoning-and-policy-selection)
2. [Local warrant for the branch prediction](#2-local-warrant-for-the-branch-prediction)
3. [What the gravitational timing record identifies](#3-what-the-gravitational-timing-record-identifies)
4. [Early arrival and quantum visibility](#4-early-arrival-and-quantum-visibility)
5. [Apprehension and continuing fear](#5-apprehension-and-continuing-fear)
6. [Novelty of the three-clock timing result](#6-novelty-of-the-three-clock-timing-result)

## 1. Reasoning and policy selection

**Claim tested.** The operational results in §§6–11 entail that A and B chose the quantum procedure *because they apprehended why Bob could not receive the current input in time*.

### The precise surviving result

The derivation establishes **which measurement the crew has reason to choose**, given its evidence, its estimate of Bob’s information, and its objective. The human vignette supplies the claim that apprehending the timing argument caused the crew to make that choice.

**Physical apparatus and causal structure — PROVED UNDER TERMS.** C broadcasts a fresh bit $x$ as an optical cue. A and B form one Bell wing. They receive the cue, interpret it as $u$, and have local clock, calibration, and source evidence. Correct calibration gives $u=x$. Bob receives his own fresh bit $y$ and checks for an authenticated copy of $x$ at his cutoff. If it has arrived, he commits $b=xy$. Otherwise he measures $B_y=(3Z+(-1)^y4X)/5$ and commits its outcome. The crew can commit zero or measure its qubit and commit the outcome. In the stated Schwarzschild schedule, each wing has only its own fresh input during its decision interval. The crew has about 50 minutes, Bob has about 100 seconds, and $x$ reaches Bob after commitment. A later interlock accepts exactly when $a\oplus b=xy$. Every initiated trial counts, including refusals, losses, missed detections, and timeouts under their declared treatment. [Terms and event schedule](living_decision_derivation_audited_source.md#2-declared-terms)

**Functional reasoning — PROVED UNDER TERMS.** Let $\kappa_x$ be the crew’s credence, after the calibrated cue and local evidence, that Bob has $x$ by his cutoff. Hold fixed the rescue objective, equal omitted costs, the independently prepared $\Phi^+$ pair, and Bob’s protocol. Each contemplated branch preserves the preparation, leaves $y$ conditionally uniform, and is independent of the crew’s choice. The crew chooses before seeing the measurement outcome. Its maximum expected success over **every binary measurement on its qubit** is

$$
\frac12\left[1+\max\{\kappa_x,(1-\kappa_x)r_x\}\right],
\qquad r_0=\frac35,\quad r_1=\frac45.
$$

For $x=0$, measure $Z$ below credence $3/8$. For $x=1$, measure $X$ below $4/9$. Above the respective threshold, commit zero. At equality both choices are optimal. Thus the same credence, $2/5$, warrants different choices after the two cues. This is an application of decision theory and a useful composition of the causal schedule with T06. Its encounter-specific constraint applies equally to controllers operating the apparatus. [Conditional optimization in §6](living_decision_derivation_audited_source.md#61-what-uncertainty-warrants-after-the-cue-has-been-seen)

All eight items of §10 retain their operational content under that substitution. The ideal matched procedure scores $17/20$. Fixing $a=0$ on every trial while Bob measures scores $1/2$. The local classical ceiling is $3/4$. The specified flat comparison permits communication and scores $1$. The calibration and setting-error results, the interlock timing, and the camera’s delay and clock-rate relation also survive. In particular, if the crew’s *only* access to fresh $x$ passes through a constant report, even the shared quantum resource gives at most $3/4$. That establishes a requirement on accessible information. [Information-loss result](living_decision_derivation_audited_source.md#73-a-genuine-obstruction-when-the-distinction-has-been-discarded) · [Combined proposition](living_decision_derivation_audited_source.md#10-the-combined-conditional-result)

**Admitted human circumstances — ASSUMED.** A is afraid, B challenges the arrival estimate, and they deliberate and commit together. Their experiencing is a term of the encounter. **Experiential properties — OPEN.** What it is for A to grasp B’s reason, to see the cue as meaningful, or to remain afraid after understanding is still unexplained. The equations represent the pair’s joint choice at one wing. [The lived scene](living_decision_derivation_audited_source.md#the-lived-scene)

**CHECKED BY EXACT COMPUTATION.** From the four printed T06 rows, I independently recomputed the cue-conditional matched scores $4/5$ and $9/10$, their mean $17/20$, the constant-zero mismatch $1/2$, and both thresholds. The wider checker run is **REPORTED** by the document. [Verification account](living_decision_derivation_audited_source.md#14-evidence-and-verification)

### Wording that exceeds the result

§11 says, “This is progress beyond an unconnected physical ledger beside a human story: the described reasoning selects a physically consequential policy in the same episode.” The word **selects** is warranted by the stipulated story. Reading it as a conclusion of the proof adds a causal inference. [§11](living_decision_derivation_audited_source.md#11-the-remaining-experiential-derivation-located-precisely)

That inference can fail even if the numerical revision itself is recorded. Give two local controllers the same provisional estimate $2/5$, the same cue and timing evidence, and the same optimizer. One changes its estimate to zero upon processing the local timing correction. The other changes it to zero at a preset local clock tick. Deliver the correction at that tick, before measurement. The estimates before and after, the chosen instruments, and the action probabilities agree for every input pair. Bob follows the same local rule and every initiated trial counts. Now withhold only the correction. On $u=0$, the first controller retains $2/5$ and commits zero. The second still measures $Z$. Even after granting optimality and observing the revision, **whether the timing evidence caused the revision** remains undetermined.

### The first additional implication

Establish, in this encounter, that **A’s uptake of B’s timing argument changes the prediction A endorses about Bob’s receipt**, with the cue, clock, apparatus, and objective held fixed. The account needs to identify that uptake in their exchange independently of the estimate or action it is meant to explain. Section 6 already supplies the implication from a revised credence to a warranted measurement. The missing implication runs from the reason A apprehends to the revision she makes.

## 2. Local warrant for the branch prediction

**Claim tested.** At their own commitment event, A and B have grounds to predict that Bob will lack authenticated current $x$ at *his cutoff* and will therefore take the quantum branch $Q$.

### The conditional inference

| Available to A and B, as reported in the vignette | What the mathematical description assumes |
|---|---|
| The displayed red/green cue, their own clock indication at reception, and their local decision interval. | C first generates fresh $x$ at $t=0$, no earlier copy exists, and the calibrated optical channel makes their interpreted bit $u=x$. |
| B’s timing objection and the calibration and clock evidence they inspect. They can also notice that the cue arrived later than the flat model predicts. | The three supported stations have radii $100,200,400\,r_s$, the Schwarzschild propagation model applies along the full route to Bob, and the clocks have the stated rates and offsets. |
| They participated in the advance agreement about what Bob would do in each contingency. At commitment they also have their own setting and action. | Bob’s receiver authenticates the current packet as specified, his installed clock triggers the agreed cutoff, and he implements the corresponding action. His clock reading, arrival flag, fresh $y$, and committed $b$ are remote facts. |

The agreement gives the crew grounds for what Bob undertook to do. Predicting what he will do also requires grounds for which contingency obtains. The text **reports** that A and B inspect evidence and question its provenance. Its contents and precision are unspecified, so whether it supports every premise is **OPEN**. [Lived scene and declared terms](living_decision_derivation_audited_source.md#the-lived-scene) · [Advance agreement](living_decision_derivation_audited_source.md#41-the-contingency-agreed-before-separation)

**PROVED UNDER TERMS.** Write $s=t/T_0$. The earliest causal arrival of current $x$ at Bob is $d=300+\ln(399/99)$. Since

$$
\ln(399/99)\ge 300/399=100/133>0.51,
$$

the packet arrives after both Bob’s cutoff at $s=300.5$ and his commitment at $s=300.51$. Every relay carrying fresh $x$ starts in the causal future of its generation. Hence Bob takes $Q$. A and B can make this valid inference locally if the timing, freshness, and protocol terms are warranted for them. On accepting those exact terms, $\kappa_x=0$ for either cue. [Causal proof](living_decision_derivation_audited_source.md#34-prove-that-current-information-cannot-arrive-in-time)

### One finite uncertainty case and its policy guarantee

Relax **only Bob’s exact clock-zero offset** in §3.1. Let his displayed time, divided by $N_RT_0$, be $s-\delta$, with a stable $\delta\in\{0,1\}$. Give the crew that two-value calibration bound and the nominal program. Hold the other terms fixed, including correct decoding $u=x$ and ideal authentication on arrival. Bob still generates fresh $y$ and checks for $x$ at display value $300.5$, then commits at $300.51$. Only the coordinate times of those clock-triggered events shift. [Clock convention and schedule](living_decision_derivation_audited_source.md#31-metric-clocks-and-station-positions)

| Bob’s offset | Actual cutoff $s$ | Current $x$ at cutoff | Branch |
|---|---:|---|---|
| $\delta=0$ | 300.5 | Absent | $Q$, measure by $y$ |
| $\delta=1$ | 301.5 | Present | $C$, commit $b=xy$ |

The second ordering is strict because $e^{3/2}>1+3/2+(3/2)^2/2+(3/2)^3/6=67/16>399/99$. Bob receives the source packet directly. Even in the later model, the crew’s committed $a$ reaches him after his commitment.

For each fixed $x$, the crew can have the identical optical cue, local timestamps, calibration record, conversation, and agreement in both models. The crew’s local quantum state is also identical. Thus one local report permits two different branch answers. This is the encounter-specific instance of report descent and scoped institutional warrant. Two models are sufficient and necessary to exhibit the ambiguity. [Report descent](../../../lean4/Reasoning/ReportDescent.lean#L129) · [Warrant on a specified model class](../../../atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/lean/WarrantAndDeception.lean#L30)

**The evidence determines the set $\{Q,C\}$.** It supplies no weights for its members. In particular, two possibilities give no warrant for $\kappa_x=1/2$.

**Sharp guarantee without a branch prior.** Keep the observed $x$, Bob’s fixed protocol, conditionally uniform $y$, the calibrated pair, equal costs, and every initiated trial. For a local binary measurement $M=m_0I+\mathbf m\cdot\boldsymbol\sigma$, §6.2 gives success probabilities in the two models

$$
p_C(M)=\tfrac12(1+m_0),\qquad
p_Q(M)=\tfrac12(1+r_xm_{\rm axis}),
$$

where $r_0=3/5$ along $Z$ and $r_1=4/5$ along $X$. A guarantee of $(1+z)/2$ in both models requires $m_0\ge z$ and $m_{\rm axis}\ge z/r_x$. The binary-measurement constraint $|m_0|+\|\mathbf m\|\le1$ therefore gives $z\le r_x/(1+r_x)$. The following policies attain equality. [Binary-measurement calculation](living_decision_derivation_audited_source.md#62-optimality-within-the-fixed-quantum-decision-problem)

| Known cue | Crew’s policy | Success in **each** model |
|---|---|---:|
| $x=0$ | Commit zero with probability $3/8$, otherwise measure $Z$ and commit its bit | **$11/16$** |
| $x=1$ | Commit zero with probability $4/9$, otherwise measure $X$ and commit its bit | **$13/18$** |

Those mixing probabilities are choices the crew implements. **CHECKED BY EXACT COMPUTATION.** I checked the rational timing comparisons and both branch payoffs of each policy using the document’s four T06 probability rows. The inequality above proves optimality over all permitted binary measurements.

### The smallest repair

For the branch question, the sharp timing boundary is

$$
\delta_* = d-300.5=\ln(399/99)-\tfrac12 \approx 0.893842.
$$

A warranted upper bound strictly below $\delta_*$ suffices to predict $Q$. To identify **either** branch across the two chosen models, the smallest additional receipt has **two distinguishable values**, measured by what the crew must retain from calibration.

One causal implementation uses a pretrial pulse. Have Bob’s same stable clock emit an authenticated calibration pulse when its normalized display reads $-102$. It reaches L at $s=98+\delta+\ln(399/199)$. Since $0<\ln(399/199)<1$, both arrivals precede the crew’s commitment at $101$. The crew retains one bit recording whether the pulse arrived before its own $s=99$ tick. An early pulse identifies $Q$, a later pulse identifies $C$. The receipt concerns the clock that will trigger Bob’s cutoff and uses no future branch message. One retained value would leave the original two models indistinguishable. [Two-model completion criterion](../../../lean4/MirrorNonIdentification.lean#L153)

## 3. What the gravitational timing record identifies

**Claim tested.** With the quantum apparatus, decision rules, and trial accounting fixed, do the observed message arrivals, clock readings, cue frequencies, camera timing, and task scores identify Schwarzschild curvature?

**Result.** The decision theorem factors through a finite communication and measurement description. A flat-spacetime apparatus can also reproduce **all three interstation light-travel times, every scheduled station-clock reading, and the optical frequency ratios** in this encounter. The comparison uses genuine platform acceleration and ordinary light propagation.

### What enters the decision theorem

| Output of the gravitational model | Role downstream |
|---|---|
| Fresh $x$ reaches the crew before its setting choice. Neither $x$, the crew’s action, nor a forwarded film can reach Bob before commitment. Bob’s fresh $y$ cannot reach the crew. | Bob takes the quantum fallback. Causal exclusion across **all** available paths justifies the noncommunicating classical comparison. |
| The crew has $3010.5954$ proper seconds and Bob has $99.8749$ proper seconds. | These intervals allow the prescribed operations. Once feasibility is granted, neither duration appears in the payoff formula. |
| The 530 and 650 nm source packets arrive at approximately 531.337 and 651.639 nm. | The payoff uses the implemented setting map $h:x\mapsto u$. Correct calibration gives $h(x)=x$. |
| C receives a delayed film spanning $3003.0216$ seconds on C’s clock. | The duration is a separate prediction. For the decision, what matters is that the film supplies Bob no timely information. |
| A future interlock can receive $x,y,a,b$ after both actions are fixed. | It can evaluate the agreed rescue predicate $a\oplus b=xy$. |

**PROVED UNDER TERMS.** Fix the input law, calibrated T06 resource, local policies, objective, and treatment of every initiated trial. In the matched quantum branch the joint action law is exactly $P_{\mathrm{T06}}(a,b\mid h(x),y)$. In the communicating branch Bob uses $b=xy$. Thus the permitted information at each choice, Bob’s arrival flag, the setting map, and feasible commitment and scoring suffice for the ideal game. For §6’s uncertainty calculation, the supplied cue-conditional credence $\kappa_x$ is an additional epistemic input. The same credence gives the same thresholds $3/8$ and $4/9$ in either physical realization. [Event schedule](living_decision_derivation_audited_source.md#33-event-schedule) · [Decision calculation](living_decision_derivation_audited_source.md#61-what-uncertainty-warrants-after-the-cue-has-been-seen)

There are two senses of *finite* here. The ideal score uses discrete access flags and a two-entry setting map. To recover the exact clock and optical observations as well, the five real numbers used at fixed $T_0$ are the three lapse factors $N_C,N_L,N_R$ and the two earliest transit times $d_{CL},d_{LR}$, with $d_{CR}=d_{CL}+d_{LR}$. **CHECKED BY EXACT COMPUTATION.** the printed T06 rows give $68/80=17/20$ for the matched policy and $40/80=1/2$ when the crew commits zero on every trial while Bob measures. [T06 rows](living_decision_derivation_audited_source.md#51-reuse-the-existing-t06-realization)

### A curved/flat pair with zero added signal devices

Take the document’s supported Schwarzschild stations as the curved member. For the flat member, keep the three platforms, clocks, source, camera, qubits, interlock, and programmed proper-clock deadlines. Change the platform positions and trajectories.

Use inertial Minkowski coordinates $(T,X,Y)$ in units $T_0,cT_0,cT_0$. Give each platform the worldline

$$
P_i(s)=\bigl(\rho_i\sinh(ks),\,\rho_i\cosh(ks),\,Y_i\bigr),
\qquad \rho_i=N_i/k .
$$

The Minkowski interval along this trajectory gives **actual elapsed proper time** $d\tau_i=T_0N_i\,ds$. All clocks start at zero on the inertial slice $T=0$. The parameter $s$ labels the flat apparatus schedule. [Uniformly accelerated worldlines in Minkowski space](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S1.html)

The placement matters. Write $s_L=d_{CL}$, $s_R=d_{CR}$, and $Y_C=0$. Send one straight light ray from C in direction $(n,\sqrt{1-n^2})$. It passes L at $s_L$ and R at $s_R$ if

$$
n=f_L(k)=f_R(k),\qquad
f_i(k)=\frac{\cosh(ks_i)-N_C/N_i}{\sinh(ks_i)},\qquad
Y_i=\rho_i\sqrt{1-n^2}\sinh(ks_i).
$$

An exact solution exists. Set $k_i=\log(N_i/N_C)/s_i$. The document’s values give $k_R<k_L$. At $k_L$, $f_L=1>f_R$. Above $k_L$ both functions lie between zero and one, and eventually $f_R>f_L$, since $1-f_i(k)\sim2(N_C/N_i)e^{-ks_i}$ and $s_R>s_L$. Continuity gives the required crossing. Numerically, $k\approx0.0003532410312$ and $n\approx0.08849322$.

For any pair of platforms, the squared Minkowski separation is

$$
\rho_i^2+\rho_j^2+(Y_i-Y_j)^2-2\rho_i\rho_j\cosh(k\Delta s).
$$

Consequently, the light-travel time is the same in both directions and at every emission time. Smaller time separations are spacelike. The constructed ray realizes exactly $d_{CL},d_{LR},d_{CR}$, so no relay can beat the source ray to Bob. Successive wave crests preserve their separation in $s$, giving the physical frequency ratio $\nu_j/\nu_i=N_i/N_j$. This also reproduces the camera’s arrival times and film duration without buffering or playback. I independently evaluated the three flat null delays numerically and recovered $100.698185,\ 200.695657,\ 301.393842$ in units of $T_0$. [Original transit times](living_decision_derivation_audited_source.md#32-derive-the-light-travel-time) · [Camera timing](living_decision_derivation_audited_source.md#9-what-the-film-contains-and-what-it-does-not-undo)

**Cost and scope.** Counting added signal-processing devices for the three existing roles, the minimum is zero and this construction attains it. Relative to the document’s inertial flat control, it requires **three sustained platform accelerations**, the specified transverse placement and beam alignment, and adequate support and quantum calibration under that motion. The equality covers the specified timing, spectral, and decision observations.

### What the decision result identifies

GR does consequential work in the original setup. Holding the station position values and proper-clock programs fixed as §4.2 does, the inertial flat control delivers $x$ **1241.399 seconds before Bob’s cutoff** and permits certain success by communication. The specified Schwarzschild setup delivers $x$ after commitment and makes the quantum fallback appropriate. The accelerated flat apparatus changes the worldlines and reproduces the latter outcome. Thus GR supplies the physical inputs in the original encounter. Once supplied, the task is an ordinary information-constrained coordination game with a quantum resource. Its score and even these clock-transfer observations leave the underlying curvature unidentified. [The document’s fixed-position comparison](living_decision_derivation_audited_source.md#42-a-precisely-defined-flat-comparison)

### One observation that distinguishes this pair

Read an accelerometer aboard L. The supported Schwarzschild station predicts **$0.375681\ \mathrm{m/s^2}$**. The constructed flat worldline predicts $ck/(T_0N_L)\approx\mathbf{10.6165\ \mathrm{m/s^2}}$. This single local reading separates the two specified apparatuses. [Schwarzschild support acceleration](living_decision_derivation_audited_source.md#35-support-tides-and-distance-definitions)

## 4. Early arrival and quantum visibility

**Claim tested.** If early arrival occurs independently with actual probability $\alpha$, the best classical strategy scores $(3+\alpha)/4$, and the specified quantum procedure scores $(17-7\alpha)/20$.

**PROVED UNDER TERMS.** Both formulas hold. The fixed quantum procedure wins the comparison exactly when **$\alpha<1/6$**. At $\alpha=1/6$, both score **$19/24$**. The crew’s subjective credence $\kappa$ does not enter either calculation. The crew always measures, and $\alpha$ weights the actual branches across all initiated trials.

The unchanged GR schedule has **$\alpha=0$**. Current $x$ first reaches Bob at $301.393842\,T_0$, after his $300.5\,T_0$ cutoff and $300.51\,T_0$ commitment. One physical realization of the extension would independently move Bob’s cutoff and commitment to $301.5\,T_0$ and $301.51\,T_0$ on a fraction $\alpha$ of trials, with fresh $y$ generated at the chosen cutoff. On those trials $x$ arrives in time, while the crew’s committed $a$ still arrives too late. [Original schedule and contingency](living_decision_derivation_audited_source.md#33-event-schedule)

### The fair comparison

Let $F$ indicate actual receipt by Bob’s cutoff, with $P(F=1)=\alpha$. Conditioning on $F$ preserves the uniform input pair and its independence from the shared preparation or classical randomness. The flag does not select measurement outcomes. Bob sees $F$. The crew sees $x$ and uses the same local rule across both branches.

| Actual branch | Best classical success | Fixed quantum success |
|---|---:|---:|
| $F=0$, Bob has only $y$ and the shared resource | $3/4$ | $17/20$ |
| $F=1$, Bob also has $x$ | $1$ | $1/2$ |

For the **classical upper bound**, fix the shared randomness. On $F=0$, satisfying all four CHSH equations would give $0=1$ upon XORing them, so at most three of four equally likely inputs succeed. On $F=1$, success is at most one. A **single crew policy attains both bounds**. The crew always commits $a=0$, and Bob outputs zero on $F=0$ and $xy$ on $F=1$.

For the **fixed quantum procedure**, the four T06 rows give $17/20$ on $F=0$. On $F=1$, Bob outputs $b=xy$, so success is exactly the event $a=0$. The crew’s quantum marginal is unbiased for either setting. [T06 probability rows](living_decision_derivation_audited_source.md#51-reuse-the-existing-t06-realization)

Weighting the branches gives

$$
p_{\rm classical}^{\max}=\frac34+\frac{\alpha}{4},\qquad
p_{\rm fixed}=\frac{17}{20}-\frac{7\alpha}{20},\qquad
p_{\rm fixed}-p_{\rm classical}^{\max}=\frac{1-6\alpha}{10}.
$$

The crossing concerns this fixed procedure. The classical side was maximized over its policies. The quantum side was evaluated with its prescribed measurements and Bob’s prescribed early-arrival response.

### Visibility

For $\rho_v=v|\Phi^+\rangle\langle\Phi^+|+(1-v)I_4/4$, the white-noise component wins with probability $1/2$ on $F=0$. The crew’s marginal on $F=1$ remains unbiased for every $v$. Hence

$$
p_{\rm fixed}(v,\alpha)=\frac12+\frac{7v(1-\alpha)}{20}.
$$

Subtracting the fair classical score proves the proposed strict criterion **$7v(1-\alpha)>5(1+\alpha)$**. Equality is a tie.

### One counterexample to flag independence

Let $P(F=1\mid x=0)=1/4$ and $P(F=1\mid x=1)=3/4$, using a draw independent of $y$ and the measurement outcomes. The crew still cannot determine the realized flag, and $\alpha=1/2$. The classical policy above loses only on $(x,y,F)=(1,1,0)$, of probability $1/16$. This is optimal because every deterministic no-arrival policy must lose at least one input row, and $1/16$ is the smallest unconditional mass of such a row.

Thus classical success is **$15/16$**. On $F=0$, the cue weights are now $3/4$ for $x=0$ and $1/4$ for $x=1$. The fixed pure-state procedure therefore scores

$$
\frac12\left(\frac34\frac45+\frac14\frac9{10}\right)+\frac12\frac12
=\frac{53}{80}.
$$

The independent-flag formulas at the same $\alpha$ would give $7/8$ and $27/40$. Every initiated trial is included in both calculations.

**CHECKED BY EXACT COMPUTATION.** I enumerated all 256 deterministic classical policies with the stated information access, summed the four printed T06 rows, and checked 25 rational $(\alpha,v)$ cases. The enumeration also reproduced both counterexample scores.

## 5. Apprehension and continuing fear

**Claim tested.** The timing comparison explains A’s revision as her own use of B’s reason, and the remaining risk of rescue failure explains why A is still afraid when she acts with B.

**BRIDGE REMAINS UNDERDETERMINED.** The first candidate predicts *which forecast A would retract*. The second identifies *a danger that survives the retraction*. Both are more specific than predicting the crew’s action. Their application to A’s lived episode requires grounds that the decision theorem does not supply. The human episode itself is **ASSUMED** as experiencing. [The stated experiential target](living_decision_derivation_audited_source.md#11-the-remaining-experiential-derivation-located-precisely)

### Apprehending B’s timing reason

Take as **primitive** A’s initial forecast, B’s objection, and the timing evidence they can use together before commitment. The candidate principle is that, when A revises *because of this argument*, she compares Bob’s cutoff with the arrival of the particular message under discussion. The **chosen additional assumption** is that she can carry that comparison to a second named message when B changes only the hypothetical cutoff. The physical arrival order follows from the accepted terms. A’s use of that order still requires justification.

**PROVED UNDER TERMS.** The source packet carrying $x$ reaches Bob at $301.393842\,T_0$. The packet sent when the crew irrevocably commits $a$ reaches him at $301.695657\,T_0$. Suppose B puts a hypothetical cutoff of $301.5\,T_0$ to A, with the same prompt delivery, clock convention, and transmission times. The actual trial remains on its original schedule. [Event schedule](living_decision_derivation_audited_source.md#33-event-schedule)

| Cutoff under discussion | Source packet carrying $x$ | Packet carrying the committed $a$ |
|---|---|---|
| Actual $300.5\,T_0$ | Still in transit | Still in transit |
| Hypothetical $301.5\,T_0$ | Already arrived | Still in transit |

The consequence for A is **selective retraction**. She would withdraw “Bob still lacks the source packet” while retaining “Bob still lacks our commitment packet.” That difference can appear in her exchange with B even though the hypothetical changes no actual measurement or mission score.

A one-bit countermodel copies the correct answer about $x$ into both forecasts. It gets Bob’s branch right at **both** cutoffs and fails exactly one cell of the table. The proposed bridge therefore adds a constraint beyond successful policy selection. Report descent and continuation results establish which distinctions a record can support. The additional claim concerns which distinction **A used**. A controller could also satisfy that constraint.

**Support owed.** Mathematics establishes the mixed case in the second row. Operational evidence could distinguish A making that comparison from her echoing B’s branch recommendation. A’s own account bears on what moved her to withdraw the forecast. Treating successful transfer as evidence of lived apprehension still needs philosophical justification.

### What A’s continuing fear is about

Take A’s continuing fear as **primitive**. The candidate principle says that a risk-based explanation of fear must track the particular loss A takes to be at stake through the information she actually acquires. Suppose A identifies that loss as *this rescue interlock rejecting their actions* and accepts the calibrated procedure as relevant to that danger. Those are **chosen, unverified terms**. The vignette says A is afraid and leaves the object of her fear open. [The lived scene](living_decision_derivation_audited_source.md#the-lived-scene)

**CHECKED BY EXACT COMPUTATION.** In the original late-arrival case, with both wings implementing T06, learning the crew’s own committed bit leaves the conditional probability of rejection unchanged. For **either** value of $a$,

$$
P(\text{rejection}\mid x=0,a)=\tfrac15,\qquad
P(\text{rejection}\mid x=1,a)=\tfrac1{10}.
$$

For each fixed value of $a$, averaging the printed rows over Bob’s uniform input gives joint probabilities $P(a,\mathrm{rejection}\mid x)=1/10$ for $x=0$ and $1/20$ for $x=1$. Dividing by $P(a\mid x)=1/2$ gives the conditional risks above. Thus A can settle the question of Bob’s access to $x$, see her own action become fixed, and still face the particular danger she named. [T06 probability rows](living_decision_derivation_audited_source.md#51-reuse-the-existing-t06-realization)

One failure condition is enough. Suppose A tells B that what frightens her is **B committing them both to an action she contests**. A successful rescue can coexist with that outstanding objection. The rejection probability then tracks the wrong danger. A’s identification of the stake requires first-person support in their exchange. The numerical consequence is ordinary conditional probability. It explains how a named danger can remain live, while the persistence and felt character of A’s fear remain owed. Whether A endorsed the act with B also remains a distinct fact about their dealings. [Commitment, consent, and refusal](living_decision_derivation_audited_source.md#8-human-life-and-institutional-commitments-have-a-physical-place)

**The missing premise** is that A’s handling of the timing comparison actually moved her forecast and that possible interlock rejection was the danger she continued to fear. **When B changes only the hypothetical cutoff and offers no verdict, which earlier forecast would A withdraw, and what ground would she give B for withdrawing it?**

## 6. Novelty of the three-clock timing result

**Theorem tested — PROVED UNDER TERMS.** Place three ideal clocks $C,L,R$ on one outward Schwarzschild radius at $100r_s,200r_s,400r_s$. Hold them static, set their origins at $t=0$, and allow unobstructed vacuum light propagation. If the flat comparison may choose its station positions and support accelerations freely, **one arrangement of three uniformly accelerated clocks in $2+1$-dimensional Minkowski spacetime reproduces all six directed earliest-arrival maps and frequency ratios**, for every emission time. In particular, it reproduces the crew’s cue receipt and Bob’s cutoff comparison together. [Derivation, §§3.1–3.3](living_decision_derivation_audited_source.md#31-metric-clocks-and-station-positions)

Precisely, put $q_i=r_i/r_s$, $N_i=\sqrt{1-1/q_i}$, $z_i=q_i+\ln(q_i-1)$, $d_{ij}=|z_j-z_i|$, and $T_0=r_s/c=10{,}000$ seconds. In both arrangements a pulse emitted at clock reading $u$ on station $i$ has

$$
\tau_j^{\rm arrival}=\frac{N_j}{N_i}u+T_0N_jd_{ij},
\qquad
\frac{\nu_j^{\rm received}}{\nu_i^{\rm emitted}}=\frac{N_i}{N_j}.
$$

**Closest existing results.** Codex G01 already derives the affine transfer between proper clocks along a fixed stationary light path. T09 proves that the monotone radial Schwarzschild ray gives the earliest arrival. The living derivation’s own flat comparison retains the radial position values and proper-clock deadlines. That choice gives Bob the cue before cutoff. The theorem above answers a different, inverse question about which flat arrangement fits the entire timing record. [G01, §2](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g01_output.md#2-specify-the-four-camera-events) · [T09, radial causal bound](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t09_curved_spacetime_causal_envelope_output.md#the-light-budget-with-an-exact-bound) · [Derivation, §4.2](living_decision_derivation_audited_source.md#42-a-precisely-defined-flat-comparison)

The closest primary result is Coll, Ferrando and Morales (2006). Their statements S.1 and S.8 give identical forms for the two clocks’ timestamp maps in Minkowski and Schwarzschild planes. They also analyze a stationary third user. S.16 recovers $r_s$ from that user’s proper time and the two emitters’ data **on the term that the geometry belongs to the Schwarzschild-plane family**. The flat comparison here allows an additional spatial coordinate. [S.1, Eqs. 14–15](https://arxiv.org/pdf/gr-qc/0607037#page=4) · [S.8, Eqs. 42–43](https://arxiv.org/pdf/gr-qc/0607037#page=8) · [S.16](https://arxiv.org/pdf/gr-qc/0607037#page=12)

The flat-space construction also has direct precedents. Birsin and Hasse give the family obtained by boosting an oblique light ray. Lenz, Ohta and Yazaki give the invariant interval between Rindler stations with transverse separation. Setting that interval to zero gives the flight-time equation used here. [Birsin and Hasse, §2, model B, Eq. 2](https://arxiv.org/pdf/1411.4167#page=4) · [Lenz, Ohta and Yazaki, Eqs. 13–15](https://arxiv.org/pdf/1012.3283#page=4)

**Smallest example and exact separation.** Any one pair from the document fits on a single acceleration axis. Its required boost scale is $k_{ij}=\ln(N_j/N_i)/d_{ij}$ for $q_j>q_i$. Three clocks are the first case in which two such fits must share a scale. Along the radial light-travel coordinate $z$,

$$
\frac{d\ln N}{dz}=\frac{1}{2q^2}.
$$

This strictly decreases outward, so $k_{CL}>k_{LR}$. The two adjacent pairs therefore cannot share one collinear stationary Rindler arrangement.

One transverse coordinate suffices. In units of $cT_0$, take the three worldlines

$$
P_i(s)=(\rho_i\sinh ks,\ \rho_i\cosh ks,\ Y_i),\qquad \rho_i=N_i/k.
$$

Their clocks read $T_0N_i s$. Set $s_L=d_{CL}$ and $s_R=d_{CR}$. For a single light ray from $C$ at $s=0$ to meet both stations at those times, its axial direction component must satisfy

$$
n=f_L(k)=f_R(k),\qquad
f_i(k)=\frac{\cosh(ks_i)-N_C/N_i}{\sinh(ks_i)}.
$$

At $k=k_{CL}$, $f_L=1>f_R$, since $k_{CR}$ lies strictly between the two adjacent scales. For larger $k$, both functions lie in $(0,1)$. Eventually $f_L<f_R$, because $1-f_i(k)\sim 2(N_C/N_i)e^{-ks_i}$ and $s_L<s_R$. Continuity gives the required common direction. Choose $Y_C=0$ and $Y_i=\rho_i\sinh(ks_i)\sqrt{1-n^2}$. The same straight null ray now joins all three events, including the $L$-to-$R$ segment. Boost symmetry gives every emission time, and time reversal gives all reverse links. Each null intersection is the earliest possible reception.

**Classification — a new application or composition.** The specific contribution is the simultaneous fit. It explains why the full three-clock record, including Bob’s late receipt of $x$, is compatible with a flat accelerated arrangement even though the document’s fixed-position flat control predicts early receipt. The proof is analytic. A separate floating-point substitution gave $k\approx0.0003532410$ and reproduced all three delays. Historical priority for this particular fit remains **OPEN**.

**KEEP AS APPLICATION**
