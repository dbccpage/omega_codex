# The Living Decision

A and B have about fifty minutes on their ship to decide which rescue command to authorize. A expects Bob to have received their cue by his deadline and proposes sending zero. B checks the clock program and the signal path. The cue will reach Bob **2.45 hours after he has committed**, so he will use their previously agreed quantum fallback. A can come to see why B is right and still be afraid to authorize the command.

| Situation | Probability of compatible commands |
| --- | ---: |
| Curved schedule, both wings use the calibrated quantum procedure | **17/20** |
| Curved schedule, best noncommunicating local classical strategy | **3/4** |
| Curved schedule, crew sends zero while Bob uses the fallback | **1/2** |
| Flat comparison with the same proper-clock programs, both use communication | **1** |

The quantum resource accounts for the ten percentage points from 75% to 85%. Switching the crew from zero to the agreed measurement while Bob measures raises success from 50% to 85%. A’s uptake of B’s timing reason supplies the motivation in the stipulated human episode. These are probabilities for the declared ensemble of trials. The source that sends the cue, the clocks and the receiving interlock below specify a different experiment from [case M](encounter_schedule.md).

## 1. What the participants agree to

C, on S2 at the supported observation site P, first generates a uniformly random bit $x$, authenticates it and broadcasts it outward. C also films S1. On S1, A and B attend to the same optical presentation, compare readings and enter setting $u$. On S3, Bob generates his independent fair bit $y$ at his cutoff. The recorded crew action $a$ and Bob’s action $b$ become physically irreversible at their respective latches. A prior source copy, precursor, or leaked random seed would change the available information.

Before separation they agree on two procedures. If Bob has authenticated the current $x$ by his cutoff, he computes $b=xy$ and the matching crew command is $a=0$. Otherwise he measures his half of the shared pair using $y$. On this branch the matching crew procedure measures with $u=x$ and commits the resulting bit. The crew predicts Bob’s branch from local evidence. Its prediction cannot change what has arrived at his station.

At Bob’s station an engineered rescue interlock receives sealed inputs and actions. Picture two supply channels. The linkage goes straight through unless $xy=1$, which crosses the channels. The authorized inlet $a$ and supply $b$ connect exactly when

$$
a\oplus b=xy .
$$

The interlock scores the two actual commands against the **original authenticated inputs**, including a timely override as sent. A missing command, refusal, timeout, loss of a required record or failed detection counts as a failed issued trial. Ideal rates assume successful operation throughout. The rescue itself needs a working mechanism, reserves and people able to use it. Arrival of the records, evaluation of the commands and any subsequent rescue occur at their respective sites.

The resource and both measurement frames are prepared before either fresh bit exists. Both inputs are independent of the preparation and any shared classical strategy. The specified stationary exterior has negligible backreaction, an unobstructed radial channel and ordinary causal propagation. The ships need support, shielding, life support, clock calibration, sufficient optical bandwidth, quantum storage and readout. Clocks have agreed offsets relative to the source’s zero. These are terms of the thought experiment. No participant or camera has an outside view of the others’ lives.

## 2. When can Bob first receive the cue?

Write $T_0=r_s/c=10\,000$ seconds, $\alpha=r/r_s$, $r_s=2GM/c^2$, and $N=\sqrt{1-1/\alpha}$. All three supported stations have fixed radii and angles on one radial line. Their accelerations and the leading radial tidal differences over a two-metre body are given below. P designates a supported platform. An orbiting planet would require a different worldline.

| Station | $\alpha$ | $d\tau/dt$ | Support (m/s²) | Two-metre tidal difference (m/s²) |
| --- | ---: | --- | ---: | ---: |
| C, source and camera | 100 | $\sqrt{99/100}$ | 1.506514 | $2.0\,10^{-14}$ |
| L, A and B on S1 | 200 | $\sqrt{199/200}$ | 0.375681 | $2.5\,10^{-15}$ |
| R, Bob on S3 | 400 | $\sqrt{399/400}$ | 0.093802 | $3.125\,10^{-16}$ |

The Schwarzschild metric gives $ds^2=-N^2c^2dt^2+dr^2/N^2+r^2d\Omega^2$. For a stationary clock this gives $d\tau=Ndt$. For an outward radial light ray it gives $c\,dt=dr/N^2$. Integration yields the flight time in units of $T_0$,

$$
d_{ij}=(\alpha_j-\alpha_i)+\log\frac{\alpha_j-1}{\alpha_i-1}
\quad(\alpha_j>\alpha_i).
$$

Stationarity gives the same direct delay on the reverse leg. The length scale is $r_s=2.99792458\,10^{12}$ m, corresponding to a mass of order $10^9$ solar masses. For a supported observer $u^t=1/N$ and $\Gamma^r_{tt}=c^2N^3N'$, so the radial four-acceleration is $c^2NN'$. Its proper magnitude is $a=c^2N'=c/(2T_0\alpha^2N)$. The leading radial tidal differential over body length $L$ is $2GML/r^3=L/(\alpha^3T_0^2)$. [Tong, Schwarzschild solution and radial null coordinates](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S6.html)

| Event | Coordinate time $t/T_0$ |
| --- | ---: |
| C first creates and broadcasts $x$ | 0 |
| A/B sample the continuing broadcast | $d_{CL}=100.698184975$ |
| A/B latch $a$ and transmit it | 101 |
| C receives the first and last images of their deliberation | $2d_{CL}=201.396369949$, $101+d_{CL}=201.698184975$ |
| Bob generates $y$ and checks for an authenticated $x$ | 300.5 |
| Bob latches $b$ | 300.51 |
| Earliest source copy reaches Bob | $d_{CR}=301.393841567$ |
| A/B’s latched command reaches Bob | $101+d_{LR}=301.695656592$ |
| Interlock acts at R | 302 |

The crew’s proper interval is $N_L(101-d_{CL})T_0=3010.595423$ s. Bob’s is $0.01N_RT_0=99.874922$ s. These windows cover the first available input, local interpretation, deliberation, measurement and commitment. The cue arrives $8838.415668$ coordinate seconds, or $8827.360734$ Bob seconds, after his latch.

**All causal paths.** Let $s(\alpha)=\alpha+\log(\alpha-1)$. The metric gives $dt/T_0\geq |d s|$ on every future causal path. Integrating over any series of relays gives a lower bound of $|s_R-s_C|$ by the triangle inequality. The direct ray attains it. In particular $d_{CL}+d_{LR}=d_{CR}$. The largest coordinate-time separation between the two **whole** input-to-latch intervals is $300.51-d_{CL}<d_{LR}$. They are mutually spacelike. C’s film is already available at C before Bob decides, yet its first frame, immediately forwarded, reaches R only at $2d_{CL}+d_{CR}=502.790211516$. An earlier source generation at $-T_0$ would break isolation. At the planned gate $302T_0$ both commands and original inputs can have arrived. At $301.5T_0$ the sealed crew command is still in flight. Although the original cue has arrived, every issued trial fails at this earlier gate.

**Bounds independent of decimal rounding.** For $0<u<v$, integration of $1/s$ gives the lower rectangle $(v-u)/v$ and, by convexity, the upper trapezoid $(v-u)(1/u+1/v)/2$. Thus

$$
\log(199/99)\leq14900/19701<1,\qquad
\log(399/99)\geq100/133>51/100,\qquad
\log(399/199)\leq59800/79401<1 .
$$

These imply reception before 101 at L, a margin of at least $321700/133$ coordinate seconds after Bob’s latch even with the loose lower bound, and arrival of $a$ before 302. Finite packet duration, cabin extent, clock error, authentication and processing must fit inside the relevant margins. A nominal timestamp alone cannot ensure that.

**Flat comparison.** Place inertial stationary stations at the same numerical radii with the same initial clock readings, source event and local proper-clock programs. Their flat coordinate deadlines in units of $T_0$ become $101N_L=100.747183583$ for the crew and $300.5N_R=300.124139940,\;300.51N_R=300.134127433$ for Bob. The two source flights take 100 and 300. Squaring the positive clock labels gives $199(101)^2>200(100)^2$ and $399(300.5)^2>400(300)^2$. The authenticated cue arrives **1241.399405 s before** Bob’s cutoff. The sealed crew command reaches R at $101N_L+200=300.747183583$, ahead of the interlock’s proper-clock deadline $302N_R$. Communication succeeds on all four inputs when both parties implement it and the records arrive. In the curved setting A/B’s own reception clock also supplies evidence against this flat estimate. This comparison changes the physical geometry while holding fixed specified clock programs and radius labels. It makes no uniqueness claim about curvature.

### The same six light transfers in an accelerated flat apparatus

Keep the source, optical code, T06 resource, all issued trials and programmed proper-clock readings. Allow the three platforms to move and change their placement. Put $q_i=r_i/r_s$, $z_i=q_i+\log(q_i-1)$ and $d_{ij}=|z_j-z_i|$. For any emission reading $u$, the specified Schwarzschild stations give the earliest reception and frequency ratio
$$
R_{ij}(u)=(N_j/N_i)u+T_0N_jd_{ij},\qquad \nu_j/\nu_i=N_i/N_j.
$$

One arrangement in Minkowski space gives all six directed maps. In units of $T_0,cT_0,cT_0$, set
$$
P_i(s)=(\rho_i\sinh ks,\rho_i\cosh ks,Y_i),\qquad \rho_i=N_i/k .
$$
Each clock reads $T_0N_i s$ from the common zero. Set $s_L=d_{CL}$, $s_R=d_{CR}$, and $Y_C=0$. A single straight ray leaving C at zero with direction $(n,\sqrt{1-n^2})$ meets L and R at those times if
$$
n=f_L(k)=f_R(k),\qquad
f_i(k)=\frac{\cosh(ks_i)-N_C/N_i}{\sinh(ks_i)},\qquad
Y_i=\rho_i\sinh(ks_i)\sqrt{1-n^2}.
$$
For ordered stations let $k_{ij}=\log(N_j/N_i)/d_{ij}$. Since $d\log N/dz=1/(2q^2)$ strictly decreases outward, $k_{CL}>k_{CR}>k_{LR}$. A collinear boost fit fixes $k=k_{ij}$ for each pair, so the adjacent pairwise fits cannot share one axis. At $k=k_{CL}$, $f_L=1>f_R$. Above it both functions lie in $(0,1)$, and eventually $f_L<f_R$ because $1-f_i(k)\sim2(N_C/N_i)e^{-ks_i}$ and $s_L<s_R$. Continuity supplies the common direction. The ray hits L and then R, so it realizes the L–R delay as well. Common boosts translate every emission. Time reversal gives the reverse links. The squared interval is $\rho_i^2+\rho_j^2+(Y_i-Y_j)^2-2\rho_i\rho_j\cosh(k\Delta s)$, which is spacelike for smaller $|\Delta s|$. Successive crests give the stated frequency ratio.

Numerically $k\approx0.0003532410312$, $n\approx0.08849322$. The procedure at Bob’s cutoff, the optical cue, the camera’s delay and duration, and the conditional payoff all agree. No added delay device is needed. The physical cost of this comparison includes sustained acceleration of the platforms. The fixed-position inertial control above answers what the specified geometry changes. These two arrangements answer whether the selected records identify that geometry.

The simultaneous fit is an application of stationary light transfer and oblique Rindler rays. Coll, Ferrando and Morales derive the two-emitter maps in S.1 and S.8. Their S.16 reconstruction from a stationary user’s clock assumes the Schwarzschild-plane family. Historical priority for this three-clock fit remains open. [Two-emitter maps and S.16](https://arxiv.org/pdf/gr-qc/0607037) · [Birsin and Hasse, §2, Eq. 2](https://arxiv.org/pdf/1411.4167#page=4) · [Lenz, Ohta and Yazaki, Eqs. 13–15](https://arxiv.org/pdf/1012.3283#page=4)

### A local acceleration measurement

**Lemma (paper proof).** Consider ordinary unobstructed vacuum light and stationary platforms on orbits of one Minkowski boost in the same wedge. Their positive boost radii and constant transverse positions are free. Every such arrangement fitting the C–L frequency ratio and reciprocal clock transfers must satisfy
$$
a_L^{\rm flat}\ \ge\
a_{\min}=\frac{c}{T_0N_L}\frac{\log(N_L/N_C)}{d_{CL}}
\ \approx\ 0.7517924009\ {\rm m/s^2}.
$$

Indeed the rate ratio fixes $\rho_L/\rho_C=N_L/N_C$. Composing the two clock maps gives a round-trip lapse $2T_0N_Ld_{CL}$ at L, so clock-zero offsets cancel. With $k=N_L/\rho_L$, each vacuum leg spans boost rapidity $kd_{CL}$. Its null interval gives
$$
\cosh(kd_{CL})=\frac{\rho_C^2+\rho_L^2+\|\Delta Y\|^2}{2\rho_C\rho_L}
\ge \cosh\!\bigl(\log(\rho_L/\rho_C)\bigr).
$$
Monotonicity on the positive axis and $a_L=c/(T_0\rho_L)$ prove the bound. Equal transverse positions attain it for the C–L data alone. The Schwarzschild value $a_S=c/(2T_0q_L^2N_L)\approx0.3756809518\ {\rm m/s^2}$ lies strictly lower because the average of $d\log N/dz$ over C–L exceeds its value at L. The explicit three-platform fit predicts about $10.6164741\ {\rm m/s^2}$ there.

With exact transfer terms and a calibrated absolute readout error at most $\epsilon$, the two predicted readout sets are disjoint whenever $2\epsilon<a_{\min}-a_S$. Thus $\epsilon<(a_{\min}-a_S)/2\approx0.1880557246\ {\rm m/s^2}$ suffices. The midpoint is about $0.5637366764\ {\rm m/s^2}$. For a rounded instrument specification, $\epsilon\le0.18\ {\rm m/s^2}$ and a threshold of $0.56\ {\rm m/s^2}$ suffice. Indeed $d_{CL}<101$, $\log(N_L/N_C)=\tfrac12\log(199/198)>1/398$, and $0.997<N_L<1$ give $a_{\min}>0.74$ and $a_S<0.376$ in the same units. An actual reading with $\hat a_L+\epsilon<a_{\min}$ excludes the declared common-boost class. Arbitrary nonstationary motion, delayed channels and uncertain transfer calibration are outside this lemma.

## 3. The resource and the cost of choosing the wrong branch

Use $\lvert\Phi^+\rangle=(\lvert00\rangle+\lvert11\rangle)/\sqrt2$, $A_0=Z,\ A_1=X,\ B_0=(3Z+4X)/5,\ B_1=(3Z-4X)/5$. All four observables square to $I$. Here $+1$ is command zero and $-1$ is command one. T06’s original table indexes its positive outcome by one. The consumer explicitly complements both measured bit indices, before building the commands. Bob’s communicating output $xy$ and the crew’s communicating zero are mission bits. [T06 realization](../lean4/t06_verified.lean) · [Existing payoff proof and matched local repair](../lean4/encounter_payoff.lean)

On this state, $\langle A\otimes B\rangle=\operatorname{tr}(A^T B)/2$. Both single-qubit reductions are $I/2$. The binary projectors $(I+(-1)^a A_x)/2$ therefore give $P(a,b|x,y)=[1+(-1)^{a+b}E_{xy}]/4$. With $u=x$, the winning weights differ between the two source cues.

| $xy$ | $E_{xy}$ | Weights $20P$ in order $00,01,10,11$ | Winning weight |
| --- | ---: | --- | ---: |
| 00 | $3/5$ | 8, 2, 2, 8 | 16 |
| 01 | $3/5$ | 8, 2, 2, 8 | 16 |
| 10 | $4/5$ | 9, 1, 1, 9 | 18 |
| 11 | $-4/5$ | 1, 9, 9, 1 | 18 |

The four winning weights sum to $68/80=17/20$. Equivalently $p_W=1/2+S/8$ with $S=E_{00}+E_{01}+E_{10}-E_{11}=14/5$. For the same task and uniform independent inputs, a deterministic local classical strategy must pick $a_0,a_1,b_0,b_1$ before the other side’s fresh input is accessible. XORing its four desired parity equations gives $0=1$. At most three can hold, and constant zeros attain three. A setting-independent mixture cannot increase that maximum. T06 also has an attaining local repair with the same unbiased single-wing marginals. The cost measure here is probability of failing an issued trial. [Cleve, Høyer, Toner and Watrous, *Consequences and Limits of Nonlocal Strategies*](https://arxiv.org/abs/quant-ph/0404076) · [Repair table](encounter_payoff.md)

If the crew chooses constant zero while Bob measures, success requires Bob’s unbiased output to equal $xy$. Its probability is **1/2** on either $x$. When both wings measure, conditioning on a measured $a=0$ instead gives success $4/5$ at $x=0$ and $9/10$ at $x=1$, from the table above. If A measures while Bob communicates, success requires A’s unbiased output to be zero, again **1/2**. Summing out the unused instrument outcome gives the same answer. Nothing locally available on the quantum branch tells Bob the new $x$.

### Early arrival and visibility under the prescribed agreement

Let $F$ indicate actual authenticated early receipt and $\alpha=P(F=1)$ across all issued trials. In this subsection $\alpha$ denotes a branch probability. The original geometry has $\alpha=0$. A trial extension may independently shift Bob’s cutoff and latch to 301.5 and 301.51, generating $y$ at the selected cutoff. Bob sees $F$; the crew sees $x$. Conditional on either branch the inputs are independent and uniform, the shared preparation is unchanged, prior classical randomness is independent of them, and the flag does not select actions or outcomes. Every initiated trial counts.

The best classical success is $(3+\alpha)/4$. On late trials the ordinary local ceiling is $3/4$, on early trials it is 1, and the same crew rule attains both. The crew always commits zero. Bob uses zero when late and $xy$ when early. With the crew always measuring and Bob **keeping his prescribed early rule** $b=xy$, the ideal success is $(17-7\alpha)/20$. When early, winning requires the crew’s unbiased bit to be zero. Under visibility $\rho_v=v|\Phi^+\rangle\langle\Phi^+|+(1-v)I_4/4$ the white-noise fraction gives $1/2$ on late trials as well, hence
$$
p_{\rm fixed}(v,\alpha)=\tfrac12+\tfrac7{20}v(1-\alpha),\qquad
p_{\rm fixed}>p_{\rm classical}^{\max}\ \Longleftrightarrow\
7v(1-\alpha)>5(1+\alpha).
$$
At $v=1,\alpha=1/6$ both score $19/24$. These are actual trial weights, independent of the crew’s subjective $\kappa_x$.

Keep $x,y$ independent and uniform. Draw the early flag from $x$ and fresh randomness independent of $y$, the shared preparation, and any classical strategy randomness. For either $y$, set $P(F=1\mid x=0,y)=1/4$ and $P(F=1\mid x=1,y)=3/4$. The late-trial masses in input order $00,01,10,11$ are $3/16,3/16,1/16,1/16$. The optimal classical rule loses only the late $(1,1)$ row of mass $1/16$. Every deterministic local rule loses at least one late row, so its best score is $15/16$. At unit visibility the fixed procedure gives $\tfrac12[(3/4)(4/5)+(1/4)(9/10)]+\tfrac14=53/80$. The overall $\alpha=1/2$ alone does not determine these scores.

The independence from $y$ matters even with those two cue-wise rates fixed. For example, allow $F$ to correlate with $y$ and take early probabilities $(0,1/2,1/2,1)$ in the same input order. Every $11$ trial is then early. The crew sends zero, and Bob sends zero when late and $xy$ when early. That rule wins every trial.

A separate advance agreement illustrates the protocol dependence. When early, Bob may measure in the same $Z$ or $X$ basis as the crew, obtain $b'$, and commit $b=b'\oplus xy$. On an ideal $\Phi^+$ pair the same-basis bits agree, so every early trial succeeds. The amended ideal score is $17/20+3\alpha/20$ and its advantage over the same classical comparator is $(1-\alpha)/10$. Under this agreement the crew can measure in both branches. The original agreement remains the one used to investigate its reason for switching procedures.

## 4. Which procedure is warranted after seeing the cue?

Let $\kappa_x$ be the crew’s credence, after this cue and its other evidence, that Bob has authenticated $x$ by his cutoff. In each contemplated branch the shared state is still the declared state and $y$ is conditionally uniform. Branch membership does not select measurement outcomes, depend on the crew’s intervention or provide another correlated side channel. The crew decides before inspecting its outcome. Compare the same objective with equal other costs. In the ideal curved schedule the geometry fixes the actual branch. The credence represents the crew’s uncertainty about it.

Write $C$ for the communicating policy and $Q$ for the quantum policy in this calculation. Summing the two $y$-rows gives a conditional payoff for each **observed** input.

| Crew, Bob | Given $x=0$ | Given $x=1$ |
| --- | ---: | ---: |
| $C,C$ | 1 | 1 |
| $C,Q$ or $Q,C$ | $1/2$ | $1/2$ |
| $Q,Q$ | $4/5$ | $9/10$ |

Consequently $p_C(x)=(1+\kappa_x)/2$, $p_Q(0)=4/5-3\kappa_0/10$, and $p_Q(1)=9/10-2\kappa_1/5$. Subtraction gives strict preference for $Q$ at $\kappa_0<3/8$ or $\kappa_1<4/9$, respectively. At equality either policy attains the same value. The executable selector breaks the tie by sending zero. At credence $2/5$, sending zero gives $0.70$ on either input. Measuring gives $0.68$ on input zero and $0.74$ on input one. A and B can agree on what they see and have reasons to choose different procedures on different trials.

Before seeing a fair $x$, and with one common credence $\kappa$ independent of $x$, a choice between *two whole policies*, always send zero or always measure using $x$, has a different threshold. Their values are $(1+\kappa)/2$ and $17/20-7\kappa/20$, tied at $7/17$. Someone allowed to precommit to a cue-dependent rule can do better than either fixed policy. At $2/5$, that rule gives $(0.70+0.74)/2=0.72$.

### Optimum over every binary measurement on the crew’s qubit

The comparison class here is any two-outcome positive operator-valued measurement (POVM) on the crew’s one qubit, conditional on its available evidence and fixed $x$, with the state, Bob’s protocol and the task above held fixed. To maximize the chance of compatibility, write the effects as $(I\pm M)/2$. For Hermitian $M=m_0 I+\boldsymbol m\cdot\boldsymbol\sigma$ these effects are positive exactly when $|m_0|+\|\boldsymbol m\|\leq1$, by the eigenvalues $m_0\pm\|\boldsymbol m\|$. This includes biased and unsharp measurements and classical randomization.

When Bob communicates, success requires $a=0$, hence has probability $(1+m_0)/2$. When he measures, the signed correlation is the average of $\operatorname{tr}(M^T B_y)(-1)^{xy}/2$ over $y$. For $x=0$ the $X$ terms cancel, leaving $r_0m_z=(3/5)m_z$. For $x=1$ the $Z$ terms cancel, leaving $r_1m_x=(4/5)m_x$. Neither Bob observable has a $Y$ component. The conditional value is therefore

$$
p_x(M)=\tfrac12+\tfrac12[\kappa_xm_0+(1-\kappa_x)r_xm_{\rm axis}]
\ \leq\ \tfrac12+\tfrac12\max\{\kappa_x,(1-\kappa_x)r_x\}.
$$

The inequality follows by bounding the two components by their magnitudes and using $|m_0|+|m_{\rm axis}|\leq1$. It is attained by $I$ (constant zero) or by $Z$ or $X$ for the corresponding cue. At a tie every convex mixture of those two maximizers also attains the bound. Equating the coefficients gives $r_x/(1+r_x)$, exactly the two post-cue thresholds above. This is a paper proof for the whole continuous measurement class. Lean checks the coefficient bound on scaled nonnegative integers. The Rust grid independently tests off-axis and biased contractions.

### Which branch can the crew justify locally?

At L the crew has its displayed cue, its own reception and latch readings, B’s objection, the calibration information it actually retained, and its part in the advance agreement. Fresh generation at C, the worldlines and propagation on the route to R, Bob’s clock zero, authentication, and execution of his installed contingency are terms to be warranted. Bob’s arrival flag, $y$ and command are remote. With the exact terms warranted, $d_{CR}>300.51$ implies that Bob takes the fallback. The crew can make this implication locally. Merely specifying the premises in the model supplies no receipt for them at L.

Relax only Bob’s clock zero. Its normalized display is $s-\delta$, $s=t/T_0$, with stable $\delta\in\{0,1\}$. Keep its rate, its program (cutoff 300.5, latch 300.51), fresh $y$ at cutoff, authentic prompt reception and every other term. For each known $x$, the crew’s original retained evidence can agree in both models. With $\delta=0$ the source packet is late. With $\delta=1$ it arrives before the new cutoff at 301.5 and the crew’s latched command arrives after Bob’s new latch at 301.51. The crew has the possibilities $\{Q,C\}$ and no branch prior. This instantiates the existing report-fiber criterion and warrant over a specified model class. [Report descent](../../../lean4/Reasoning/ReportDescent.lean) · [Institutional warrant](../../../atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/lean/WarrantAndDeception.lean)

One retained calibration bit is sufficient and minimal **for these two clock models**. Have the same stable clock at R send an authenticated pretrial pulse at display $-102$. It reaches L at $98+\delta+\log(399/199)$, namely 98.695657 or 99.695657 in units of $T_0$, both before the fresh cue. L compares arrival with its calibrated local mark $99N_LT_0$. An earlier arrival identifies $\delta=0$, a later one $\delta=1$. One retained value leaves the two branches together. For a one-sided prediction of lateness alone, a warranted bound $\delta<d_{CR}-300.5$ suffices.

Without that receipt, keep the **already observed** $x$. Write $r_0=3/5$, $r_1=4/5$. A guarantee $(1+z)/2$ in both models requires $m_0\ge z$ and $m_{\rm axis}\ge z/r_x$. The binary-measurement constraint above gives $z\le r_x/(1+r_x)$. The following local mixtures attain equality in both branches. The mixing probabilities are the crew’s choices.

| Observed cue | Commit zero with probability | Otherwise measure | Guaranteed success in each model |
| --- | ---: | --- | ---: |
| $x=0$ | $3/8$ | $Z$ | $11/16$ |
| $x=1$ | $4/9$ | $X$ | $13/18$ |

For comparison, maximizing the **pre-cue average** against one common unknown clock model has value $23/32$. Write $p_x$ for the bias toward constant zero and $t=p_0+p_1$. Positive bias and the maximum allowed positive axis component dominate smaller values. Then $P_C=1/2+t/4$ and $P_Q=17/20-(3p_0+4p_1)/20\le17/20-3t/20$. Their smaller value is bounded by $23/32$, attained with $p_0=7/8,p_1=0$. This objective averages over the uniform cue before it is received.

## 5. What a presentation must preserve

C’s optical code in this experiment is **green, 530 nm for zero** and **red, 650 nm for one**. Case M used a different agreed label convention. From one crest to the next, $\nu_L/\nu_C=N_C/N_L$ and $\lambda_L/\lambda_C=\sqrt{199/198}$. The received centers are 531.336698 and 651.639347 nm. For sufficiently narrow, calibrated bands, a receiver threshold between them recovers the bit. The source has to be authenticated as well. A and B’s judgments can agree even if they both used the wrong code. [Tong, clocks and frequency shifts](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S1.html)

Let $h=d\circ T_g\circ e$ denote encoding, physical transport and the interpretation actually used to set the instrument. Faithful use requires $h(x)=x$. Score each measurement against the source’s original $x$. The signed contribution to the CHSH score becomes $E_{h(0),0}+E_{h(0),1}+E_{h(1),0}-E_{h(1),1}$.

| Implemented $h(0),h(1)$ | $p_W$ |
| --- | ---: |
| $0,1$ | $17/20$ |
| $1,0$ | $1/2$ |
| $0,0$ | $13/20$ |
| $1,1$ | $7/10$ |

A known reversal can be undone. Consistently renaming the source label, measurement and scoring rule preserves every event’s score. A genuinely constant retained report loses a distinction. If the entire causal access to $x$ factors through that report, the preparation is independent of $x$, and Bob receives no other copy, the joint behavior has $P(a,b|x,y)=P(a,b|y)$. Thus $E_{00}=E_{10}$, $E_{01}=E_{11}$, $S=2E_{00}\leq2$, and $p_W\leq3/4$, **even allowing shared quantum resources**. Constant-zero actions attain the ceiling. A further calibration of the same constant word cannot recover $x$. New evidence could. On the image of a report $\pi$, a target has a decoder precisely when it is constant on each fiber. Composing a decoder with the report proves necessity. Assigning the common fiber value to each reported word proves sufficiency. [Existing report-descent theorem](../../../lean4/Reasoning/ReportDescent.lean)

Let $\epsilon_0=P(u=1|x=0)$, $\epsilon_1=P(u=0|x=1)$. Given $x$, the crew chooses $u$ by classical preprocessing independent of Bob’s input and the shared preparation. Both wings then measure at the selected settings, and every outcome pair is counted. The sampling law is

$$
P(u,a,b\mid x,y)=P(u\mid x)\,P_{\mathrm{Born}}(a,b\mid u,y).
$$

For $x=0$ and $y=0$, the Born probability of $a=b$ is $16/20$ at $u=0$ and $18/20$ at $u=1$. Averaging over the two equally likely values of $y$, a mistaken setting gives $1/2$ on either source cue. Weighting the correct and mistaken rows gives

$$
p=\tfrac12[(1-\epsilon_0)\tfrac45+\epsilon_0\tfrac12+
             (1-\epsilon_1)\tfrac9{10}+\epsilon_1\tfrac12]
  =\frac{17-3\epsilon_0-4\epsilon_1}{20}.
$$

The advantage survives exactly when $3\epsilon_0+4\epsilon_1<2$. For symmetric errors the boundary is $2/7$, where the procedure ties the local optimum. Detector losses, missed commands, selection by outcome, or preprocessing correlated with Bob’s input or the preparation require their own joint model.

## 6. What C’s film measures

The incoming light carries a delayed presentation of A and B’s activity. The return flight from L to C adds the same $d_{CL}T_0$ to each emission time. The recorded interval is therefore $N_C(101-d_{CL})T_0=3003.021586$ s, or $\sqrt{198/199}$ times the crew’s 3010.595423 s. The footage can show that B pointed to the clock and A changed the command. Later watching it is another occurrence. [T01’s source and reading adapter](../lean4/t01_verified.lean)

There are several distances one might assign to the scene. On a stationary spatial slice, $d\ell=dr/N$. A dimensionless primitive is
$$
F(\alpha)=\sqrt{\alpha(\alpha-1)}+
           \log(\sqrt{\alpha}+\sqrt{\alpha-1}).
$$
The C–L proper gap is $[F(200)-F(100)]r_s=100.348460389r_s$. C’s areal radius is $100r_s$ and its coordinate gap above the Schwarzschild horizon is $99r_s$. On the exterior slice continued down to the horizon its proper gap is $102.491966557r_s$. Station $i$’s two-way radar distance is $cN_i d_{ij}T_0$ for instantaneous return.

**Forty years in two hours.** Case V has $R=175320$ for forty Julian years of the corresponding retarded source window and two receiver hours. One frame per source minute requires $R/60=2922$ receiver frames/s, or 21,038,400 frames over that window. Exposure, resolution, photon flux, passband and arrival offset are separate design requirements. Inward photon frequencies increase by the same factor $R$. A recording samples activity. Its shorter duration leaves the source’s elapsed lifetime intact. Case H’s forty hours in two hours give $R=20$. [Original stationary cases](g01_output.md)

**How small can the supported gap be?** Compare outward radial stationary segments in Schwarzschild with inner-to-outer lapse ratio $N_{\rm out}/N_{\rm in}=R>1$ and proper supporting acceleration bounded by $a_*$ everywhere. The cost here is the stationary proper gap. Differentiating $N$ gives $d\log N/d\ell=dN/dr=a/c^2$. Integrating gives $\log R\leq a_*D_1^{\rm proper}/c^2$, hence
$$
D_1^{\rm proper}\geq c^2\log R/a_*.
$$
Hovering acceleration decreases outward, so an inner-end bound suffices in this family. For case V and $a_*=10\,\mathrm{m/s^2}$, the necessary gap is at least $1.08519009\,10^{17}$ m, about **11.47 light-years**. The inequality need not be sharp. Orbiting stations, travel-inclusive reunion times and arbitrary accelerating trajectories have different terms. A horizon, evaporation or a quantized gravitational field plays no role in this derivation.

## 7. What remains to explain about deciding

A’s first recommendation predicts that Bob can authenticate $x$. Under the human terms of this encounter, A’s uptake of B’s timing argument changes the forecast on which she acts. The decision theorem establishes what follows for the chosen procedure and its payoff. Attributing the revision to her apprehension of B’s reason requires the episode-specific ground supplied in their exchange. With rescue and failure valued at $U_R>U_F$ and all other costs held equal, the quantum advantage over the local optimum is $(U_R-U_F)/10$ in expected utility. A can understand the comparison, fear its consequences, contest the objective or decline to act. The institution supplies the code, the authenticator, the deadline, authority to revise the order and the terms on which the participants accept risk.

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

| Question for a theory of this occurrence | What can be varied or checked here |
| --- | --- |
| What makes this attending or apprehending the present event? | C can copy and replay the same frames later. The source, delivery and two readings then have different occurrence sites. |
| How does a color distinction acquire situated content? | Recode both ends consistently, change only the entered setting, or reject an unauthenticated sender. The physics and task predict different consequences in these cases. |
| How do reasons change subsequent activity? | Move Bob’s cutoff across the arrival and allow time to commit, or change the evidence for $\kappa_x$. The policy and scores above predict when the recommendation changes. Changing the objective requires revaluing the options. |
| How can A and B correct one another? | Record what each judged, whom they trusted and which command they jointly authorized. Agreement on a bit leaves their earlier disagreement and grounds for agreement unresolved. |
| What is it like for A to see, hesitate and remain afraid after understanding? | The same timing, actions and probabilities can be realized by an automatic implementation. Assigning a felt character from that record alone would require an additional defended link. |

Jeremy’s hypothesis of adverbial priority concerns distinguishing *in seeing, attending and deciding*. The wavelength calculation explains transport and the conditional optimum explains what furthers an agreed aim. The exchange specifies A’s endorsement and names her fear. What it is like for her to see, apprehend, fear and authorize this act remains unresolved. Operational equivalence also leaves the status of experience in an automatic system undecided. The open experiential target is **A’s coming to apprehend why Bob lacks the cue and acting with B in the light of that understanding**. OWE-11004 remains open. OWE-11003 remains open beyond the declared stationary clock calibration. The participants’ worldtubes and the film supply spacetime records without settling a metaphysics of their lives. [Existing obligations](../../../dag/next_owed.md)

## Verification and provenance

The schedule uses G01’s stationary transfer and T09’s comparison of the earliest available information with the latest opposing latch. ClockComparison gives the bookkeeping for matched events, and repaired T03 separates forward elapsed duration from a signed comparison. Here the metric supplies the physical calibration. T04’s interferometric clock is a different readout. [G01](g01_output.md) · [T09](t09_curved_spacetime_causal_envelope_output.md) · [ClockComparison](../../../lean4/WitnessedDifference/ClockComparison.lean) · [T03](../lean4/t03_verified.lean) · [T04](t04_quantum_clock_readout_output.md)

On the record side, T01 applies occurrence and sequential retention to a later reading. SideRecordMinimum prices the extra distinction a finite decoder would need. The discarded-cue calculation specializes the existing fiber criterion and propagates that loss into the rescue payoff. [OccurrenceLadder](../../../lean4/OccurrenceLadder.lean) · [SequentialRetention](../../../lean4/WitnessedDifference/SequentialRetention.lean) · [SideRecordMinimum](../../../lean4/SideRecordMinimum.lean)

The [Lean consumer](../lean4/living_decision.lean) imports the existing T06 payoff proof and report-descent criterion. It recomputes the branch table using the two issued inputs, the actual instrument setting, and both parties’ commands. It proves the conditional choice including ties, the two-whole-policy threshold, the setting-error budget, a discarded-input bound, and the curved and flat branch results given their certified arrival bounds. The all-path metric inequality, the continuous POVM maximum and the static distance bound are proved above. The finite certificates consume these analytic inputs.

The [Rust tests](../code/rust/tests/living_decision.rs) independently reconstruct the Born weights from the two projectors, enumerate the 16 deterministic local strategies, challenge the input and authentication rules, compare the threshold and setting-error formulas against direct counts, and check the optical, clock and distance values. The POVM grid checks examples of the continuous proof. The Rust interlock chooses Bob’s branch at his cutoff and later checks for the authenticated $x$, recorded $y$ and both latched commands. Authentication after the cutoff can still supply the original cue for scoring. Losing either original record or acting before the crew packet arrives yields 0/80. If only crew commands with $a=0$ are authorized on the curved quantum branch, the result is 34/80. A timely reversal yields 12/80.

The review replay checked the names of all 36 Lean declarations (12 Living Decision and 24 imported), the two compiled T06 tables, and all 12 Rust tests (seven Living Decision and five case M). Of the 12 Living Decision declarations, three print empty axiom lists, one uses only `propext`, and eight use `propext` and `Quot.sound`. The [receipt](living_decision_review_receipt.json) lists each one and binds the source hashes to the core revision.

**Integration evidence.** The audit replay keeps those 36 kernel-checked declarations (14 T06, 10 payoff, 12 Living Decision) and reuses the imported report-descent and Bell results. It checks both compiled T06 tables and 18 named Rust tests, including six audit tests, seven earlier Living Decision tests and five encounter controls. Exact integer checks cover both clock offsets, the calibration bit and packet forecasts, the two conditional minimax payoffs, the pre-cue alternative, conditional rejection risks, all 256 deterministic flagged policies, 25 rational visibility/arrival combinations, the correlated flag counterexample, the amended same-basis rule and a conservative acceleration precision certificate. The accelerated three-clock fit and displayed transcendental values use floating-point evaluation. The continuous minimax upper bound, flat existence and common-boost acceleration bound are paper proofs. The new Rust cases add no Lean declarations. The receipt records the actual tool versions, source hashes and each existing theorem’s printed dependencies. [Audit replay receipt](living_decision_audit_receipt.json) · [Claim ledger](../paper_claim_ledger.md)

Run the scoped audit gate from the repository root with PowerShell 7, the pinned Lean toolchain and Rust.

~~~powershell
pwsh -NoProfile -File experiments/gerunds_reunion_astra/powershell/verify_living_decision.ps1 -PinnedCommit 23a2fad6e94a3a1e8ea118c6e875c637311d118b
~~~

This derivation adapts the two supplied texts of *The Living Decision* (November 19, 2026). The summary’s SHA-256 is **e021e9dc910005ccb0c46a54d74f982a4af5bcc67c3c96cba4141b742413c890**. The full text’s is **2591bd35fb6c5adf6c911d0d3941a7ac36b4ce08b2098c5995c76e23994aa98d**. Appendix A of the full text was also replayed separately with Python 3.14.2 in isolated mode outside the repository. Its exact fractions and 60-digit decimal calculations passed, reproducing all 28 reported fields in Appendix B, including its nested tables. The repository replay uses Lean and Rust.
