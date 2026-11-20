Use red/green stimuli, but put **SAME** and **DIFFERENT** on the joint decision panel. This makes it possible to transmit a two-site correlation through the decisions without making either person the judge of the other person's color vision.

### Task and encoding

The instructions are:

> You each have a push-pull pad and a patch of color. At rest the patch has a tint. On some pads a push deepens the starting tint and a pull washes it out; on others it's the other way around. Try your pad. Privately mark which kind you think you have. Then decide together: do you have the same kind of pad, or different kinds?

There are two quantum instruments \(Q_A,Q_B\). The people \(A,B\) need not be at the instruments. On a trial:

* \(x,y\in\{0,1\}\) are the instrument measurement settings; \(k_A,k_B\in\{+1,-1\}\) are their outputs.
* Independently at each display, draw a fair polarity switch \(\ell_i=\pm1\) and a fair resting tint sign \(h_i=\pm1\) (red side, green side). The actual pad type is \(z_i=\ell_i k_i\), with \(+1\) denoting “push deepens.” Set \(b_i=h_i z_i\).
* In individualized, approximately equiluminant display coordinates, the stimulus is
  \[
  c_i(u)=h_i H+b_i L u,\qquad 0<L<H .
  \]
  Here \(u=0\) at rest; \(u>0\) is a push. Increasing \(c\) is redward. Thus \(b_i\) is the **signed chromatic response** to a push, not the kind of pad. For instance a green patch with a redward response washes out on pushing. A photometric recording and a pad-position recording verify the stimulus actually delivered.
* \(r_i=\pm1\) is the locked private pad-type estimate. \(D=+1\) is the dyad's binding SAME verdict, \(D=-1\) its DIFFERENT verdict. Neither is an apparatus classification of the reports.

Take \(s\) to include \(x,y,\ell_A,\ell_B,h_A,h_B\) and the gate protocol below. Independent probe-order randomization can be averaged over or included in \(s\). The **one primary contrast** is
\[
 M_{xy}=\mathbb E[\ell_A\ell_B D\mid x,y],\qquad
 C_D=M_{00}+M_{01}+M_{10}-M_{11}.
\]
The polarity switches just reverse the encodings between instrument and pad. Demodulating by them removes, for example, a constant preference for saying SAME. No term in this contrast scores a private report, a clock reading, or even whether the verdict was correct.

### A curved-spacetime source of the correlation

Here is a strong-field version so that a leading Newtonian potential correction is *not* adequate. Idealize the exterior of a quiet nonrotating mass \(M\) by Schwarzschild spacetime. Write \(m=GM/c^2,\ f=1-2m/r\); the metric is
\[
 ds^2=-f c^2dt^2+dr^2/f+r^2d\Omega^2.
\]
Use stable circular equatorial geodesics at \(r_A=16m,\ r_B=8m\) for the two instruments. There is a static beacon/laboratory \(O\) on the polar axis at \(r_0=10^5m\). Only \(O\) needs station keeping. The radial geodesic equation for a circular orbit gives \(2r(d\phi/dt)^2=c^2 f'(r)\). Thus
\[
 \Omega_i^2=GM/r_i^3,\quad
 v_i=r_i\Omega_i/\sqrt{f_i},\quad
 q_i=\sqrt{1-v_i^2/c^2},\quad
 g_i=\frac{d\tau_i}{dt}=\sqrt{f_i}\,q_i=\sqrt{1-3m/r_i}.
\]
Here \(v_i\) is relative to a *local static* frame. Use its azimuthal boost as the instantaneous rest frame, with gyro-carried spatial axes in the orbiting laboratory, \(z\) normal to the orbital plane. The beacon uses its local static clock and frame.

Use an event-ready pair of spin memories, initialized, in calibrated bases of those laboratories, to \(\left|\Psi^+\right\rangle=(|01\rangle+|10\rangle)/\sqrt{2}\). Heralding, basis transfer from the entanglement-distribution links, and any herald-dependent Pauli corrections precede the setting choices. Outside the sensing gate the phase is stored in a protected, effectively zero-splitting memory. Inside the gate the local proper Hamiltonian is \(\hbar\omega\sigma_z/2\), e.g. a spin in a calibrated bias field. Readout directions refer to the laboratory axes, **not** to transverse oscillators that have advanced at the spin frequency during the gate. Otherwise one can inadvertently subtract the signal being sought.

The beacon emits two markers separated by \(T\) on its clock. Use the primary light path to each orbit. By stationarity and axial symmetry its coordinate flight time \(L_i^{\rm flight}\) is independent of the orbital azimuth at reception. It need not be the same for the two orbits. Consequently the **interval** between receptions is \(T/\sqrt{f_0}\) in \(t\) on *both* orbits. Turn on and off the splitting on reception. The unitary at \(i\) is \(\exp[-i\omega T g_i\sigma_z/(2\sqrt{f_0})]\); the differential rotation is
\[
 \delta_G=\omega T G,\qquad G=(g_A-g_B)/\sqrt{f_0}.
\]
One must set the gates by the markers, not by waiting the same number of local clock ticks aboard each instrument.

Write \(\sigma_a=\cos a\,\sigma_x+\sin a\,\sigma_y\). Rotating the spin through \(\theta\) amounts to measuring \(\sigma_{a-\theta}\) on the unrotated state. The equatorial correlation of \(\Psi^+\) is \(\cos(a-b)\), with uniform marginals. With an independently characterized isotropic visibility \(V\) (equivalently a white-noise fraction \(1-V\)), the output law is therefore
\[
 P(k_A,k_B\mid x,y)=
 \tfrac14[1+k_Ak_B V\cos(\alpha_x-\beta_y-\delta_G)].
\]
Zero-gate orientation offsets are calibrated out. Choose, **before** the run, \(\delta_*=\omega T G\) from the surveyed geometry and local gap metrology, and
\[
 \alpha_0=0,\quad \alpha_1=\pi/2,\qquad
 \beta_0=\pi/4-\delta_*,\quad \beta_1=-\pi/4-\delta_* .
\]
For an actual rotation \(\delta\), the CHSH sum of the output correlations is \(S_k=2\sqrt2 V\cos(\delta-\delta_*)\). At the design point it exceeds 2. This is not a gravitational correction to the rate of generation of independent random bits: the bits on **each** orbit are fair for all the settings and phases.

**Rival clocks and choice of gate.** Give a Minkowski rival the measured speeds relative to static markers, driven circular motion if needed, and the calibrated signal flight offsets. With a static axial transmitter there is no changing path length in the ideal geometry. More generally the reception interval includes the *difference* of the two marker delays on a link; retain such measured residuals in both models. The flat prediction is \(\delta_F=\omega T F,\ F=q_A-q_B\). It includes transverse time dilation. It is not legitimate to calibrate this rival by fitting the differential *clock rate* in the sensing run.

Numerically \(v_A^2/c^2=1/14,\ v_B^2/c^2=1/6,\ G\simeq0.110820,\ F\simeq0.050753\). Choose
\[
 \omega T(G-F)=25\pi/2.
\]
At \(\omega/(2\pi)=100\) Hz this is \(T\simeq1.04\) s. The GR proper-time difference is about \(0.115\) s; phase modulo \(2\pi\), not a count of full revolutions by the people, is what matters. The flat CHSH fringe is at a zero, not a maximum.

Newtonian orbital dynamics can supply the circular coordinate angular frequencies. It does not supply the clock law. Even granting a potential clock lapse \(1+\Phi/c^2=1-m/r\) **and** exact local special-relativistic kinematics gives
\[
 G_N=\frac{(1-m/r_A)q_A-(1-m/r_B)q_B}{1-m/r_0}\simeq0.104637 .
\]
The residual \(\omega T(G-G_N)\simeq4.04\) rad is resolvable; the fringe multiplier relative to maximum would be about \(-0.62\). Even the additive truncation \(1-m/r-v^2/(2c^2)\) using the measured local speeds gives a differential rate about \(0.11012\), a phase miss of about \(0.46\) rad, not a precision fit. These comparisons use independent radii, velocities and mass, not an effective potential fitted at two points.

**Example apparatus requirements.** For \(M=10^5 M_\odot\), \(m/c\simeq0.493\) s. Inner-system signalling takes seconds to tens of seconds; the one-way beacon flight is of order \(5\times10^4\) s. The latter is a pipeline delay, **not** a required spin coherence time. Distribute/herald the scheduled pairs within the inner system shortly before the gates. Budget, for example, \(200\) s of protected storage with effective dephasing time \(>10^5\) s, and sensing coherence time \(>10^3\) s during the roughly one-second gates. Require gate-edge errors of a few microseconds, relative gap metrology to a few parts in \(10^6\), differential rate factors known to \(10^{-5}\) or better, and axis/phase calibration at the \(0.01\)-rad scale. A differential phase uncertainty of \(0.03\) rad is sufficient. Assume near-deterministic local spin readout and net \(V=0.98\) including storage, transfer, readout errors and jitter. These are engineering requirements, not properties guaranteed by the metric. They require shielding, bounded departures from the ideal metric and orbits, stable local triads, and separate tests of phase retention on parking and retrieving the spins. No coherent optical link to a human observer over the beacon flight time is required.

### The perceptual bridge and the decision model

The following is a **conditional bridge**, not a translation of a philosophical distinction into physics by definition.

* Model a viewing episode as uptake of a *single* chromatic field under exploration. One possible readout concerns the quality at the reference position: for example, the tint matches a red standard rather than a green one. This is the proposed **adjectival role**. Calibrate rest matches to visible comparison patches, including neutral-point, brightness, and discriminability matches for the individual. \(h\) itself is a display parameter, not experienced redness.
* A second proposed readout concerns the **way color is being sampled**. In this bridge the polarity of actively sensing redward rather than greenward on a positive probe is expressed in how a chromatic match updates *relative to the observer's own sampling*. Call this the **adverbial role**. The hypothesis is that a signed, action-registered manner of chromatic uptake can transfer to a new probe, even when the passive hue history does not identify that polarity. A hand motion is not itself this manner, nor does the word “redly” imply this particular dynamical hypothesis.
* In field terminology these are like a value at rest and a signed response about rest of the *same* appearance trajectory. The bridge says that whether these polarities reinforce one another influences the private judgment. It does not posit a quale of redness drawn at random and a second, independently drawn quale of redliness. In particular, no independence of two introspective measurements or of their errors is needed.

Use a hidden spring-centered pad. In fixed sampling slots the observer makes small, haptically guided signed excursions to detents, returns to rest, and sees the corresponding tint samples. Use sign-balanced unpredictable probe trains with the same law under \(u(\cdot)\mapsto-u(\cdot)\); clamp displacements and sample times to avoid telltale asymmetries. No visible hand, direction cue, or intensity meter. There is a useful exact matched comparison: at fixed \(h\), reverse both \(b\) and the probe train. The entire displayed color movie is then unchanged, but the redward/greenward transfer on a *positive* probe is reversed. Conversely, reverse \(h\) at fixed \(b\): retain the signed transfer but change the reference quality. Equate transfer discriminability on the two sides of neutral. Verify the matching with recorded movies, action traces and replay controls, not just equality of mean wavelength.

In separate calibration trials use nonverbal rest matching, and, for transfer, ask for a predicted color increment for a new small pad excursion **before** showing its feedback. Test novel trains and compare with replay having decorrelated hand and display samples. The target dissociation is stable rest matching but reversed signed transfer in the counterphase comparison, and reversed rest matching but retained signed transfer in the hue reversal. In pad classification this should give a *crossover*, not just better performance under active viewing. Neither improved attention, greater confidence nor endorsement of an adverb is the criterion.

Here is a model at the level needed for the experiment. Let
\[
 e_i(h,b)=\mathbb E[r_i\mid h,b],\qquad d(a,b')=\mathbb E[D\mid r_A=a,r_B=b'] .
\]
Fit the local four-cell tables and the dyad's four-cell decision channel on independent, blinded pad trials with externally selected types. Use the same communication and deadline as in the test. Assume independent local trial noise given the local displays/probe protocols, and that the decision channel transfers conditional on the two estimates. The latter is a substantive sufficiency assumption: check in calibration for residual dependence of \(D\) on true types given estimates. The probability model is the instrument law above, times \(\prod_i(1+r_i e_i(h_i,h_i\ell_i k_i))/2\), times \((1+D d(r_A,r_B))/2\), with the local factors each normalized as binary probabilities.

Define
\[
 p_i=\tfrac14\sum_{h,b} hb\,e_i(h,b),\qquad
 j=\tfrac14\sum_{a,b'} a b'\,d(a,b'),\qquad W=j p_A p_B .
\]
Averaging \(e_i(h,hz)\) over \(h\) gives a constant plus \(p_i z\). In the decision channel only the coefficient \(j\) of \(r_A r_B\) survives multiplication by both independent switches and averaging. Thus
\[
 \mathbb E[\ell_A\ell_B D\mid k_A,k_B,x,y]=W k_A k_B,\qquad
 \boxed{C_D=2\sqrt2\,W V\cos(\delta-\delta_*) .}
\]
This is one decision fringe. The quantum correlation, its clock-controlled phase, and the two-role perceptual crossover all govern its amplitude at the chosen settings.

For a numerical prediction, suppose independent calibration gives \(p_A=p_B=0.94,\ j=0.96\). For example, the symmetric tables \(e_i=0.94\,hb,\ d=0.96\,a b'\) would do; main effects and fixed response biases need not be exactly zero. The full prediction is **\(C_D\simeq2.35\)**. These behavioral numbers are conditional, not universal psychophysical constants. One could preregister calibration tolerances of \(\pm0.01\) on each coefficient and on \(V\), giving a full range of roughly \(2.25\)–\(2.46\) before test-sample error. If the calibration requirements are not met, the numerical demonstration is not ready. If they are met, a precise \(C_D\) near zero, for instance, counts against the package. The decision rule does not enforce \(j\), much less \(p_A p_B\): if the people always agree to say SAME there is no fringe.

### One trial and its logs

The humans are in separate booths at \(O\). Use buffered trial IDs so that packet timing is not a stimulus. The table uses \(t\) only to specify spacetime locations/scheduling; each instrument logs its proper clock.

| Event | Where and when | Knowledge, action and log |
|---|---|---|
| Schedule | \(O\) emits ID-tagged gate markers at beacon readings \(B_n,B_n+T\). | No \(x,y,k\) needed. Log actual emission times. The pipeline schedule is known in advance. |
| Prepare | Inner-system source and \(Q_A,Q_B\), herald and corrections completed before the ID's sensing gate. | Ready flags and basis records are committed before settings. Unheralded attempts are logged as attempts, not selected by later results. The people know nothing about the pair. |
| Evolve | On each orbit, first marker reception through second marker reception. | Gate on/off locally; log both reception and field-edge times, field monitors, orbit/attitude, and parking of the memory. Only local elapsed times are immediately available. |
| Measure | On each orbit in a scheduled short window at common \(t_M\), after the later gate end (e.g. 10 s margin). | Fresh independent local \(x\) or \(y\), rotate/read spin, lock \(k_i\), transmit by classical packet. Log random-choice, rotation, readout and transmission times. Neither instrument can know the other fresh choice or output then. Synchronization to \(10\) ms and choice-to-result windows \(<10\) ms suffice: even the radial separation is \(8m\), over \(3.9\) light-seconds. Assign a prespecified independent bit on a failed heralded readout, flag it, do not discard it. |
| Deliver | At \(O\), buffered display start \(U_n\) after **both** receptions. | Siloed controller draws the independent switches/tints, drives each pad from its own packet. Log arrival times, settings in sealed storage, encoder seeds, haptic cues, actions and displayed samples. Each person sees only their own patch and feels their own probe. Rest and exploration occupy the first 5 s. |
| Private commitment | Both booths by \(U_n+7\) s. | Each commits one estimate; timestamp and lock before either is disclosed. A timeout uses a previously registered standing estimate and is flagged. |
| Communication and verdict | \(O\), after closure of both commitments until \(U_n+16\) s. | Exchange just the two locked estimates. Each proposes SAME or DIFFERENT; both see the proposals and may revise once. No free signalling of raw movies, probe orders or confidence. Identical final ballots bind; otherwise use the ballot of the trial's balanced, independently designated tie-breaker, by prior joint agreement. A missing revision retains the proposal, with a standing ballot for a missed proposal. Log exchanges, ballots, deadlines, tie resolution and **one** \(D\). No trial-by-trial correctness feedback. |

Thus the participants can deliberately concur or dispute a verdict; the electronics never substitute a comparison of the private bits for their ballots. The first scheduled place for merging the two instrument logs is \(O\) at the **later** of the two packet arrivals, in the intersection of the future light cones of the readouts. The first complete record there additionally requires the verdict and receipt of the booth logs. Blind the people and trial supervisor to settings, polarity switches, instrument outputs and geometric phase prediction; unseal ID joins for analysis after decisions are immutable.

Randomize settings, switches, tint signs and guided probes independently as specified. Balance booth/button conventions and tie priority, prevent leakage by sound or latency, and interleave blinded known-input checks for drift. Use separate storage/readout tomography, field-off and gate-length checks, time transfer, and independent speed and radius surveys; do not tune \(\delta_*\) to maximize the decision contrast. Check the raw \(k\) Bell pattern as an apparatus diagnostic. Estimate each \(M_{xy}\) by the mean switched **actual verdict** in its setting cell, without conditioning on agreement, private correctness, or a successful discussion. For balanced independent trials the standard error of the sum is at most \(4/\sqrt N\) (\(0.02\) for \(40{,}000\) trials); allow for calibration uncertainty and use blocks for dyad/session dependence. Test stability over sessions rather than treating fatigue drift as additional clock physics.

### Necessity check

Let \(C_*=2\sqrt2 W V\) and \(c_*=WV/\sqrt2\). In setting order \(00,01,10,11\) the full switched decision means are \(c_*(+,+,+,-)\). For the perceptual reductions below, keep *all* displays, actions, report options, and the fitted dyadic ballot channel. A specified quality-only code can use passive tint matches and a fixed response bias but has no access to the phase of uptake relative to the hidden action. On the matched probe ensemble its mean is \(e_i^Q(h)\). A specified manner-only code retains signed active transfer, but no reference tint comparison; its mean is \(e_i^M(b)\). Freeze the one-argument tables, for example by averaging the independent calibration tables over the unavailable sign. Even arbitrary fixed biases in these tables cannot give a nonzero \(p_i\). These are constrained reductions, not definitions of all possible quality or manner theories.

| Ingredient | Replacement and what is fixed | Same \(C_D\): full vs replacement | Difference in the log |
|---|---|---|---|
| QM | Classical common uniform equatorial rotor angle, locally advanced through the same GR angles. Each analyzer reads the sign of its projected rotor; mix in independent noise fraction \(1-V\). Keep timings, encoders and people. | \(C_*\simeq2.35\) vs \(2WV\simeq1.66\). More generally a measurement-independent Bell-local source has \(\lvert C_D\rvert\le 2\lvert W\rvert\) with these fixed downstream channels. | The rotor correlation before noise is \(1-2|\theta|/\pi\) for wrapped relative angle \(\theta\in[-\pi,\pi]\), by counting opposite-sign projections. The three positive and one negative entries have magnitude \(V/2\) in \(k_Ak_B\) and \(WV/2\) in the switched verdicts, not \(V/\sqrt2\) and \(c_*\). The spacelike Bell test is on \(k\); communicating humans alone do not constitute a Bell test. |
| GR | Calibrated flat clock model \(F\) above, same quantum source, axes, local speeds, marker delays, local gaps and display/decision channels. | \(C_*\) vs \(C_*\cos(25\pi/2)=0\). The potential-lapse rival instead gives about \(-0.62 C_*\). | The two gate-duration logs give a different differential elapsed time. With flat rates the switched verdict entries are \(c_*(+,-,-,-)\): in particular \(01,10\) change sign. The raw spin correlations rotate likewise; the pad classification law given the delivered stimulus does not change. |
| Adjectival role | Use \(e_i^M(b)\) (manner only), still recording a private type estimate and joint ballots. Same signed chromatic transfer, hardware and decision rule. | \(C_*\) vs \(0\). | At fixed \(b\), reversing the rest tint no longer reverses the tendency of the private estimate as in the full crossover. The \(k\) fringe persists but **all four** switched verdict means vanish. |
| Adverbial role | Use \(e_i^Q(h)\) (quality only), including the matched-movie single-color-code/bias account. Same actions, stimuli, reports and decision rule. | \(C_*\) vs \(0\). | At fixed rest match the counterphase movie comparison no longer reverses the tendency of the private estimate. Again the \(k\) fringe persists and all four switched verdict means vanish. |

The last two predictions differ in *which matched local comparison fails*, even though their primary contrasts coincide. In neither case is a missing column the evidence.

### What this experiment does NOT establish about consciousness

The necessity is that of two **operational roles in a restricted bridge**: reference polarity and signed uptake relative to sampling must jointly affect classification to transmit this fringe as predicted. A broader single code, for instance one encoding “strengthens on push,” could reproduce the behavior. Explicit post-perceptual inference from hue memory and proprioception could also reproduce it. Nor does rejecting the calibrated clock or rotor rival uniquely axiomatize GR or QM.

In particular, if “has redness” and “senses redly” are just alternative descriptions of the whole same episode, **no observable differs under that redescription**. Formally, relabel an episode \(E\) by \(E'=f(E)\) bijectively, push its conditional distribution forward by \(f\), and compose the report/choice kernel with \(f^{-1}\). Integrating that kernel gives exactly the original \(P(k,r_A,r_B,D\mid s)\). The two reductions in the table remove functional sensitivities; they do *more* than exchange those descriptions. The literal necessity of either phenomenal vocabulary, let alone two distinct phenomenal constituents, remains untestable this way. No step requires experience to collapse a state or gravitation to generate an experience.