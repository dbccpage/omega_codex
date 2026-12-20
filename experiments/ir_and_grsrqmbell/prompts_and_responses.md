# Kimi Research Responses

## Prompt 1 — Two Ships: Canonical Experimental Specification

- Model: `nvidia/nemotron-3-ultra-550b-a55b`
- Request parameters: {"temperature": 1, "top_p": 0.95, "chat_template_kwargs": {"enable_thinking": true}}
- Max tokens: 16384

### Input

Derive the solutions to the following problems using CONTEXT starting on line 54 of this document.
Solve OP-3.5, then OP-06 and then OP-07 until you complete OP-10, then return your results:

#### OP-3.5 — Close OP-05

- **General joint gravitational–quantum obstruction:** **NOT DERIVED.**
- **Bounded compatibility theorem:** proved for $\mathcal J_Q$ and $\mathcal J_{\rm NS}$ under their exact membership conditions.
- **Smallest general counterexample when only no-signaling is demanded:** the PR table, which is compatible with $\mathcal J_{\rm NS}$ but not $\mathcal J_Q$.
- **Tidal-label residuals:** can obstruct $\mathcal J_0$ or a specified $\mathcal J_\delta$, but do not by themselves establish backreaction or quantized geometry.

#### OP-06 — Restore and close the original stationary $(R,S,W)$ problem

- **Exact question:** For finite directed graphs of maps $F_{ij}(x)=R_{ij}x+b_{ij}$ with $R_{ij}=a_j/a_i$, what are necessary and sufficient conditions for an original $(R,S,W)$ realization, including origin gauge, slope holonomy, relay order, and quadratic-signature demands?
- **Existing prerequisites:** Core Part I; the affine-cycle algorithm from the reviewed OP-01, used only as an algorithmic analogy.
- **Desired theorem or counterexample:** A finite realization algorithm returning $(a_i,S_{ij},W_{ij})$, the complete gauge group, quadratic signature, or a minimal failure certificate.
- **Acceptance criterion:** Exact examples covering a complete graph, an incomplete four-cycle, $R_{ij}R_{jk}R_{ki}\ne1$, a hidden-null quadratic obstruction, and a relay-order violation. The width-based $(R,S,W)$ substitution is not accepted.

#### OP-07 — Minimal directional record separating inertial and twirled trajectories

- **Exact question:** What smallest camera/bearing record distinguishes the inertial realization of OP-02 from its twirled noninertial interpolation with identical $r(t)$ and $\tau(t)$?
- **Existing prerequisites:** OP-02 and the corrected acceleration formula above.
- **Desired theorem or counterexample:** A finite directional certificate or a proof that only a particular class of continuous bearing data suffices.
- **Acceptance criterion:** An explicit bearing sequence $\widehat{\mathbf n}_\theta(s(t))$ contrasted with the inertial bearing, including the exact sampling points and a proof that all four scalar channels remain unchanged. Any acceleration computation must use the corrected formula.

#### OP-08 — Minimum-cardinality real/complex/GPT discrimination experiment

- **Exact question:** What is the smallest total number of preparation, measurement, and composition procedures needed to distinguish rebit, complex-qubit, and general no-signaling realizations?
- **Existing prerequisites:** OP-04, the three-MUB table, and the states $\rho_0,\rho_1$ witnessing failure of real-quantum local tomography.
- **Desired theorem or counterexample:** Minimum procedure counts for each separation, with explicit finite tables and realizations or impossibility proofs.
- **Acceptance criterion:** Separate certificates for local two-level geometry and for composition. The solution must state explicitly that local tomography alone does not force complex quantum mechanics.

#### OP-09 — Calibration-invariant residual for tidal-tagged coherent trials

- **Exact question:** Which residual computed from at least three tidal preparations is invariant under the admitted phase and tidal-label reparametrizations and identifies cross-dependence within a stated bounded-drift class?
- **Existing prerequisites:** OP-05, calibrated $\phi_\pi^{\rm corr}$, and the exact $\mathcal J_0/\mathcal J_\delta$ obstructions.
- **Desired theorem or counterexample:** A gauge-invariant residual with an identifiability theorem, or a proof that no such residual exists without further calibration.
- **Acceptance criterion:** An explicit formula, its transformation law, and exact models showing when drift can and cannot be excluded. Unbounded drift must remain a countermodel to mechanism identification.

#### OP-10 — One-loop transport/phase joint discriminator

- **Exact question:** On one closed two-path loop, what is the smallest joint record consisting of a transported-direction mismatch and a coherent-phase table that distinguishes metric transport from fixed flat transport and from arbitrary channel drift?
- **Existing prerequisites:** OP-03’s holonomy criterion and OP-05’s calibrated phase records.
- **Desired theorem or counterexample:** A joint prediction linking the transport commutator to a phase residual, or a record-equivalence model reproducing both records with a flat background and adjustable transport/channel laws.
- **Acceptance criterion:** One explicit loop with $K_{\alpha\beta}\ne I$, fixed quantum channel, and exact phase predictions, together with the flat fixed-transport and adjustable-transport alternatives. The result must state whether anything beyond kinematic compatibility—and in particular backreaction—has actually been identified.

## CONTEXT

### 1. Purpose and evidential conventions

This document specifies the experimental world used by `projection_obstruction_physics_core.md`. It is intended to be reproducible without the historical documents.

Two record types are distinguished:

- **[S] Stipulated record:** an exact finite observation or preparation stipulated for an experiment. It is not asserted to be laboratory data.
- **[M] Model-generated record:** data calculated inside an explicitly admitted benchmark, such as flat Minkowski or Rindler geometry. A benchmark supplies countermodels, not premises for an operational reconstruction.

No numerical table below is claimed to be an independently performed physical experiment.

The following are never silently privileged:

- a clock over the person or sandwich;
- a ledger row index over physical time;
- a camera-cell number over a calibrated angle;
- a signal channel over a universal propagation law;
- a radar midpoint over an observed simultaneity relation;
- a mathematical coordinate over an external spacetime container.

## 2. Participants, equipment, and common record format

### 2.1 Ships and additional participants

Ships $A$ and $B$ are present throughout. Ship $C$, a relay station, a material probe, or a paired-outcome source is introduced only when required. Repeated preparations of $A$ and $B$ may replace additional ships only under an explicit cross-run identification demand.

Each ship carries:

1. **Clock $C_X$:** produces distinguishable repeatable marks.
2. **Person $P_X$:** supplies independently calibrated biological changes, such as heartbeats or aging stages.
3. **Sandwich $S_X$:** supplies independently calibrated chemical changes, such as decay stages or consumption marks.
4. **Cameras:** record images and detector-cell identities. Cell identity is hardware data, not an angle.
5. **Transmitter, receiver, and reflector/transponder:** emit, receive, and return identifiable signals. A transponder may have a nonzero, possibly variable, programmed delay.
6. **Ledger:** stores all records without requiring a global order.
7. **Released test objects and contact sensors:** added when local forcing is tested.
8. **Camera-mount encoders, hull fiducials, gyros, and internal opposite-loop signal circuits:** added only when camera motion or rotation must be distinguished.
9. **Local calibrated baselines and crossing fiducials:** added for material-probe speed comparisons.
10. **Paired-outcome apparatus:** added for setting/outcome experiments.
11. **Two-path recombination and phase apparatus:** added for interference experiments.

### 2.2 Local ledger rows

A local row may contain

$$
(\text{run},\ \text{ship},\ \text{row},\ \text{preparation},\
c,h,s,\ \text{camera records},\ \text{signal records},\
\text{setting/outcome records}),
$$

where $c,h,s$ are clock, person, and sandwich marks. The row index is a bookkeeping device. A coincidence means occurrence in the same local row or at the same locally identified contact event; it is not global simultaneity.

A signal identifier contains

$$
(\text{run},\ \text{channel},\ \text{emitter},\ \text{serial},\
\text{emission row},\ \text{relay history}).
$$

A reception record must identify the received signal, the receiving row, and any known transponder delay. Multiple receptions of one emission are retained as a relation, not collapsed into a function.

### 2.3 Information classes

For each experiment, the following are separately listed:

- local records available to each participant;
- records exchanged or later shared;
- information deliberately forgotten by a proposed compression;
- information unavailable to each participant;
- admitted operational and model assumptions;
- alternative explanations compatible with the same records.

---

## EXP-01 — Local processes, coincidence, ordering, and repetition

**Participants and operations.** $A$ and $B$ independently count clock, person, and sandwich repetitions. No cross-ship comparison is initially allowed.

**Stipulated observations and local records [S].** One ledger on $A$ contains:

| Row | Clock $c$ | Heartbeat $h$ | Sandwich stage $s$ |
| ---: | ---: | ---: | --- |
| 1 | 1 | 1 | fresh |
| 2 | 2 | 2 | fresh |
| 3 | 3 | 2 | stale |
| 4 | 4 | 3 | eaten |

A repetition protocol may compare operation words such as $\sigma_C^p$ and $\sigma_S^q$ at common local marks.

**Shared or exchanged records.** None initially. Complete ledgers may later be compared without imposing a common time coordinate.

**Experimental demand.** Preserve local coincidence, local record order, process ratios, and any disagreement among independently calibrated processes. Determine whether repetition comparisons support a common additive arithmetic.

**Information deliberately forgotten.** Mechanisms of the three processes, absolute durations, and any proposed privileged “true time.”

**Information unavailable.** The remote ship’s internal state, whether any process is intrinsically uniform, and exact real-valued ratios from finitely many comparisons.

**Admitted assumptions.** Stable event identity, reliable inscription, well-defined local coincidence, and repeatable process steps where repetition is invoked. No-crossing and Archimedean demands are separate, explicitly tested idealizations, not finite-record theorems.

**Alternative explanations.** Clock drift, sleep or tachycardia, nonuniform sandwich decay, different local units, or a common scaling of all local processes. Agreement between person and sandwich can isolate the clock as an outlier but does not identify a physical cause.

---

## EXP-02 — Emission, reception, reflection, identification, and reciprocal observation

**Participants and operations.** $A$ emits $\alpha_1$; $B$ receives and either immediately reflects it or returns it after a declared transponder delay. Cameras on both ships retain their reciprocal image streams.

**Stipulated observations and local records [S].**

- $A$: emission $\alpha_1$ at $a_1=1$; return at $a_2=5$.
- $B$: reception at $b_1=10$; immediate reflection at $b_1=10$ in the passive case, or retransmission at $b_2=11$ in the active-transponder case.
- Signal arrows: $a_1\to b_1$ and $b_1\to a_2$, with the delayed case replacing $b_1$ by $b_2$ on the return arrow.

**Shared or exchanged records.** Emission/reception matchings and later camera ledgers. No remote event between $a_1$ and $a_2$ is supplied to $A$.

**Experimental demand.** Determine what a round trip establishes about remote ordering and what it does not establish about remote simultaneity.

**Information deliberately forgotten.** External trajectories, propagation media, distances, and any externally supplied timing of $b_1$.

**Information unavailable.** To $A$: which event on $B$, if any, should be called simultaneous with an intermediate row such as $a=3$. To $B$: $A$’s unshared intermediate rows.

**Admitted assumptions.** Reliable signal identification, recorded emission before corresponding reception, and acyclicity if signal arrows are used to form a partial order. Immediate reflection is a separate protocol from transponder retransmission.

**Alternative explanations.** Different remote process rates, transponder latency, propagation-channel delay, or alternative radar simultaneity conventions. The defensible echo bound is $a_1\prec b_1\prec a_2$ when the causal arrow assumptions are admitted; a unique remote simultaneity assignment is not observed.

---

## EXP-03 — Stationary and nonstationary comparison, calibration, and comparator disagreement

**Participants and operations.** $A$ emits equally spaced pulses and records returns; $B$ performs the reciprocal protocol. Clock, person, and sandwich intervals are recorded at every emission and return.

**Stipulated observations and local records [S].**

Stable table:

| $n$ | Emission $a_n$ | Return $a'_n$ | Delay $a'_n-a_n$ |
| ---: | ---: | ---: | ---: |
| 1 | 0 | 4 | 4 |
| 2 | 2 | 6 | 4 |
| 3 | 4 | 8 | 4 |
| 4 | 6 | 10 | 4 |

Nonstationary table:

| $n$ | Emission $a_n$ | Return $a'_n$ | Delay $a'_n-a_n$ |
| ---: | ---: | ---: | ---: |
| 1 | 0 | 4 | 4 |
| 2 | 2 | 8 | 6 |
| 3 | 4 | 12 | 8 |
| 4 | 6 | 16 | 10 |

In a separate calibration example, unit emission intervals give $k_{AB}=3$ and $k_{BA}=2$. Another unit-choice example gives $k_{AB}=2$ and $k_{BA}=1/2$.

**Shared or exchanged records.** Directed emission/reception maps, finite interval ratios, local process ratios, and reciprocal radar records.

**Experimental demand.** Compare intervals, test stability, calibrate common units where justified, and preserve disagreements among comparators.

**Information deliberately forgotten.** The remote clock unit and any decomposition of delay into distance, motion, channel latency, and transponder latency.

**Information unavailable.** Whether $K=1$ by itself certifies stationarity, whether a channel is reciprocal, and whether all untested processes share a common rate.

**Admitted assumptions.** Affine directed maps only over records where affinity has been tested. Common calibration only when the corresponding process-ratio identities hold. Radar midpoint coordinates, if used, are conventions.

**Alternative explanations.** Receding or approaching motion, changing channel delay, active transponder programming, noninertial interpolation, local clock drift, or common scaling of all tested local processes.

---

## EXP-04 — Directed affine maps, reciprocal records, closed loops, and relays

**Participants and operations.** $A$, $B$, and optionally $C$ or repeated preparations of $A,B$. Directed maps $F_{ij}$ are composed along actual signal paths and compared with direct paths.

**Stipulated observations and local records [S].** In an affine single-channel model,

$$
F_{ij}(x)=R_{ij}x+b_{ij}.
$$

A three-configuration example uses symmetric records $S_{12}=3$, $S_{13}=4$, $S_{23}=5$, and alternative antisymmetric loop records

$$
\Omega_{123}\in\{0,1,2,3\}.
$$

Direct and relayed maps are retained separately. On an incomplete four-cycle, the quantity $W_{12}+W_{23}+W_{34}+W_{41}$ is retained even though no triangle exists.

**Shared or exchanged records.** All directed maps used in a comparison, their domains, relay histories, loop compositions, and reciprocal delays.

**Experimental demand.** Reconstruct symmetric and antisymmetric comparison readouts, test path dependence, and compare direct with relayed signals.

**Information deliberately forgotten.** Intermediate comparisons in an endpoint-only compression, local clock origins, and channel identities when a single-channel model is imposed.

**Information unavailable.** Whether an unrecorded relay exists, whether all cycles are triangle-generated, and whether relay dominance holds without being tested.

**Admitted assumptions.** Exact slope consistency $R_{ij}R_{jk}=R_{ik}$ for the normalized affine model, common process calibration for numerical $R_{ij}$, and single-channel maps. The relay-dominance inequality is an additional experimental demand.

**Alternative explanations.** Non-Archimedean process arithmetic, nonexact rate groupoids, multipath propagation, nonstationarity, channel-dependent maps, or pairwise back-reaction between preparations.

---

## EXP-05 — Cameras, detector cells, rotation, and directional observations

**Participants and operations.** $A$ tracks $B$ while retaining camera identity, timestamp, detector cell $q$, and process mark. Optional camera-pose, hull-attitude, gyro, and opposite-loop records are added.

**Stipulated observations and local records [S].** Four model classes can generate the same sequence $q_1,q_2,q_3$:

1. transverse relative motion;
2. ship rotation;
3. camera-mount motion;
4. subpixel motion that crosses, or fails to cross, a cell boundary.

**Shared or exchanged records.** Image streams, cell identities, calibration tables, camera-to-hull pose, hull attitude, and range history when available.

**Experimental demand.** Determine what follows from cell equality and inequality, and what additional records distinguish the four cases.

**Information deliberately forgotten.** Pixel addresses in an earlier scalar compression, exact angular footprints, and unrecorded camera motion.

**Information unavailable.** Exact directions, angular displacement from cell changes alone, absolute motion, and transverse speed from bearing change alone.

**Admitted assumptions.** Stable detector hardware for cell-identity comparisons. Angular comparison requires optical calibration and camera orientation. Finite rotation and acceleration readings are resolution-bounded.

**Alternative explanations.** Source motion, hull rotation, mount motion, calibration drift, or finite-resolution artifacts. Camera-to-hull pose distinguishes camera motion from hull rotation; hull attitude or internal loop records are then needed to distinguish rotation from source bearing change; range is additionally required for transverse speed.

---

## EXP-06 — Supported accelerated preparation and optical-delay distortion

**Participants and operations.** Supported ships compare clocks, people, sandwiches, and signal delays. The numerical record is a Rindler benchmark, not an operational observation.

**Stipulated observations and local records [M].** In the benchmark

$$
ds^2=-(1+gx)^2dt^2+dx^2,\qquad N(x)=1+gx,
$$

fixed-$x$ processes satisfy $d\tau_i=N_i\,dt$. With $x_A=0$, $x_B=L$,

$$
T(L)=\frac{2}{g}\ln(1+gL)
=2L-gL^2+\frac{2}{3}g^2L^3+O(L^4).
$$

**Shared or exchanged records.** Affine clock-comparison maps, normalized delay tables, local proper delays $N_A T_{AB}$ and $N_B T_{AB}$, and ruler-separation records if admitted.

**Experimental demand.** Reproduce unequal clock comparisons, local process agreement, stationary affine maps, a symmetric normalized delay table, and a negative quadratic residual without curvature.

**Information deliberately forgotten.** The distinction between ruler distance and optical or normalized-delay distance.

**Information unavailable.** Curvature, tidal deviation, or a unique physical interpretation of the residual.

**Admitted assumptions.** Rindler geometry only as a flat countermodel, with $N_A=1$ for the displayed expansion. Raw local proper delays are not asserted to be symmetric.

**Alternative explanations.** Flat acceleration, position-dependent lapse, optical distortion, ruler/optical conflation, or genuine curvature in a different model.

---

## EXP-07 — Release, local free fall, and transverse inertial flyby

**Participants and operations.** Both ships release internal test objects and propulsion, then exchange signals and camera records.

**Stipulated observations and local records [S,M].** Internal test objects remain at rest relative to the cabins to instrument resolution. In a flat benchmark, $A$ rests at the origin and $B$ moves on $(x,y)=(vt,b)$. The exact directed comparison is

$$
F(\tau)=\gamma\tau+\sqrt{\gamma^2v^2\tau^2+b^2}.
$$

For $v=3/5$, $\gamma=5/4$, $b=3$,

$$
F(\tau)=\frac54\tau+\frac34\sqrt{\tau^2+16},
$$

and at $\tau=-4,0,4$ the values are $-5+3\sqrt2$, $3$, and $5+3\sqrt2$.

**Shared or exchanged records.** Full directed signal maps, round trips, camera cells, and local accelerometer records.

**Experimental demand.** Test whether local unforcedness implies affine mutual comparison and determine what scalar round trips forget.

**Information deliberately forgotten.** Arrival direction, handedness, image orientation, and trajectory components in a scalar-only compression.

**Information unavailable.** Exact zero proper acceleration, absence of tides, and uniqueness of the trajectory from scalar delays.

**Admitted assumptions.** Flat inertial geometry only for the numerical benchmark; finite accelerometer resolution for operational claims.

**Alternative explanations.** Flat transverse motion, a forced radial trajectory with the same range history, rotation, or propagation-channel effects.

---

## EXP-08 — Separation, reunion, and unequal accumulated histories

**Participants and operations.** Ships separate and reunite. Clocks, people, sandwiches, cameras, resets, replenishments, and preparation changes are inspected.

**Stipulated observations and local records [S].** At reunion, $A$ records one year of internal changes and $B$ one hour: the occupant and sandwich records agree with each ship’s own clock. A second benchmark has two preparations with the same endpoint comparison factor $1$, but accumulated clock records $\tau_A=5$, $\tau_B=4$ in one preparation and equal accumulated records in the other.

**Shared or exchanged records.** Both complete local histories, reciprocal camera streams, reunion coincidences, process interventions, and cumulative increments.

**Experimental demand.** Reconcile unequal histories without an external time container, and determine whether endpoint directed factors determine reunion discrepancies.

**Information deliberately forgotten.** The black-hole label, distances, trajectories, and all external geometric descriptions.

**Information unavailable.** A privileged global duration, intermediate comparison maps from endpoint totals alone, and process rates from final preparations alone.

**Admitted assumptions.** Stable process identities and calibrated local increments. Resets, replenishment, and other jumps must be retained when present.

**Alternative explanations.** Different path histories, process-preparation histories, discrete interventions, or common local rescaling. Unequal path durations obstruct a single unit-speed endpoint potential, not the consistency of the records.

---

## EXP-09 — Initially comoving preparations and tidal comparisons

**Participants and operations.** $A$ and $B$ are released with acceleration, rotation, and relative radial/transverse motion bounded by instrument resolution. Preparations are repeated at different separations and directions.

**Stipulated observations and local records [S].** The illustrative response table is summarized by

$$
R(x,y,z)=(2x+y,\ x,\ -z).
$$

It includes

$$
R(1,0,0)=(2,1,0),\quad
R(0,1,0)=(1,0,0),\quad
R(0,0,1)=(0,0,-1),
$$

with sums, differences, and scalings used to test additivity. A separate scalar record gives squared separations $(q_0,q_1,q_2)=(4,4,1)$ at three equally spaced protocol times.

**Shared or exchanged records.** Ranging, camera direction, local acceleration and rotation bounds, preparation labels, and all repeated response tables.

**Experimental demand.** Test the flat initially comoving continuation, determine whether one scalar tidal comparison suffices, and construct finite flat-model obstructions.

**Information deliberately forgotten.** Transverse response components in a scalar contraction, and unrecorded preparation or calibration differences.

**Information unavailable.** Exact zero initial velocity, exact zero acceleration, a unique tidal interpretation, or the full curvature tensor.

**Admitted assumptions.** A stated simultaneity/comparison protocol for $q$, common fixed calibration, and linear response only after sums and scalings have tested it. Three independent preparations determine a linear vector response; six are required for a general symmetric scalar quadratic response.

**Alternative explanations.** Residual initial velocity, hidden force, noninertial timing, calibration drift, optical warping, or curvature. The displayed $q$ record has second difference $-3$ and rejects the stipulated flat inertial model, not every flat force/clock representation.

---

## EXP-10 — Large relative motion, material probes, and sequential relays

**Participants and operations.** Ships measure one another and a material probe using local baselines $D$ and crossing timestamps. A third ship or repeatable preparation supplies sequential collinear comparisons.

**Stipulated observations and local records [S,M].** A material-probe example uses

$$
v=\frac35,\qquad u=\frac35,\qquad w=\frac{15}{17},
$$

so ordinary addition predicts $6/5$, not $15/17$. In a reciprocal collinear signal example, $\beta=3/5$ gives $k=2$ in both directions. Two sequential preparations give

$$
k_{AB}=2,\qquad k_{BC}=2,\qquad k_{AC}=4,
$$

and hence

$$
\beta_{AC}=\frac{4^2-1}{4^2+1}=\frac{15}{17}.
$$

**Shared or exchanged records.** Local crossing timestamps, baseline calibrations, directed signal marks, and the distinction between an actual sequential relay and a direct $A\to C$ signal.

**Experimental demand.** Defeat additive velocity comparison and identify the smallest composition readout that works for sequential relays.

**Information deliberately forgotten.** Channel type, propagation medium, directional components, and any assumption that direct triangle comparisons equal relay products.

**Information unavailable.** A universal propagation bound from finitely tested probes and channels.

**Admitted assumptions.** Reciprocal collinear inertial preparations for the numerical signal example and channel independence only where tested. One-way speeds require a synchronization convention.

**Alternative explanations.** Galilean composition, a bounded law restricted to one probe sector, channel-dependent propagation, preferred-frame models, or nonstandard synchronization.

---

## EXP-11 — Direction-dependent composition and attitude

**Participants and operations.** Ships undergo ordered noncollinear preparations while camera and internal directional records are retained.

**Stipulated observations and local records [M].** Two $90^\circ$ rotations about $x$ and $y$ act on $n_0=e_z$:

$$
P_yP_xn_0=-e_y,\qquad P_xP_yn_0=e_x.
$$

With camera reference $c=e_z$, both scalar projections $c\cdot n$ vanish.

**Shared or exchanged records.** Ordered preparation labels, directional vectors or attitude frames, camera pose, and resulting internal directions.

**Experimental demand.** Determine whether scalar comparison factors retain order-dependent directional distinctions and identify the minimal directional lift.

**Information deliberately forgotten.** Vector attitude and preparation order in a scalar-only record.

**Information unavailable.** A physical Wigner rotation or Thomas precession from matrix noncommutation alone, without an attitude observation.

**Admitted assumptions.** The stipulated rotation or boost model for arithmetic. One direction requires a vector record; transport of a laboratory requires an oriented frame.

**Alternative explanations.** Camera movement, hull rotation, coordinate-map noncommutation, or an actual measured attitude transport.

---

## EXP-12 — Bell settings, outcomes, and context-dependent finite tables

**Participants and operations.** A source supplies paired carriers. $A$ independently selects $x\in\{0,1\}$ and $B$ selects $y\in\{0,1\}$. Outcomes $a,b\in\{0,1\}$ are recorded. Records are later joined by trial identity.

**Stipulated observations and local records [S].** Local rows are $(k,\tau_{A,k},x_k,a_k)$ and $(k,\tau_{B,k},y_k,b_k)$. The shared count table is $N(x,y,a,b)$, with sixteen nonnegative integer entries.

For each setting pair, PR-compatible pairs satisfy $a\oplus b=xy$. The isotropic family has probabilities

$$
p_\eta(a,b\mid x,y)=
\begin{cases}
(1+\eta)/4,&a\oplus b=xy,\\[2pt]
(1-\eta)/4,&a\oplus b\ne xy.
\end{cases}
$$

Thus $\eta=1$ is the PR table, $\eta=3/4$ gives full-support counts $(7,1,1,7)$ or $(1,7,7,1)$ out of $16$, and $\eta=3/5$ gives full-support counts $(4,1,1,4)$ or $(1,4,4,1)$ out of $10$. All one-party marginals are $1/2$.

**Shared or exchanged records.** The reunited trial-paired table and any independently established spacelike-separation record.

**Experimental demand.** Decide whether four locally consistent context tables are marginals of one common nonnegative assignment $(a_0,a_1,b_0,b_1)$.

**Information deliberately forgotten.** Unchosen settings and all counterfactual outcomes in an ordinary empirical record.

**Information unavailable.** A joint sample of all four settings on one trial, setting independence of any hidden variable, a physical mechanism, and a Hilbert-space representation.

**Admitted assumptions.** Reliable trial pairing and setting/outcome identities. No-signaling is read from the tables. Setting independence and Bell-local factorization are additional assumptions for physical interpretation, not properties proved by the counts.

**Alternative explanations.** Contextual assignments, setting-dependent models, nonlocal models, signed weights, generalized probabilistic models, or quantum-realizable models where applicable. The PR table itself is not quantum-realizable in standard finite-dimensional quantum mechanics.

---

## EXP-13 — Observation weights, normalization, square roots, and signed residuals

**Participants and operations.** An analyst receives normalized and unnormalized observation weights and the full context tables of EXP-12.

**Stipulated observations and local records [S].** A simple table is $p=(1/4,1/4,1/2)$, with root coordinates $(1/2,1/2,1/\sqrt2)$. Signed PR reconstructions use the sixteen deterministic assignments, classified by whether they satisfy $m=1$ or $m=3$ PR constraints, eight assignments of each kind.

**Shared or exchanged records.** Complete weight tables, normalization conventions, and signed global tables where admitted.

**Experimental demand.** Verify exact $L^1$-to-$L^2$ numerical identities, test alternative lifts, and quantify the minimum negativity required for exact signed reconstruction.

**Information deliberately forgotten.** Signs, phases, contextual labels, and the distinction between positivity and linear marginal consistency.

**Information unavailable.** A unique signed minimizer for arbitrary tables, a canonical physical negativity, or new experimental information from square roots alone.

**Admitted assumptions.** The admissible class is normalized signed weights on the same sixteen assignments with exact contextual marginals.

**Alternative explanations.** Positive context-split lifts, separate tables, alternative root lifts, or entirely different representation classes.

---

## EXP-14 — Independent and correlated composition and sequential operations

**Participants and operations.** One lifted system is placed on each ship. Binary joint outcomes and sequential operations are recorded.

**Stipulated observations and local records [S].** Three joint tables have the same uniform local marginals:

- independent: every outcome has weight $1/4$;
- correlated: $++$ and $--$ each have weight $1/2$;
- anticorrelated: $+-$ and $-+$ each have weight $1/2$.

On two states, reset maps satisfy $R_1R_0=R_1$ and $R_0R_1=R_0$. On three states, the permutations $(01)$ and $(12)$ have different compositions in the two orders.

**Shared or exchanged records.** Full joint tables, operation words, preparations, and readouts.

**Experimental demand.** Preserve correlations, distinguish independent from correlated composition, and represent order effects without assuming linearity or phases.

**Information deliberately forgotten.** Joint correlations when only local marginals are retained, and intermediate operations in endpoint-only records.

**Information unavailable.** Entanglement, a unique tensor-product theory, or complex amplitudes from noncommutation alone.

**Admitted assumptions.** Bilinearity, product spanning, and local tomography only when a minimal tensor-product closure is claimed.

**Alternative explanations.** Classical joint probability tables, generalized probabilistic composition, quantum tensor products, or noninvertible semigroup models.

---

## EXP-15 — Interference, signed alternatives, and phase-sensitive records

**Participants and operations.** Two alternatives can be detected separately or recombined before detection with adjustable phase.

**Stipulated observations and local records [S].**

| Mode | Outcome weights |
| --- | --- |
| Separate | $P_A=1/2,\ P_B=1/2$ |
| Combined, $\phi=0$ | $P_0=1,\ P_1=0$ |
| Combined, $\phi=\pi$ | $P_0=0,\ P_1=1$ |
| Combined, $\phi=\pi/2$ | $P_0=1/2,\ P_1=1/2$ |

**Shared or exchanged records.** Preparation, path, recombiner, phase, and outcome tables.

**Experimental demand.** Distinguish adding separate weights from combining alternatives before readout, and determine when signs or a second real component are required.

**Information deliberately forgotten.** Sign or relative phase in the map $z\mapsto\|z\|^2$.

**Information unavailable.** Unique amplitudes, an absolute global phase, or a mandatory complex scalar field.

**Admitted assumptions.** Additive amplitude combination for the claimed model obstruction. Within that class, signed real amplitudes suffice for the $0,\pi$ rows, while the full table motivates a real two-component representation.

**Alternative explanations.** Contextual readouts, nonlinear wave models, real-plane amplitudes, complex notation, or other coherent models. Numerical records are stipulated, not consequences of the representation.

---

## EXP-16 — Joint relativistic, tidal, and quantum records

**Participants and operations.** Both ships carry the paired-outcome apparatus and undergo calibrated relative and tidal preparations. Local channels are tomographically calibrated in the model.

**Stipulated observations and local records [M].** A background tidal record is $\mathcal E=\operatorname{diag}(2\kappa,-\kappa,-\kappa)$. Depolarizing parameters are $p_A=1/5$, $p_B=1/4$, so $s=(1-p_A)(1-p_B)=3/5$. With $\phi=\pi/3$,

$$
P(a,b\mid Z,Z)=\frac14(1+ab\,s),
$$

giving $(2/5,1/10,1/10,2/5)$, and

$$
P(a,b\mid X,X)=\frac14(1+ab\,s\cos\phi),
$$

giving two entries $13/40$ and two entries $7/40$.

**Shared or exchanged records.** Proper-time and frame-transport records, tidal-preparation labels, local channel calibration, phase convention, and joint outcome tables.

**Experimental demand.** Test whether the relativistic and quantum record classes can be preserved simultaneously. If compatible, identify the weakest additional cross-dependence that could discriminate joint models.

**Information deliberately forgotten.** Tidal-preparation labels in an untagged quantum table, and all backreaction claims.

**Information unavailable.** A quantum-gravity observation, a general joint obstruction, or an exact quantum-matter/geometric dynamics.

**Admitted assumptions.** A classical relativistic background, valid local channels, and a shared phase calibration. A follow-up model may compare $M_0$: no residual tidal dependence after corrections, with $M_1$: $\phi_{\rm total}=\phi_{\rm SR}+\phi_{\rm frame}+\delta\kappa$.

**Alternative explanations.** Calibration drift, a common cause correlated with $\kappa$, semiclassical backreaction, or a new coupling. A positive or null follow-up constrains only the stated model and resolution.

---

## 3. Coverage map

- Local processes and ledgers: EXP-01–03.
- Cameras and reciprocal observation: EXP-02, EXP-05.
- Emission, reception, reflection, identification: EXP-02–04.
- Coincidence, local ordering, intervals, calibration: EXP-01–04.
- Stationary/nonstationary comparisons: EXP-03–07.
- Reunion and unequal histories: EXP-08.
- Direction and rotation: EXP-05, EXP-11.
- Free fall, acceleration, and tides: EXP-06–09.
- Multiple paths and additional participants: EXP-04, EXP-09–11.
- Bell and finite weights: EXP-12–14.
- Sequential operations, interference, and phase: EXP-14–15.
- Joint realization: EXP-16.

```

`projection_obstruction_physics_core.md`

```markdown
# Projection Obstruction: Physics Core

## 0. Status, notation, and reading rules

This document combines and audits the mathematical content of the four historical records. It is organized by dependency, not by the order of discovery.

Classifications:

- **PROVED:** a complete argument is given here.
- **CHECKED:** a finite calculation or explicit example is verified here.
- **CONDITIONAL:** the conclusion holds under stated assumptions.
- **ASSUMED:** an admitted operational or mathematical premise.
- **CONJECTURE:** a precise unresolved proposition.
- **REFUTED:** a counterexample defeats the stated claim.
- **NOT DERIVED:** the desired conclusion has not been obtained.

No claim is described as machine-checked. `CHECKED` refers only to arithmetic or finite enumeration displayed here.

### Unified notation

- $T_i$: ordered local mark set on ship $i$.
- $\sigma_{i,X}$: repetition map for process $X$ on ship $i$.
- $F_{ij}:T_i\to T_j$: directed physical signal map, with $i$ the emitter and $j$ the receiver. $F_{ji}$ is a different physical experiment, not generally $F_{ij}^{-1}$.
- $K_{ij}=F'_{ij}$ where differentiable; $\bar K_{ij}$ is a finite interval ratio; $\rho_{ij}=1/K_{ij}$ is the received-to-emitted frequency ratio.
- $R_i=F_{ji}\circ F_{ij}$: immediate-relay round-trip map.
- $L(m)$: scalar round-trip delay at radar midpoint $m$, where that convention is admitted.
- $R_{ij},S_{ij},W_{ij}$: multiplicative, symmetric, and antisymmetric stationary comparison readouts.
- $p_C$: nonnegative contextual observation table; $q$: signed global weights.
- $N(q)=\sum_{q_\lambda<0}|q_\lambda|$ and $\|q\|_1=1+2N(q)$ for normalized $q$.
- $S=E_{00}+E_{01}+E_{10}-E_{11}$: CHSH combination.
- GR metric signature is $(-,+,+,+)$. In the separate $1+1$ radar calculation, $Q=t^2-x^2$.
- $\mathcal N(z)=\|z\|^2$: squared readout of an amplitude record.

---

# Part I — Primitive comparison

## I.1 Records, witnessed distinction, coincidence, and ordering

**T-P-01 — Non-privilege and echo bounds. [PROVED as record algebra]**

A local ledger determines coincidences and a stipulated local record order; it does not select a privileged process. Two tables with the same row order can have different process increments, so order alone does not determine durations.

For a signal chain $a\to b\to a'$, admitted causal ordering gives

$$
a\prec b\prec a'.
$$

It does not identify a unique event on $A$ simultaneous with $b$.

**Admitted:** reliable event identity, local coincidence, signal identification, and acyclicity when a partial order is formed.

**Not derived:** global simultaneity, an external time, a manifold, or metric durations.

## I.2 Ordered repetitions and scalar arithmetic

**T-P-02 — Archimedean ordered-repetition representation. [CONDITIONAL]**

Let $G$ be a group of order-preserving bijections of a chain $(T,<)$. Demand:

1. **No crossing/free action:** if $h(x)=x$ for one $x$, then $h=\mathrm{id}$.
2. **Archimedean bound:** for $g,h>e$, there is $n\in\mathbb N$ with $g^n>h$.

Order $g\ge h$ when $g(x)\ge h(x)$ for every $x$. These demands make $G$ an Archimedean bi-ordered group. Hölder’s theorem then gives an order-preserving group embedding

$$
c:G\hookrightarrow(\mathbb R,+),
$$

unique after choosing a positive unit. On an orbit, coordinates may be defined by $h(x_0)\mapsto c(h)$. Ratios are recovered by iteration cuts, for example

$$
\frac{c(g)}{c(h)}
=
\sup\left\{\frac pq:h^p(x)\le g^q(x),\ q>0\right\}.
$$

Commutation follows in this setting; it need not be postulated separately.

**CM-P-01 — Non-Archimedean comparison group. [CHECKED]**

On $\mathbb Z^2$ ordered lexicographically, take

$$
\sigma(m,n)=(m,n+1),\qquad P(m,n)=(m+1,n).
$$

These maps commute and satisfy no crossing, but $\sigma^k<P$ for every finite $k$. A representation with $c(\sigma)=1$ would require $k<c(P)$ for every $k$, impossible in $\mathbb R$. A two-component lexicographic representation is exact; forgetting a component destroys witnessed order.

**Boundary.** Finite observations give only rational brackets and bounded no-crossing tests. Dense-orbit and completeness conditions are separate. Scalar arithmetic up to one unit choice is therefore a lift, not an observation of the continuum.

## I.3 Calibration and comparator disagreement

For process $X$ on two ships, define its cross-ship rate $R_{12}^{(X)}$ using the common ordered-repetition representation. Then

$$
\frac{R_{12}^{(X)}}{R_{12}^{(Y)}}
=
\frac{\rho_{XY}^{(1)}}{\rho_{XY}^{(2)}}.
$$

Consequently, one common cross-ship factor exists exactly when the corresponding internal process ratios agree on both ships. No clock needs to be privileged. Disagreement requires process-indexed rates rather than suppression of the discrepancy.

**CM-P-02 — Common scaling. [CHECKED]**

Uniformly rescaling every tested process on one ship leaves all internal ratios unchanged. Such scaling is invisible to the tested ensemble. It is not evidence for or against any particular physical cause.

## I.4 Directed comparison, echo invariants, and relays

**T-P-03 — Echo invariance and sequential composition. [PROVED]**

For affine directed comparisons, let

$$
k_{AB}=\frac{\Delta b}{\Delta a},\qquad
k_{BA}=\frac{\Delta a'}{\Delta b}.
$$

Under independent unit rescalings $a\mapsto\lambda a$, $b\mapsto\mu b$,

$$
k_{AB}\mapsto\frac\mu\lambda k_{AB},\qquad
k_{BA}\mapsto\frac\lambda\mu k_{BA},
$$

so

$$
K=k_{AB}k_{BA}=\frac{\Delta a'}{\Delta a}
$$

is unit-invariant and measurable from the emitter’s ledger.

Along an actual immediate sequential relay $A\to B\to C$,

$$
k_{AC}=k_{AB}k_{BC}.
$$

A direct $A\to C$ signal need not equal this product.

**Audit boundaries.**

- $F_{BA}\ne F_{AB}^{-1}$ in general; reciprocity is experimental.
- $K=1$ implies stationarity only within the specified affine stationary model, not for arbitrary histories or transponders.
- Statements such as $K>1$ meaning recession require the reciprocal collinear inertial model.

## I.5 Complete stationary $(R,S,W)$ presentation

Within a single-channel, exact-slope affine model,

$$
F_{ij}(x)=R_{ij}x+b_{ij},\qquad R_{ij}=\frac{a_j}{a_i}.
$$

Define

$$
d_{ij}=\frac{b_{ij}}{a_j},\qquad
S_{ij}=\frac{d_{ij}+d_{ji}}2,\qquad
W_{ij}=\frac{d_{ij}-d_{ji}}2.
$$

Then $S_{ij}=S_{ji}$, $W_{ij}=-W_{ji}$, and

$$
F_{ij}(x)=\frac{a_j}{a_i}x+a_j(S_{ij}+W_{ij}).
$$

Thus $(R,S,W)$ is lossless up to global scale and local clock origins. Origin shifts give

$$
W_{ij}\mapsto W_{ij}+h_j-h_i,
$$

while $R,S$ are unchanged. Cycle sums

$$
\Omega(\gamma)=\sum_{(i,j)\in\gamma}W_{ij}
$$

are origin-invariant. On a graph with $m$ edges, $n$ vertices, and $c$ components, $m-n+c$ independent cycle sums exhaust the origin-invariant $W$-content; triangles suffice only on triangle-generated graphs such as $K_n$.

**T-P-04 — Loop readouts and relay coupling. [PROVED]**

Reciprocal composition gives

$$
F_{ji}\circ F_{ij}(x)=x+2a_iS_{ij}.
$$

For a relay,

$$
E_{ijk}:=d_{ij}+d_{jk}-d_{ik}
=\Delta^S_{ijk}+\Omega_{ijk},
$$

where

$$
\Delta^S_{ijk}=S_{ij}+S_{jk}-S_{ik}.
$$

If the additional experimental demand of relay dominance in both directions is imposed, then

$$
|\Omega_{ijk}|
\le
\min\{S_{ij}+S_{jk}-S_{ik},\
S_{ij}+S_{ik}-S_{jk},\
S_{jk}+S_{ik}-S_{ij}\}.
$$

For EXP-04, $(e_1,e_2,e_3)=(2,4,6)$, so $|\Omega_{123}|\le2$. All four values $0,1,2,3$ have the same symmetric records but different relay interpretations. Degenerate symmetric comparison forces $\Omega=0$ under this extra demand; $\Omega=0$ does not imply degeneracy.

**Calibration boundary.** Under independent affine rescalings $\phi_i(x)=\alpha_i x+\beta_i$, $S,\Omega$ and quadratic readouts survive up to scale, but $R_{ij}$ can be erased. Common calibration is therefore an independent experimental ingredient, not a consequence of composition.

## I.6 Quadratic reconstruction from symmetric records

**T-P-05 — Exact bilinear lift. [PROVED]**

Given nonnegative symmetric comparisons $D_{ij}$, choose a reference $o$ and define

$$
B^{(o)}_{ij}
=
\frac{D_{oi}^2+D_{oj}^2-D_{ij}^2}{2}.
$$

The exact inverse is

$$
D_{ij}^2=B_{ii}+B_{jj}-2B_{ij}.
$$

Changing reference changes $B$ by congruence but leaves every recovered $D_{ij}$ unchanged.

For three distinct positive comparisons, the determinant has the exact factorization

$$
4\det B^{(1)}
=
(D_{12}+D_{13}+D_{23})
(D_{12}+D_{13}-D_{23})
(D_{12}+D_{23}-D_{13})
(D_{13}+D_{23}-D_{12}).
$$

Hence:

- $\det B=0$ corresponds to additive degeneracy;
- $\det B>0$ corresponds to strict triangle inequalities and forces two components in a sum-of-squares realization;
- $\det B<0$ obstructs every sum-of-squares realization, although a difference-of-squares realization may exist.

The sign is reference- and common-unit-invariant. The determinant alone is lossy: it does not recover scale or configuration.

### Incremental admission and degeneracy

For a nonsingular retained table $B_A$, the residual for a new ship is

$$
\rho_k=B_{kk}-u_k^TB_A^{-1}u_k.
$$

Its sign determines whether the existing representation survives, gains a positive component, or gains a negative component. For $B_3=\operatorname{diag}(9,16)$ and $u=(9,16)^T$, the EXP-09-style examples give $\rho=0,1,-1$ respectively.

**CM-P-03 — Hidden null obstruction. [CHECKED]**

Use the base $(D_{12},D_{13},D_{23})=(3,4,5)$. Ships $4$ and $5$ have

$$
(D_{14}^2,D_{24}^2,D_{34}^2)=(25,16,9),
$$

$$
(D_{15}^2,D_{25}^2,D_{35}^2)=(25,16,73).
$$

Each has zero diagonal residual against the base. Yet $D_{45}^2=62$ differs from the predicted $64$, giving cross-residual $\delta_{45}=1$ and a $2\times2$ residual block with determinant $-1$. Joint admission requires two further components, one positive and one negative. Independent redundancy does not imply joint redundancy.

**T-P-06 — Signature boundary. [CONDITIONAL]**

Degeneracy-safe elimination must retain deferred configurations and cross-residuals. A zero diagonal residual alone does not certify permanent redundancy. The final quadratic signature $(p,q)$ is independent of reference and admission order by Sylvester’s law; the deferred set itself can be order-dependent. $(p,q)$ is a property of the flat quadratic representation, not a physical spacetime signature or curvature certificate.

## I.7 Recognition, projection fibers, and recoverability

**T-P-07 — Recoverability criterion. [PROVED]**

Let $R$ be retained records and $X$ a candidate object. $X$ is removable as an independent primitive exactly when there is a reconstruction map $F$ with

$$
X=F(R)
$$

for every admissible model. Equivalently, agreement on $R$ forces agreement on $X$. A collision consists of two admissible models with the same $R$ but different $X$; it proves that forgetting $X$ loses a distinction.

Minimal adequate presentation is therefore relative to:

1. the distinctions to be preserved;
2. the admissible model class;
3. the permitted reconstruction operations.

Recognition and equivalence require explicit relabeling or gauge maps. Absence of a witnessed distinction does not establish identity.

---

# Part II — Special relativity

## II.1 Finite operational results

### Nonaffine comparisons of unforced ships

**T-SR-01 — Transverse countermodel. [CHECKED; affine necessity REFUTED]**

In a flat benchmark, $A$ rests at the origin and $B$ moves on $(x,y)=(vt,b)$. The exact directed comparison is

$$
F(\tau)=\gamma\tau+\sqrt{\gamma^2v^2\tau^2+b^2}.
$$

For $v=3/5$, $\gamma=5/4$, $b=3$, values at $\tau=-4,0,4$ are

$$
-5+3\sqrt2,\qquad 3,\qquad 5+3\sqrt2.
$$

The second difference is

$$
(5+3\sqrt2)-2(3)+(-5+3\sqrt2)
=6(\sqrt2-1)\ne0.
$$

Thus two unforced ships can have nonaffine scalar signal comparisons in flat spacetime. Scalar round trips also forget bearing, handedness, image orientation, and force-versus-transverse distinctions.

### Complete scalar inertial benchmark

**T-SR-02 — Exact quadratic delay law and finite test. [CONDITIONAL on flat inertial model]**

Let $b\ge0$ be the impact separation and $t_*$ the closest-approach time. Then

$$
L(m)=2\sqrt{b^2+v^2(m-t_*)^2},
$$

so

$$
Q(m):=\frac{L(m)^2}{4}
=b^2+v^2(m-t_*)^2
=Am^2+Bm+C.
$$

Three noiseless samples determine $A,B,C$. Additional samples must have zero third divided differences. Realizability by this $L$-record requires

$$
0\le A<1,
$$

and, if $A>0$,

$$
t_*=-\frac{B}{2A},\qquad
b^2=C-\frac{B^2}{4A}\ge0.
$$

If $A=0$, then $B=0$ and $C=b^2\ge0$.

For a centered transverse trajectory, the directed comparison can be written

$$
F(e)=\gamma e+\sqrt{\gamma^2v^2e^2+b^2},
$$

hence

$$
(F(e)-\gamma e)^2-\gamma^2v^2e^2=b^2.
$$

General directed and reciprocal records must satisfy shared-parameter hyperbolic constraints. Joint realizability is an algebraic feasibility problem, not merely a collection of local derivative identities.

**Counterexamples.**

- $Q(m)=1+4m^2$ is quadratic but has $A=4$, forcing $v=2$ outside the subluminal class.
- A quadratic with positive sampled values but $C-B^2/(4A)<0$ has no real impact parameter.
- Individually valid $L$ and $F$ records can require different closest-approach vertices, Lorentz factors, or clock offsets.

**Boundary.** Finite realizability does not certify that the actual ships were unforced: noninertial worldlines can interpolate finitely many records.

### Stationary-point identity and its replacement

**T-SR-03 — Correctly paired identity. [PROVED within the centered model]**

At $m=t_*$ with $b>0,v>0$,

$$
L(t_*)=2b,\qquad L''(t_*)=\frac{2v^2}{b},
$$

so $LL''=4v^2$. The paired emission is $e_*=t_*-b$, where $F'(e_*)=1/\gamma$. Therefore

$$
LL''=4\left(1-F'(e_*)^2\right).
$$

Evaluating $F'$ at $t_*$ instead is incorrect. The collinear cusp $b=0$ and trivial $v=0$ sector require separate treatment.

Finite difference quotients for this identity are generally biased. The stronger algebraic quadratic/hyperbolic laws have exact finite counterparts and should replace, rather than discretize, the derivative identity.

## II.2 Doppler, radar comparison, and composition

For a constant reciprocal collinear comparison $k$, radar midpoint coordinates give

$$
\frac{\Delta T_A}{\Delta b}
=\frac12(k+k^{-1})\ge1,
$$

with equality only at $k=1$. This is an identity of the convention under its assumptions, not a derivation of reciprocity.

In the reciprocal collinear inertial model,

$$
k=\sqrt{\frac{1+\beta}{1-\beta}},\qquad
\beta=\frac{k^2-1}{k^2+1},\qquad
\gamma=\frac{k+k^{-1}}2.
$$

For $\beta=3/5$, $k=2$. Two actual sequential relays yield $k_{AC}=4$ and $\beta_{AC}=15/17$. Defining $\chi=\ln k$ gives additive composition $\chi_{AC}=\chi_{AB}+\chi_{BC}$. Only after this role is established need $\chi$ be called rapidity.

## II.3 Conditional moving-comparison transformation

**T-SR-04 — Transformation family. [CONDITIONAL]**

Adopt:

1. repetition/homogeneity sufficient to make comparison maps affine;
2. standard configuration and common origin;
3. reciprocity and spatial isotropy;
4. composition closure;
5. causal branch and standard normalization;
6. where used, an invariant finite signal speed.

Then

$$
x'=\gamma(v)(x-vt),\qquad
t'=\gamma(v)(t-\kappa vx),\qquad
\gamma(v)=\frac1{\sqrt{1-\kappa v^2}},
$$

and

$$
u'=\frac{u-v}{1-\kappa uv}.
$$

An invariant speed $c$ fixes $\kappa=1/c^2$, yielding the conventional Lorentz form.

**Weakest retained caveat.** Preservation of straight lines alone does not force affinity: projective maps supply a counterexample. The repetition/homogeneity demand is essential.

**Surviving alternatives and freedoms.**

- $\kappa=0$: additive/Galilean comparisons;
- $\kappa<0$: another algebraic branch, excluded only after causal demands;
- origin and unit changes;
- nonstandard synchronization;
- preferred-frame representations compatible with two-way records;
- channel-dependent propagation when universality is not stipulated;
- conformal rescalings if only null directions are retained.

## II.4 Quadratic invariant and its fiber

In null coordinates $p=t+x$, $q=t-x$, a normalized boost gives

$$
p'=\lambda p,\qquad q'=\lambda^{-1}q.
$$

Thus $pq$ is invariant and

$$
Q=t^2-x^2
$$

is indefinite, with arbitrary overall normalization. It agrees with the radar product $du\,dv$ under the chosen convention.

**CM-SR-01 — Invariant-only collision. [CHECKED]**

The records $(t,x)=(4,0)$ and $(5,3)$ both have $Q=16$, but different $(p,q)$. Retaining only $Q$ therefore forgets signal records and boost/sector information. Null records make the loss even stronger.

## II.5 Accumulated histories and direction

Endpoint directed factors do not determine accumulated records. For a process $Q$,

$$
Q_i^R-Q_i^0
=
\int r_i(\text{state})\,d\tau_i+\sum_kJ_{ik},
$$

where $J_{ik}$ includes resets or replenishment. Different histories can have the same endpoint factor and different accumulated increments. If only the final discrepancy is wanted, the smallest sufficient extra record is the cumulative signed increment for each process, including jumps. Prediction requires the relevant histories.

Noncollinear preparations can be order-dependent. Scalar projections can collide: the two EXP-11 outcomes both have $c\cdot n=0$. One direction needs a vector; transporting a laboratory needs an attitude frame. Coordinate noncommutation alone does not measure a physical Wigner rotation.

## II.6 Minkowski reconstruction: finite versus continuum

**T-SR-05 — Conditional reconstruction. [CONDITIONAL]**

For real vector spaces of dimension at least three, nondegenerate Lorentzian forms with the same null cone are proportional. Identifying the timelike side fixes the sign of the proportionality. Thus light propagation determines a conformal class, not a scale.

Calibrated clocks satisfying

$$
d\tau^2=-\frac1{c^2}\eta_{\mu\nu}dx^\mu dx^\nu
$$

on a sufficiently rich set of timelike directions determine the quadratic form and hence, by polarization,

$$
\eta(u,v)=\frac12\bigl(Q(u+v)-Q(u)-Q(v)\bigr).
$$

Affine inertial structure, light cones, and clocks therefore reconstruct $(\mathbb A^4,\eta,\nabla^\eta)$ up to Poincaré equivalence and units within the stated continuum model.

**Scale collision.** $g$ and $4g$ have the same null cone and, in constant coordinates, the same flat connection, but different proper times.

**Local/global boundary.** $R=0$ gives local flatness, not global Minkowski spacetime. Flat quotients can have nontrivial topology or holonomy, and flat incomplete open subsets exist. Connectedness, simple connectedness, and geodesic completeness form a sufficient global hypothesis for the standard flat developing-map conclusion.

**Not derived.** Lorentzian geometry from two ships alone, universal signal behavior, global topology, or physical dynamics.

---

# Part III — General relativity

## III.1 Five evidential levels

| Level | Content retained here |
|---|---|
| 1. Observational data | Stipulated process, signal, camera, acceleration, rotation, and tidal records |
| 2. Finite mathematical reconstruction | Echo invariants, $(R,S,W)$, quadratic signatures, scalar inertial feasibility, CHSH-type obstructions |
| 3. Continuum assumptions | Smooth manifold, rich causal curves, differentiability, complete trajectory families |
| 4. Geometric reconstruction | Conformal, projective, Weyl, metric-compatible, and Levi-Civita structures |
| 5. Physical dynamics | Matter equations, source coupling, propagation laws, and Einstein’s equation |

No argument is allowed to promote a result from one level to the next silently.

## III.2 Acceleration and optical distortion are not curvature

**T-GR-01 — Flat Rindler benchmark. [CHECKED]**

For

$$
ds^2=-(1+gx)^2dt^2+dx^2,\qquad N(x)=1+gx,
$$

fixed-$x$ processes obey $d\tau_i=N_i\,dt$, giving unequal constant clock comparisons and exact affine stationary maps. For $x_A=0$, $x_B=L$,

$$
T(L)=\frac{2}{g}\ln(1+gL)
=2L-gL^2+\frac23g^2L^3+O(L^4).
$$

The leading residual $T(L)-2L=-gL^2$ is negative although the benchmark is flat. Raw local proper delays are $N_A T_{AB}$ and $N_B T_{AB}$ and are not generally symmetric.

The lost distinction is between ruler distance $d\ell=dx$ and optical normalized delay $dx/N(x)$. A lapse gradient can distort delay tables without tidal curvature. Clock-rate variation and acceleration are therefore not curvature witnesses.

## III.3 Finite tidal responses and flat-model rejection

The illustrative directional record satisfies

$$
R(x,y,z)=(2x+y,\ x,\ -z)
=M
\begin{pmatrix}x\\y\\z\end{pmatrix},
\qquad
M=
\begin{pmatrix}
2&1&0\\
1&0&0\\
0&0&-1
\end{pmatrix}.
$$

The table supports additivity and scaling only on tested preparations. Three independent directions determine a linear vector response after linearity is checked. Six determine a general symmetric scalar quadratic response. A nonlinear term $(\varepsilon xy,0,0)$ is invisible on the axes but visible on mixed preparations.

**T-GR-02 — One-sided finite flat-inertial obstruction. [PROVED]**

In a flat inertial model,

$$
\mathbf r(t)=\mathbf a+\mathbf vt,\qquad q(t)=|\mathbf a+\mathbf vt|^2.
$$

For three equally spaced readings,

$$
q_2-2q_1+q_0=2h^2|\mathbf v|^2\ge0.
$$

The record $(4,4,1)$ has second difference $-3$ and is therefore unrealizable in that model. Four or more samples must also have zero third divided difference.

The witness is stable under consistent detector relabeling, fixed common length calibration, and affine time rescaling. It is sensitive to preparation and physical event-pairing protocol. It can be obtained from two ships under the stated protocol.

**It is not complete.** Passing does not prove flatness. Failing does not reconstruct curvature: hidden forces, noninertial timing, calibration drift, or alternative clock/propagation models remain possible.

## III.4 Routes, loops, and invertibility

**T-GR-03 — Route/loop equivalence exactly for invertible comparisons. [PROVED]**

For invertible route maps $T_1,T_2$ between the same endpoints,

$$
D=T_2^{-1}T_1
$$

is the holonomy of $\gamma_2^{-1}\gamma_1$. Thus route discrepancy and loop discrepancy are the same obstruction in a groupoid.

For noninvertible maps no such return route need exist. Identity followed by a constant map $Z_0$ differs from a constant map $Z_1$ followed by identity, but cannot be represented as the earlier loop holonomy. Route dependence can also arise from process history or dissipation, not only geometry.

Forgetting intermediate comparisons loses route identity, local gauge checks, and the location of information loss.

## III.5 Causal and conformal structure

**T-GR-04 — Causal reconstruction. [CONDITIONAL]**

Under the standard continuum assumptions—smooth time-oriented spacetime of dimension greater than two, suitable causal distinction and richness—a bijection preserving chronological order in both directions is a conformal diffeomorphism. Alexandrov sets generate the topology under strong causality. Hence

$$
\ll\quad\Longrightarrow\quad[g].
$$

The conformal factor remains undetermined. Clocks or a measured volume form can fix it; in four dimensions,

$$
dV_{\Omega^2g}=\Omega^4dV_g.
$$

No finite analogue of this reconstruction is established in the supplied records.

## III.6 Free fall and projective structure

For torsion-free connections, equality of all unparameterized geodesics is equivalent to a projective change

$$
\widehat\Gamma^a{}_{bc}
=
\Gamma^a{}_{bc}
+\delta^a_b\alpha_c+\delta^a_c\alpha_b.
$$

Thus free-fall paths determine a projective class $[\nabla]$, not one affine connection. Ordinary point-particle trajectories see only symmetric connection coefficients, so torsion must be excluded or measured separately. Affine parametrization and sufficiently rich trajectory families are additional data.

## III.7 EPS compatibility and Weyl geometry

Under the standard Ehlers–Pirani–Schild compatibility demands—light rays are null geodesics of the free-fall projective structure and massive free fall remains inside the cones—the conformal and projective structures select a compatible Weyl connection. Relative to $g\in[g]$,

$$
\nabla_ag_{bc}=-2A_ag_{bc},
$$

with

$$
\Gamma^a{}_{bc}
=
\{^a{}_{bc}\}_g
+\delta^a_bA_c+\delta^a_cA_b-g_{bc}A^a.
$$

Under

$$
g\mapsto e^{2\phi}g,\qquad A\mapsto A-d\phi,
$$

the Weyl connection is unchanged.

These are conditional geometric reconstruction results, not finite operational theorems and not yet metric GR.

## III.8 Clock integrability, closedness, and exactness

For parallel transport of a vector $V$,

$$
\frac{d}{d\lambda}\log|V|=-A(\dot\gamma),
$$

so a loop changes its length by

$$
\exp\!\left(-\oint_\gamma A\right).
$$

The local scale curvature is $F_A=dA$. Consequently:

- $F_A=0$ gives local integrability;
- a global metric gauge requires $A$ exact;
- after $dA=0$, all periods $\oint_\gamma A$ must vanish;
- on a simply connected domain, $dA=0$ suffices.

If $A=d\phi$, choose $g'=e^{2\phi}g$. Then $A'=0$ and $\nabla g'=0$. With torsion-freeness, $\nabla$ is the Levi-Civita connection of $g'$.

The global obstruction is $[A]\in H^1_{\mathrm{dR}}(M)$. A closed but nonexact $A$ has zero local scale curvature but nontrivial global scale holonomy. Likewise, a flat connection can have $R=0$ and nontrivial global holonomy on a nonsimply connected manifold.

**T-GR-05 — Conditional geometric endpoint. [CONDITIONAL]**

With rich causal data, free fall, EPS compatibility, torsion-freeness, and global clock integrability,

$$
(\ll,\mathcal N,\mathcal F,\tau)
\Longrightarrow
(M,g,\nabla^g)/\mathrm{Diff}(M),
$$

up to units. Without clock integrability the endpoint is Weyl geometry; without clocks or volume the conformal factor is unresolved; without parameterized free fall the connection remains projective.

## III.9 Curvature and geodesic deviation

Around an infinitesimal contractible loop,

$$
P_{\partial\Sigma}
=
I+R(X,Y)\operatorname{Area}(\Sigma)
+o(\operatorname{Area}),
$$

up to sign convention. Geodesic deviation reads

$$
\frac{D^2\xi^a}{d\tau^2}
=
-R^a{}_{bcd}u^b\xi^c u^d.
$$

A sufficiently rich family of $u$ and $\xi$ can recover curvature. These formulas do not show that the supplied finite tidal tables recovered the full tensor. Curvature obstructs local path independence, not the existence of coherent path-indexed comparisons.

## III.10 Dynamics and sources

**T-GR-06 — Einstein dynamics is additional. [NOT DERIVED]**

The kinematic reconstruction does not imply

$$
G_{ab}+\Lambda g_{ab}
=
\frac{8\pi G}{c^4}T_{ab}.
$$

Lovelock-type selection requires further assumptions: four dimensions, a pure metric local theory, diffeomorphism covariance, symmetry, divergence-freedom, and restricted second-order dependence. These assumptions do not determine the matter theory, couplings, or matter equations. Scalar-tensor, higher-curvature, torsional, nonmetric, and nonlocal alternatives are excluded only by hypothesis.

The records contain no adequate source-variation experiment, no reconstruction of universal propagation, and no finite causal/EPS/Weyl reconstruction theorem. Geodesic motion constrains how matter moves in a geometry, not how matter generates geometry.

---

# Part IV — Quantum mechanics

## IV.1 Finite observation weights and normalization

Finite counts require no probability space. Proportions become useful only after explicit normalization and repetition conventions. A nonnegative table $w_i$ with $Z=\sum_iw_i>0$ gives $p_i=w_i/Z$.

## IV.2 CHSH from finite assignments

For $A_x,B_y\in\{\pm1\}$,

$$
S=A_0(B_0+B_1)+A_1(B_0-B_1).
$$

Exactly one parenthesis is nonzero, so each deterministic assignment has $S=\pm2$. Every nonnegative mixture therefore satisfies $|S|\le2$.

**T-Q-01 — Positive joint obstruction. [PROVED]**

The isotropic family in EXP-12 has

$$
E_{00}=E_{01}=E_{10}=\eta,\qquad E_{11}=-\eta,
\qquad S=4\eta.
$$

For $\eta>1/2$ it violates CHSH and has no positive global joint assignment. For $\eta=1$, the zero entries yield the support contradiction

$$
a_0=b_0,\quad a_0=b_1,\quad a_1=b_0,
\quad\text{but }a_1\ne b_1.
$$

For $1/2<\eta<1$, every local outcome has positive weight, so the obstruction is numerical convex infeasibility, not inconsistent support.

**Distinctions.**

- Local marginal consistency/no-signaling holds.
- Positive joint reconstruction fails.
- A distribution over context-independent deterministic assignments fails equivalently in this scenario.
- Setting independence is an extra assumption about preparation, not a property of the conditional tables.
- Bell factorization is stronger than observed no-signaling.
- Violation does not imply physical signaling, negative observed probabilities, or Hilbert space.
- The PR table has $S=4>2\sqrt2$ and is not a standard quantum record.

## IV.3 Repairs and exact signed residuals

| Repair | What is preserved | Demand changed |
|---|---|---|
| Retain setting labels | Every contextual table | One context-free assignment is abandoned |
| Retain separate tables | All counts exactly | No global object is reconstructed |
| Independent contextual blocks | Positive joint over duplicated variables | Overlap identities are abandoned |
| Signed global weights | Original assignment space and marginals | Positivity is abandoned |
| Additional residual records | Tables only with suitable decoding | A positive context-independent decoding would recreate the forbidden joint |

**T-Q-02 — Exact residual for the PR/isotropic family. [PROVED and CHECKED]**

For normalized signed $q$ on the sixteen assignments,

$$
|S|\le2\|q\|_1=2+4N(q),
$$

so

$$
N(q)\ge\frac{|S|-2}{4}.
$$

Each assignment satisfies $m=1$ or $m=3$ PR constraints, eight of each. Assign weights

$$
w_3=\frac{S+2}{32}\quad(m=3),\qquad
w_1=\frac{2-S}{32}\quad(m=1).
$$

Direct summation shows normalization and exact reproduction of the isotropic tables. For $S=4\eta>2$,

$$
N^*(\eta)=\eta-\frac12=\frac{S-2}{4},
\qquad
\|q\|_1=1+2N^*=\frac S2.
$$

Thus:

- PR, $\eta=1$: weights $3/16$ and $-1/16$, $N^*=1/2$, $\|q\|_1=2$.
- Full-support $S=3$, $\eta=3/4$: weights $5/32$ and $-1/32$, $N^*=1/4$.
- New $S=12/5$, $\eta=3/5$: weights $11/80$ and $-1/80$, $N^*=1/10$, $\|q\|_1=6/5$.

For general tables, the residual is a separate linear program, not automatically a function of one CHSH value. The scalar optimum is defined relative to the admissible class; the minimizing table need not be unique. It is not an observed physical negativity.

## IV.4 Square-root and exact $L^1\to L^2$ lifts

**T-Q-03 — Finite square root. [PROVED]**

For $p_i\ge0$, $\psi_i=\sqrt{p_i}$ gives

$$
\sum_i|\psi_i|^2=\sum_ip_i.
$$

The map is invertible on the nonnegative orthant, preserves support and ordering, and adds no experimental information. Signs, phases, and orthogonal rotations provide alternative lifts. Squares alone do not imply a Hilbert-space ontology.

For densities, $J(p)=\sqrt p$ gives

$$
\langle J(p),J(q)\rangle=\int\sqrt{pq}\,d\mu,
$$

and

$$
\|J(p)-J(q)\|_2^2=2-2\int\sqrt{pq}\,d\mu.
$$

This is Hellinger/Bhattacharyya geometry. On a differentiable statistical model, the induced local metric is one quarter of Fisher information.

**T-Q-04 — Layer-cake lift and the ordinary-$L^1$ obstruction. [PROVED]**

For $p\ge0$, define

$$
\Phi(p)(\omega,t)=\mathbf1_{\{0<t<p(\omega)\}}.
$$

Then

$$
\|\Phi(p)\|_2^2=\|p\|_1,\qquad
\|\Phi(p)-\Phi(q)\|_2^2=\|p-q\|_1.
$$

Thus $\sqrt{d_1}$ embeds isometrically in Hilbert space. For normalized densities,

$$
\langle\Phi(p),\Phi(q)\rangle
=\int\min(p,q)\,d\mu
=1-\operatorname{TV}(p,q).
$$

An oriented-interval version handles signed functions.

By contrast, ordinary $L^1$ distance generally has no Hilbert isometry, even nonlinearly. For disjoint unit $f,g$, the four points $0,f,g,f+g$ have edge distances $1$ and diagonal distances $2$. Translating a purported Hilbert embedding gives $b=-a$, while the remaining distances contradict the parallelogram identity: the asserted sum is $2$, but the identity requires $10$.

**Boundary.** These constructions do not quantize a classical theory. Square roots do not preserve mixtures, phases remain undetermined, multiplication observables commute, and classical Markov maps generally become nonlinear in root coordinates.

## IV.5 Why nonnegative amplitudes do not repair Bell

A common table $R(\lambda)\ge0$ read by $p(\lambda)=R(\lambda)^2$ and forgotten by summing squares is simply a common nonnegative probability table. Its marginals obey CHSH. Therefore ordinary forgetting cannot reproduce the violating tables.

In the nonnegative orthant, orthogonal vectors have disjoint supports. Same-dimensional nonnegative linear norm preservers collapse to permutations. Contextual readouts, changed composition, or signed/coherent combination are genuinely different repairs.

## IV.6 Interference, signs, and relative phase

Within the stipulated additive model, separate nonnegative weights cannot produce the destructive row of EXP-15. Signed real amplitudes suffice for the $0,\pi$ rows. A real two-component amplitude $z=(x,y)$ with $\mathcal N(z)=x^2+y^2$ handles the full table:

$$
P_0(\phi)=\frac{1+\cos\phi}{2},\qquad
P_1(\phi)=\frac{1-\cos\phi}{2}.
$$

Vector addition represents alternative combination; a real rotation represents phase shift. Complex notation $z=x+iy$ is convenient but not forced.

Two readouts such as

$$
q_+=\frac{1+\cos\theta}{2},\qquad
r_+=\frac{1-\sin\theta}{2}
$$

recover $\cos\theta$ and $\sin\theta$ in the two-component example. One readout leaves $\theta\leftrightarrow-\theta$ ambiguous. A common phase remains gauge.

## IV.7 Polarization and positivity

If $\mathcal N$ is quadratic and both combination signs are available, define

$$
B(x,y)=\frac14\left[\mathcal N(x+y)-\mathcal N(x-y)\right].
$$

If the parallelogram law holds, equivalently

$$
B(x,y)=\frac12\left[\mathcal N(x+y)-\mathcal N(x)-\mathcal N(y)\right].
$$

**CM-Q-01 — Polarization alone is insufficient. [CHECKED]**

$\mathcal N(x)=x^4$ on $\mathbb R$ has sums and squares but fails the parallelogram law, and its polarization expression is not bilinear.

Bilinearity therefore requires the quadratic/norm demands, not merely the availability of combined readouts. Positivity is a further requirement for probability or norm interpretations. The indefinite ship invariant cannot be imported without changing that interpretation.

A linear map preserving total squared weight for every input satisfies $U^*U=I$ by polarization. This is a conditional algebraic result, not a derivation of quantum dynamics.

## IV.8 Composition and noncommuting operations

Independent, correlated, and anticorrelated tables in EXP-14 have identical local marginals. Products of local weights represent only independence.

If joint records are bilinear in local effects and independently prepared product states span the local spaces, the smallest linear closure is $V_A\otimes V_B$, of dimension $d_Ad_B$. This minimality requires bilinearity, product spanning, linear faithfulness, and local tomography. Classical joint probability tables already satisfy the same product bookkeeping, so tensor notation alone is not quantum mechanics.

Noncommutation requires no phase: reset maps on two states and permutations on three states provide finite real countermodels.

## IV.9 Reconstruction boundary

**T-Q-05 — What is not reconstructed. [NOT DERIVED]**

The records do not uniquely supply:

- a shared Hilbert state and Born rule;
- positive state/effect cones and a full transformation class;
- a privileged real or complex scalar field;
- the physical tensor-product rule;
- noncommuting observables with relativistic locality;
- quantum dynamics.

A real two-qubit representation with the $\Phi^+$ state and $X$–$Z$ plane measurements attains $S=2\sqrt2$, so Bell violation alone does not force complex numbers. Generalized no-signaling models can reach $S=4$, beyond standard quantum mechanics. Bell violation, square roots, and finite interference tables do not reconstruct finite quantum mechanics.

---

# Part V — Common obstruction calculus

## V.1 Shared extension schema

Many results have the form:

> Given local records $s_b$ and restriction maps $\rho_b$, find a global object $G$ in an admissible class $\mathcal G$ such that $\rho_b(G)=s_b$ for every $b$.

A projection fiber consists of all global objects with the same retained records. A witnessed collision shows that the forgotten structure changes a demanded distinction. Failure of recovery can be exact even though the local records are mutually consistent.

## V.2 What is genuinely common

| Obstruction | Failed demand | Certificate | Mathematical type |
|---|---|---|---|
| Unequal histories | One unit-speed endpoint potential | $\Delta_\tau=T_A-T_B\ne0$ | Additive cycle residual |
| Nonexact rate comparison | Global normalization | $R_{ij}R_{jk}R_{ki}\ne1$ | Multiplicative cycle residual |
| Directional loop comparison | Origin-independent triviality | $\Omega(\gamma)\ne0$ | Additive cycle/holonomy |
| Route discrepancy | Endpoint-only comparison | $T_2^{-1}T_1\ne I$ | Groupoid holonomy |
| Quadratic representation | Positive sum-of-squares lift | Negative Schur residual or determinant | Quadratic feasibility |
| Bell | Positive global joint assignment | CHSH violation | Convex feasibility |
| Signed Bell repair | Minimum negativity | $N^*$ for a stated class | Linear program |
| Amplitude squaring | Recover sign/phase | Many-to-one modulus-square fiber | Nonlinear projection |
| $L^1$ Hilbert isometry | Ordinary metric embedding | Four-point rectangle | Metric obstruction |
| Global Minkowski form | Flatness alone suffices | Flat quotient/holonomy | Global topology |

The common mathematical method is exact: **local-to-global extension, fibers, invariants, and collision countermodels.** This does not imply one common algebraic structure or physical mechanism.

## V.3 Local-green/global-red distinctions

Local records can be positive, normalized, and overlap-consistent while a stronger global demand fails:

- CHSH tables are locally valid but globally nonextendable positively.
- Ships can be locally unforced while failing a flat global comparison model.
- A Weyl form can be closed locally but nonexact globally.
- Two configurations can be individually redundant yet jointly obstructive.
- A route can be invertible step by step while its loop holonomy is nontrivial.

Local consistency is therefore not global reconstructability.

## V.4 Non-equivalences

1. **Additive cycles are not convex feasibility.** Duration residuals do not imply Bell violations.
2. **General CHSH is not support holonomy.** The PR parity model resembles a $\mathbb Z_2$ loop, but full-support violations have no support contradiction.
3. **Route dependence is loop holonomy only for invertible comparisons.**
4. **Negative quadratic signature is not curvature.** Flat acceleration and optical distortion supply countermodels.
5. **Nonaffine scalar comparison is not curvature.** Flat transverse flybys supply countermodels.
6. **Indefinite causal quadratic forms are not positive probability norms.**
7. **Signed weights are not phases.** They relax positivity, not add a coherent scalar algebra.

## V.5 Independence countermodels

**T-C-01 — Unequal histories and Bell infeasibility are independent. [CHECKED]**

| Histories | Contextual records | Duration potential | Positive Bell joint |
|---|---|---:|---:|
| Equal | Independent fair outcomes, $S=0$ | Exists | Exists |
| Unequal | Independent fair outcomes, $S=0$ | Fails | Exists |
| Equal | Isotropic $S=3$ model | Exists | Fails |
| Unequal | Isotropic $S=3$ model | Fails | Fails |

Thus neither obstruction implies the other.

---

# Part VI — Joint realization

## VI.1 SR and QM compatibility

Local setting bits, outcome bits, trial identities, and local order “setting before outcome” survive relativistic record comparison. Coordinate timestamps and cross-ship order of spacelike events may change. Reading one reunited ledger before the other does not change the matched counts.

The Bell obstruction is independent of record-processing order and does not imply signaling. Relativistic temporal ordering and Bell positive-extension failure coexist without an established interaction.

## VI.2 GR and QM compatibility through local algebras

Consider a Lorentzian background with local observable algebras $O\mapsto\mathcal A(O)$ satisfying microcausality:

$$
O_A\perp_g O_B
\quad\Longrightarrow\quad
[\mathcal A(O_A),\mathcal A(O_B)]=0.
$$

For $E_a^x\in\mathcal A(O_A)$ and $F_b^y\in\mathcal A(O_B)$, define

$$
p(a,b\mid x,y)=\omega(E_a^xF_b^y).
$$

Then

$$
\sum_b p(a,b\mid x,y)
=
\omega\!\left(E_a^x\sum_bF_b^y\right)
=\omega(E_a^x),
$$

independent of $y$. Microcausal localization gives operational no-signaling while permitting entangled Bell violation. Bell factorization is stronger than microcausality.

For any state on a $C^*$-algebra, the GNS construction supplies a Hilbert representation. On generic curved backgrounds there need be no preferred vacuum, particle definition, or canonical Fock representation. That noncanonicity is not an inconsistency.

## VI.3 Explicit compatible realization

EXP-16 gives a model with tidal background data, calibrated relative preparations, and valid probabilities:

$$
(P_{00},P_{01},P_{10},P_{11})_{ZZ}
=
\left(\frac25,\frac1{10},\frac1{10},\frac25\right),
$$

and two $XX$ entries $13/40$ and two entries $7/40$. All are nonnegative and normalized. Relativistic records supply event pairing, proper-time bookkeeping, and phase conventions; quantum records supply channels and outcome tables. No record must be altered.

**T-J-01 — Joint obstruction status. [NOT DERIVED]**

No genuine joint gravitational–quantum obstruction has been established. The example demonstrates compatibility for a stipulated classical-background model, not a universal compatibility theorem. Two independently difficult reconstruction problems do not themselves constitute a joint obstruction.

A Lorentzian metric also cannot be made an ordinary positive Hilbert norm by injective linear assignment: nonzero vectors can have negative or zero $g(v,v)$. Standard models instead keep Lorentzian geometry on the tangent bundle and positive inner products on quantum-state spaces.

## VI.4 Geometric and probabilistic comparison

The shared structure is limited to:

- typed records and comparison maps;
- forgetful projections and collision tests;
- extension feasibility;
- quadratic polarization in appropriate settings;
- representation-independent invariants.

The forget operations differ: scalar radar forgets direction; cones forget scale; endpoints forget history; contextual projection demands a positive joint; squaring forgets phase; marginalization forgets correlations.

## VI.5 Backreaction and remaining joint demand

Exact quantum matter/geometric backreaction is not delivered. A semiclassical equation such as

$$
G_{ab}+\Lambda g_{ab}
=
\frac{8\pi G}{c^4}
\langle T_{ab}\rangle_{\omega,\mathrm{ren}}
$$

is an additional model involving state selection, renormalization, fluctuations, and existence questions.

A minimal discriminating experiment is to repeat coherent paired-outcome trials under at least two independently changed tidal preparations while holding local channels, relative-motion calibration, and ordinary phase corrections fixed. Retain the tidal label on every trial. Compare:

- $M_0$: no residual conditional change after corrections;
- $M_1$: a specified residual such as $\phi_{\rm total}=\phi_{\rm SR}+\phi_{\rm frame}+\delta\kappa$.

A null result bounds only the stated $\delta$-model and resolution. A positive result would first establish a new coupling, not quantized geometry.

---

# Provenance and correction receipts

## P.1 Source key

- **SH:** `two_ships_one_comparison(3).md`, Prompt 1, its responses, and `ANOMALON TEAM'S DISCUSSION`.
- **V0:** `projection_obstruction_research_v000.md`, Prompts 1–40 and the subsequent `KIMI review`.
- **V1:** `projection_obstruction_research_v001.md`, Prompts 1–40 and `Kimi response — Integrated final result`.
- **V3:** `projection_obstruction_research_v003.md`, opening long-horizon response and sections `1. Governing discipline`, `2. Closure standard`, and `3. Corrections already binding`.

## P.2 Major-result provenance

| Result | Historical source |
|---|---|
| T-P-01 | V0, Prompt 1, `Primitive Setting: The Two Ships and Local Record Ledgers`; SH, Prompt 1, `The unequal histories` |
| T-P-02 and CM-P-01 | SH, `ANOMALON TEAM'S DISCUSSION`, `1. Local Repetitions Without Subtraction`, `2. Why Composition, Order, and Commutation Are Still Too Weak`, `2. The Archimedean obstruction`, and `1. Intra-Ship Arithmetic Without a Privileged Unit` |
| T-P-03 | V0, Prompt 1, Steps 5–9; V3, `3. Corrections already binding`, §§2–4 |
| T-P-04 | SH, `Exact decomposition of reciprocal records`, `The internal obstruction`, `Can two ships recover this witness?`, and `Summary of the Complete Stationary Core` |
| T-P-05, T-P-06, CM-P-03 | SH, `The next question` concerning $\det B^{(1)}$, `2. The new obstruction`, `1. Two Distinct Kinds of Degeneracy`, and `2. An Exact 5-Ship Countermodel` |
| T-SR-01 | V0, Prompt 4, `Release Both Ships`; V0, `KIMI review`, Prompt 4 |
| T-SR-02, T-SR-03 | V0, Prompt 5, `The Complete Scalar Flat Benchmark`; V0, `KIMI review`, Prompt 5 |
| T-SR-04 | V0, Prompt 15, `Derive the Moving Comparison Transformation`; V0, `KIMI review`, Prompt 15 |
| Radar invariant and collision | V0, Prompt 16, `Find the Invariant`; V0, `KIMI review`, Prompt 16 |
| T-SR-05 | V3, opening response, §2 `Special-relativistic reconstruction`; V0, Prompt 22, `The Minimal Relativistic Structure` |
| T-GR-01 | V0, Prompt 3, `The Flat Accelerating Countermodel`; V0, `KIMI review`, Prompt 3 |
| T-GR-02 | V0, Prompts 8–9, `Tidal Comparisons` and `The Minimal Curvature Witness` |
| T-GR-03 | V0, Prompt 21, `Compare Two Routes`; V0, `KIMI review`, Prompt 21 |
| T-GR-04 through T-GR-06 | V3, opening response, §3 `General-relativistic reconstruction` and §3.7 `Einstein dynamics is additional`; V0, Prompt 10, gravitational audit |
| T-Q-01 | V0, Prompts 24–25, `Four Locally Consistent Tables` and `The Bell Obstruction`; SH, `The CHSH records` |
| T-Q-02 | V0, Prompt 27 and `KIMI review`, Prompt 27; V1, `Integrated final result`, item on the new $S=12/5$ family |
| T-Q-03, T-Q-04 | V0, Prompt 29; V3, opening response, §4 `Exact L1-to-L2 lifts` |
| Interference and phase | V0, Prompts 30–33; SH, `Nonnegative weights and square roots` and `Phase-sensitive distinctions and reconstruction` |
| Composition and noncommutation | V0, Prompt 34; SH, `Operations whose order matters` and `Independent composition and mixtures` |
| T-C-01 | SH, `Relationship between the two obstructions`; V0, `KIMI review`, Prompt 36 |
| T-J-01 | V0, Prompts 28 and 37–38; V3, opening response, §6 `Relativistic–quantum joint realization` |

## P.3 Compact correction receipts

| ID | Original claim and location | Defect | Corrected claim |
|---|---|---|---|
| CR-01 | $K=1$ proves mutual stationarity; V0, Prompt 1, Step 6 | Nonaffine histories and active transponders remain | It proves stationarity only inside the stipulated affine stationary class |
| CR-02 | Reciprocity follows from invertibility; V0, Prompt 2, §6 | Reverse physical map need not be forward inverse | Reciprocity is experimental; stationary calibrated cases must be stated |
| CR-03 | Null coordinates determine metric up to a constant; V0, Prompt 2, §5.1 | Only a conformal class is fixed; normalization on one worldline is local | $g=\Omega(u,v)\,du\,dv$; further scale data are required elsewhere |
| CR-04 | Negative quadratic delay residual witnesses curvature; audited in V0, Prompt 3 | Flat Rindler benchmark produces the residual | Residual witnesses optical/lapse distortion, not curvature |
| CR-05 | Unforced ships must have affine comparisons; V0, Prompt 4 | Exact transverse flyby has nonzero second difference | Unforcedness does not imply scalar affinity |
| CR-06 | Stationary-point identity can be read at one argument and discretized exactly; V0, Prompt 5 | Wrong paired emission and finite-difference bias | Use paired emission $e_*=t_*-b$; use exact algebraic quadratic/hyperbolic tests |
| CR-07 | Pixel equality gives angular equality; V0, Prompt 6 | Finite cells and camera/hull/source degeneracies | Only cell identity follows; calibration and pose/attitude are additional |
| CR-08 | Tidal deviation uniquely reconstructs curvature; V0, Prompts 9–10 and 20 | Flat force/clock alternatives and noninertial interpolation | Only the specified flat-geodesic model is rejected |
| CR-09 | Unsupported empirical source, propagation, and weak-field claims formed a frozen GR core; V0, Prompt 10 | Not obtained from the ship records | Remove from operational ledger; Einstein dynamics and source laws are not derived |
| CR-10 | Straight-line preservation yields affinity; V0, Prompt 15 | Projective transformations also preserve lines | Add repetition/homogeneity and the other listed demands |
| CR-11 | Lorentz reconstruction is unique; V0, Prompts 15 and 19 | Synchronization, preferred-frame, channel, and causal-branch freedoms | Normalized Lorentz form is conditional, not unique ontology |
| CR-12 | Path discrepancy and loop holonomy are always identical; V0, Prompt 21 | Noninvertible routes lack inverses | Equivalence holds exactly in the invertible groupoid case |
| CR-13 | PR signed residual calculation; V0, Prompt 27 | Confused negative mass and unsupported general formula | PR optimum is $1/2$; formula here is restricted to the explicit isotropic family |
| CR-14 | Square-root coordinates motivate Hilbert-space quantum theory; V0, Prompts 29–30 | Invertible reparameterization adds no information | Hilbert structure requires separate demands |
| CR-15 | Continuous phase forces complex scalars; V0, Prompt 32 | Real two-component vectors and rotations are equivalent | Complex notation is convenient, not forced |
| CR-16 | Polarization alone forces an inner product; V0, Prompt 33 | $\mathcal N(x)=x^4$ defeats bilinearity | Add quadratic/parallelogram/norm demands and separate positivity |
| CR-17 | Correlations force quantum tensor composition; V0, Prompt 34 and SH composition passages | Classical joint tables also compose | Tensor minimality is conditional on bilinearity, product spanning, and local tomography |
| CR-18 | Path-dependent clock holonomy was an actual experimental outcome; V0, Prompt 20 | No such record was stipulated | Remove; only a specified flat model failure remains |
| CR-19 | Free-fall nonaffinity witnesses curvature; SH, late `ANOMALON TEAM'S DISCUSSION` | Flat transverse motion also gives nonaffinity | Require initially comoving preparation, directional records, and model controls |
| CR-20 | Later no-context responses implied prior results might be invalid; V0, Prompts 35, 38–39 and V1, integrated response | Missing-context caution cannot override supplied arithmetic | Recompute directly; retain compatibility and exact residuals, but no universal joint theorem |

---

# Final research ledger

## A. Established mathematical results

| ID | Result | Status |
|---|---|---|
| A-01 | Echo bounds and non-privileged local record structure | PROVED as record algebra |
| A-02 | Archimedean/no-crossing repetition group embeds in $(\mathbb R,+)$ up to unit | CONDITIONAL |
| A-03 | Unit invariance of echo product $K$ and multiplicativity on actual relays | PROVED |
| A-04 | Lossless stationary $(R,S,W)$ presentation, origin-gauge cycle sums, and relay coupling | PROVED within affine model |
| A-05 | Exact bilinear lift $B^{(o)}$ and three-ship determinant factorization | PROVED |
| A-06 | Degeneracy-safe quadratic signature and hidden-null countermodel | CHECKED/CONDITIONAL |
| A-07 | Recoverability criterion by reconstruction maps and fiber collisions | PROVED |
| A-08 | Nonaffine unforced transverse comparison and scalar information loss | CHECKED |
| A-09 | Flat inertial quadratic delay law and exact finite algebraic feasibility test | CONDITIONAL |
| A-10 | Correctly paired stationary-point identity | PROVED within model |
| A-11 | Conditional $\kappa$-transformation family and normalized Lorentz branch | CONDITIONAL |
| A-12 | Indefinite invariant $Q$ and invariant-only collision | PROVED/CHECKED |
| A-13 | Accumulated histories not fixed by endpoint factors | PROVED by countermodels |
| A-14 | Minkowski reconstruction from affine inertia, cones, clocks, and global assumptions | CONDITIONAL |
| A-15 | Rindler flat countermodel and ruler/optical distinction | CHECKED |
| A-16 | Nonnegative second difference for flat inertial squared separation | PROVED |
| A-17 | Route/loop equivalence exactly for invertible comparisons | PROVED |
| A-18 | Causal $\to$ conformal, free fall $\to$ projective, EPS $\to$ Weyl | CONDITIONAL |
| A-19 | Clock integrability requires exactness, not merely closedness | CONDITIONAL |
| A-20 | CHSH bound and positive-joint obstruction | PROVED |
| A-21 | Exact PR/isotropic signed residuals, including $N^*=1/2$ and $N^*=1/10$ | PROVED/CHECKED |
| A-22 | Finite and measure-theoretic square-root identities | PROVED |
| A-23 | Layer-cake $\sqrt{d_1}$ embedding and failure of ordinary $L^1$ Hilbert isometry | PROVED |
| A-24 | Nonnegative squared-amplitude forgetting cannot repair CHSH | PROVED |
| A-25 | Signed-real and real-plane interference representations | CHECKED within additive model |
| A-26 | Conditional polarization and tensor-product closure | CONDITIONAL |
| A-27 | Independence of unequal histories and Bell infeasibility | CHECKED |
| A-28 | Microcausal local-algebra model gives no-signaling with Bell compatibility | CONDITIONAL |
| A-29 | Explicit joint relativistic/quantum realization | CHECKED as model |
| A-30 | Einstein dynamics, unique QM, and joint backreaction | NOT DERIVED |

## B. Admitted assumptions and dependency ledger

| Assumption | Where it enters |
|---|---|
| Reliable records, stable identities, local coincidence | Every experiment |
| Local order and causal arrows | T-P-01 and all signal reconstructions |
| No-crossing and Archimedean repetition | Scalar arithmetic, affine calibration |
| Repeatable preparations and cross-run identification | Multi-configuration and two-ship descent |
| Common process calibration | Numerical $R_{ij}$ and cross-ship comparisons |
| Exact affine single-channel stationary maps | $(R,S,W)$ and stationary quadratic readouts |
| Relay dominance | Symmetric/antisymmetric inequality |
| Flat inertial model and radar conventions | Scalar benchmark, stationary identity, SR transformations |
| Ideal clocks and synchronization choices | Metric scale, proper-time integrals |
| Channel independence/universal limiting behavior | Strong SR propagation claims only |
| Rich continuum, smoothness, completeness | Minkowski and GR reconstruction |
| EPS compatibility and torsion-freeness | Weyl and Levi-Civita reconstruction |
| Global clock integrability and topology | Exact metric gauge and global SR/GR |
| Setting independence and Bell factorization | Physical Bell interpretation only, not finite extension algebra |
| Additive amplitude combination | Interference obstructions |
| Bilinearity, product spanning, local tomography | Tensor-product minimality |
| Classical relativistic background and calibrated local quantum channels | Joint realization example |

## C. Witnessed obstructions and certificates

| Failed demand | Certificate |
|---|---|
| Privileged local process | Comparator drift with same ledger order |
| One-ping remote simultaneity | Echo interval $a\prec b\prec a'$ |
| Scalar representation of non-Archimedean records | Lexicographic $\sigma^k<P$ for all $k$ |
| Metric scale from null directions | $g$ versus $\Omega^2g$ |
| Curvature from delay residual | Flat Rindler expansion |
| Affine comparison from unforcedness | Transverse flyby second difference |
| Angle from cell identity | Rotation/mount/source/subpixel collisions |
| Unique trajectory from scalar radar | Range-history and directional collisions |
| Reunion aging from endpoint factors | Equal endpoint factor, different accumulated increments |
| Flat inertial squared separation | $(4,4,1)$ gives second difference $-3$ |
| Positive Euclidean quadratic lift | Negative determinant/Schur residual |
| Permanent redundancy from zero diagonal residual | Hidden-null $\delta_{45}=1$ |
| Positive global Bell assignment | CHSH $S>2$; support and full-support examples |
| Nonnegative squared-amplitude repair | It is again a positive classical joint |
| Phase from squared readouts | Modulus-square fiber |
| Ordinary $L^1$ Hilbert isometry | Four-point parallelogram contradiction |
| Global metric gauge from closed Weyl form | Nonexact de Rham class |
| Global Minkowski from $R=0$ | Flat quotient/holonomy/topology |
| Joint SR/GR–QM obstruction | None established; compatible models exist |

## D. Lift and Forget inventory

| Original presentation | Failed demand | Witnessed obstruction | Proposed lift | Forget operation | Preserved invariants | Reconstruction boundary |
|---|---|---|---|---|---|---|
| Raw process rows | Compare intervals and repetition | Poset has no duration information | Ordered repetition group and ratios | Discard numerical marks | Local order and ratios | Archimedean/continuum assumptions |
| Directed signal arrows | Compare stable intervals | Causal graph is rate-blind | Directed tick-bearing maps | Retain only arrows | Echo $K$ and connectivity | Affine/reciprocity not automatic |
| Affine stationary maps | Normalize origins and decompose records | Independent origin choices | $(R,S,W)$ | Origins and global scale | Cycle sums and symmetric data | Common calibration still needed |
| Symmetric $D_{ij}$ | Discover minimal quadratic presentation | Negative residuals and hidden nulls | Bilinear $B^{(o)}$ and pivots | Recover pairwise $D^2$ | Signature $(p,q)$ | Not physical metric signature |
| Scalar delay history | Retain direction and mechanism | Transverse/radial/rotational collisions | Camera cells, pose, attitude, range | Scalarize records | Cell identity and bounds | Calibration and resolution |
| Endpoint process factors | Predict reunion discrepancy | Distinct histories share endpoints | Cumulative increments and jumps | Endpoint-only summary | Final discrepancy | Prediction needs histories |
| Flat inertial records | Test realizability without derivatives | Biased difference quotients | Algebraic quadratic/hyperbolic feasibility | Continuum laws to finite constraints | Shared parameters | Noninertial interpolation survives |
| Causal order/free fall | Determine geometry | Conformal/projective freedom | EPS/Weyl structure | Conformal/projective gauge | Compatible connection class | Continuum assumptions |
| Weyl clock transport | Obtain metric geometry | Closed but nonexact scale form | Exact gauge $A=d\phi$ | Forget gauge representative | Levi-Civita compatibility | Global periods and topology |
| Context tables | One positive joint | CHSH infeasibility | Context labels or signed weights | Context projection/marginalization | All observed tables | Positivity or assignment demand sacrificed |
| Signed global Bell table | Quantify repair cost | Negative mass | $N(q)$ optimization | Ordinary marginalization | Exact contextual tables | Class-dependent, nonunique minimizer |
| Nonnegative weights | Coherent cancellation | Destructive zero impossible | Signed real, then real-plane amplitudes | $\mathcal N(z)=\|z\|^2$ | Norm and relative inner products | Additive model only |
| Separate local systems | Retain correlations | Local marginals collide | Joint table/conditional tensor closure | Marginalize | Correlation residual | Not necessarily quantum |
| Two sector reconstructions | Joint physical theory | No witnessed incompatibility | Local-algebra joint model | Sector restrictions | No-signaling and shared calibration | No backreaction derived |

## E. Research dependency DAG

> Reliable records and repetitions  
> $\rightarrow$ calibrated directed comparisons  
> $\rightarrow$ stationary $(R,S,W)$ and quadratic signatures  
> $\rightarrow$ flat inertial scalar benchmark  
> $\rightarrow$ conditional SR.
>
> Directed comparisons + cameras + release preparations  
> $\rightarrow$ finite tidal obstructions  
> $\rightarrow$ continuum causal/projective data  
> $\rightarrow$ Weyl geometry  
> $\rightarrow$ clock-integrable metric kinematics.
>
> Finite contextual weights  
> $\rightarrow$ Bell extension and signed residual.
>
> Coherent recombination  
> $\rightarrow$ signed/real-plane amplitudes  
> $\rightarrow$ conditional inner comparison and composition  
> $\rightarrow$ candidate Hilbert models.
>
> SR + GR kinematics + quantum candidates  
> $\rightarrow$ joint realizations, currently compatible.
>
> GR kinematics $\not\Rightarrow$ Einstein dynamics.  
> Finite quantum records $\not\Rightarrow$ unique Hilbert theory.  
> Joint compatibility $\not\Rightarrow$ backreaction or a common theory.

## F. Remaining gaps

### Assumption-free SR

Finite records do not fix continuum interpolation, synchronization, universal channel behavior, global topology, or uniqueness against preferred-frame and noninertial alternatives. Null data lack scale until clocks are admitted. Thus no assumption-free reconstruction is available.

### Assumption-free GR

The records do not determine conformal scale, projective gauge, torsion, nonmetricity, EPS compatibility, clock integrability, or global topology. Flat force/clock and optical-distortion alternatives remain. Finite tidal responses do not reconstruct full curvature, sources, propagation, or dynamics.

### Reconstruction of quantum mechanics

The records do not force a shared positive operator representation, Born rule, full reversible transformation class, real versus complex scalars, physical tensor composition, or dynamics. Signed, contextual, real, complex, and generalized probabilistic models remain partially compatible.

### A common physical theory

No genuine joint obstruction and no exact backreaction law have been established. Independent reconstruction gaps are not themselves a joint no-go theorem. Quantum matter on a classical background remains an explicit countermodel to claimed necessity of unification.

## G. Next five research targets

### OP-01 — Complete finite stationary comparison closure

The supporting documentation does not define T-P-03–T-P-06 or the meaning of \(W\). Therefore no definition-independent theorem is possible: an interval radius, variance, and additive cost have different relay laws. The following is a complete theorem under an explicit scalar affine-tube model; if \(W\) has another meaning, only the width/relay part must be replaced.

## 1. Explicit assumptions and model

Let \(G=(V,E)\) be a finite directed multigraph. All maps act on the whole real line and have rational coefficients. An edge \(e:u\to v\) is labelled

\[
f_e(x)=a_ex+b_e,\qquad a_e\in\mathbb Q^\times,\quad b_e\in\mathbb Q.
\]

A rational \((R,S,W)\)-realization consists of

\[
A_v(t)=R_vt+S_v,\qquad R_v\in\mathbb Q^\times,\ S_v\in\mathbb Q,
\]

and edge widths \(W_e\in\mathbb Q_{\ge0}\), such that

\[
f_e=A_v\circ A_u^{-1}. \tag{1}
\]

Equivalently,

\[
R_v=a_eR_u,\qquad S_v=a_eS_u+b_e. \tag{2}
\]

Thus

\[
a_e=\frac{R_v}{R_u},\qquad
b_e=S_v-\frac{R_v}{R_u}S_u. \tag{3}
\]

Here \(W_e\) is a symmetric worst-case error measured in the target coordinate:

\[
y\in a_ex+b_e+[-W_e,W_e]. \tag{4}
\]

For two successive channels,

\[
(a_2,b_2,W_2)\circ(a_1,b_1,W_1)
=
\bigl(a_2a_1,\ a_2b_1+b_2,\ |a_2|W_1+W_2\bigr). \tag{5}
\]

Consequently, for a directed relay path \(P=e_1\cdots e_k\),

\[
L_P(W)=
\sum_{i=1}^{k}
\left(\prod_{j=i+1}^{k}|a_{e_j}|\right)W_{e_i}. \tag{6}
\]

A direct tube contains the relay tube precisely when

\[
W_d\ge L_P(W). \tag{7}
\]

If “dominance” means instead that the direct channel is more precise or cheaper, use \(W_d\le L_P(W)\). The theorem permits either inequality, equality, and finite rational bounds.

Only directed physical paths are relays. Traversing an edge backwards below is an algebraic operation used for consistency checking; it does not assert that a physical reverse channel exists.

### Calibration encoding

A full calibration \(A_v=C_v\) is encoded by adding a fixed virtual vertex \(0\), setting \(A_0=\mathrm{id}\), and adding a virtual edge \(0\to v\) labelled \(C_v\).

A demand that a path \(P:u\leadsto v\) have prescribed center map \(h\) is encoded by adding a comparison edge \(u\to v\) labelled \(h\). The resulting cycle is consistent exactly when \(f_P=h\). Virtual edges have no width unless one is explicitly prescribed.

## 2. Affine cycle condition

Affine composition and inversion are

\[
(a_2,b_2)\circ(a_1,b_1)
=(a_2a_1,a_2b_1+b_2),
\]

\[
(a,b)^{-1}
=
\left(\frac1a,-\frac ba\right). \tag{8}
\]

For a closed walk \(C\), replace a backwards-traversed edge by its inverse. If the resulting ordered labels are

\[
h_i(x)=\alpha_ix+\beta_i,\qquad i=1,\dots,k,
\]

then the holonomy \(h_k\circ\cdots\circ h_1\) is

\[
\alpha_C=\prod_{i=1}^k\alpha_i,
\qquad
\beta_C=
\sum_{i=1}^k
\left(\prod_{j=i+1}^k\alpha_j\right)\beta_i. \tag{9}
\]

The exact cycle condition is

\[
(\alpha_C,\beta_C)=(1,0). \tag{10}
\]

Thus checking only \(\prod\alpha_i=1\), or using an unweighted sum \(\sum\beta_i\), is insufficient.

## 3. Necessary-and-sufficient theorem

### Affine-relay realization theorem

Under the model above, with a finite list of non-strict rational width and relay demands, a rational \((R,S,W)\)-realization exists if and only if all three conditions hold:

1. **Affine validity.** Every physical, calibration, and comparison map has nonzero slope. If orientation-preserving frames are required, every such slope is positive.

2. **Affine flatness.** Every closed walk in the augmented underlying graph has holonomy \((1,0)\). It is sufficient to check the fundamental cycles of any spanning forest.

3. **Width feasibility.** The rational linear system containing
   - \(W_e\ge0\);
   - prescribed width values and bounds;
   - relay rows \(W_d\mathrel{\bowtie}L_P(W)\), where \(\bowtie\in\{\le,=,\ge\}\);
   - any cycle-width rows \(L_C(W)\mathrel{\bowtie}c_C\);
   - and, when two physical channels are required to be exact tube inverses,
     \[
     W_{\bar e}=\frac{W_e}{|a_e|},
     \]
   
   is feasible.

Condition 3 is a rational linear program because all absolute values apply only to known rational slopes.

### Proof

If frames exist, every directed path telescopes:

\[
f_P=A_v\circ A_u^{-1}.
\]

For a closed walk this is the identity, proving flatness. Formula (5) gives the relay coupling (6), proving necessity of the width rows.

Conversely, choose a root in every augmented weak component. Use vertex \(0\) as the root in anchored components, and set the root potential to the identity in unanchored components. Propagate affine potentials \(P_v\) along a spanning tree, using \(f_e\) or \(f_e^{-1}\) according to traversal direction. Flatness makes \(P_v\) path-independent and gives

\[
f_e=P_v\circ P_u^{-1}
\]

for every edge. Choosing \(A_v=P_v\) and any feasible \(W\) yields a realization. A nonempty rational polyhedron always contains a rational point, so real and rational width feasibility coincide here.

For a complete directed graph, flatness can equivalently be checked from one root \(r\):

\[
f_{ij}=f_{rj}\circ f_{ri}^{-1},
\]

or by all inverse two-cycle and triangle identities. For an incomplete graph, underlying undirected fundamental cycles must be checked; directed cycles alone are not enough.

## 4. Explicit inverse and gauge group

The inverses are

\[
A_v^{-1}(x)=\frac{x-S_v}{R_v},
\qquad
f_e^{-1}(x)=\frac{x-b_e}{a_e}. \tag{11}
\]

As an error relation, the inverse tube is

\[
f_e^{-1}(y)+
\left[-\frac{W_e}{|a_e|},\frac{W_e}{|a_e|}\right]. \tag{12}
\]

Write a normalized potential as

\[
P_v(t)=p_vt+q_v.
\]

In an unanchored component \(c\), every realization is

\[
A_v=P_v\circ B_c,\qquad
B_c(t)=\alpha_ct+\beta_c,\quad \alpha_c\ne0,
\]

so

\[
R_v=p_v\alpha_c,\qquad
S_v=p_v\beta_c+q_v. \tag{13}
\]

Equivalently, the right gauge action \(A_v\mapsto A_v\circ C_c\), with
\(C_c(t)=\gamma_ct+\delta_c\), is

\[
R_v\mapsto R_v\gamma_c,\qquad
S_v\mapsto S_v+R_v\delta_c,\qquad
W_e\mapsto W_e. \tag{14}
\]

For full calibrations, the residual gauge group is

\[
\mathcal G=
\prod_{c\text{ unanchored}}
\operatorname{Aff}_1(\mathbb Q)
=
\prod_{c\text{ unanchored}}
\bigl(\mathbb Q^\times\ltimes\mathbb Q\bigr). \tag{15}
\]

An anchored component has trivial gauge. For orientation-preserving frames, replace \(\mathbb Q^\times\) by \(\mathbb Q_{>0}\). Partial calibrations require substituting (13) into their constraints and computing the resulting stabilizer; the simple anchored/unanchored statement assumes full \(A_v=C_v\) calibrations.

## 5. Finite exact algorithm and certificates

1. Validate all slopes. A zero slope is a local invalid-map certificate.
2. Add virtual calibration and path-comparison edges.
3. Traverse a spanning forest and compute exact rational potentials \(P_v\).
4. For each non-tree edge \(e:u\to v\), compare its label with
   \[
   P_v\circ P_u^{-1}.
   \]
   A mismatch returns the corresponding simple fundamental cycle together with its exact nonidentity holonomy \((\alpha_C,\beta_C)\).
5. Form the rational width LP and solve it exactly.
6. If feasible, return \(P_v\), a rational feasible \(W\), the inverse formulas (11)–(12), and the gauge group (15).
7. If infeasible, convert all rows to
   \[
   CW\le d.
   \]
   A rational Farkas certificate is
   \[
   \lambda\ge0,\qquad
   \lambda^TC=0,\qquad
   \lambda^Td<0. \tag{16}
   \]
   Summing the rows with multipliers \(\lambda\) gives the checkable contradiction \(0\le\lambda^Td<0\).

A returned simple nonidentity cycle is inclusion-minimal as an edge constraint set: every proper edge subset is a forest and is realizable. If “minimal” means globally shortest, enumerate simple cycles in increasing edge count; this is finite but potentially exponential.

For relay constraints, repeatedly delete a row whenever the remaining system is still infeasible to obtain an inclusion-minimal infeasible subsystem. Enumerating row subsets in increasing cardinality gives a minimum-cardinality certificate.

## 6. Exact rational examples

### A. Complete directed graph

Let

\[
A_1(t)=t,\qquad
A_2(t)=2t+1,\qquad
A_3(t)=3t-1.
\]

On the complete directed graph on three vertices,

\[
\begin{aligned}
f_{12}(x)&=2x+1,
&f_{21}(x)&=\frac{x-1}{2},\\
f_{13}(x)&=3x-1,
&f_{31}(x)&=\frac{x+1}{3},\\
f_{23}(x)&=\frac32x-\frac52,
&f_{32}(x)&=\frac23x+\frac53.
\end{aligned}
\]

Choose

\[
(W_{12},W_{21},W_{13},W_{31},W_{23},W_{32})
=
\left(
\frac14,\frac18,\frac34,\frac14,\frac13,\frac29
\right).
\]

Opposite channels are exact tube inverses. Also,

\[
f_{23}\circ f_{12}=3x-1=f_{13},
\]

and for the specified relay \(1\to2\to3\),

\[
L_{1\to2\to3}
=
\frac32\cdot\frac14+\frac13
=
\frac{17}{24}
\le\frac34=W_{13}.
\]

Without an absolute calibration, all frame realizations are

\[
\begin{aligned}
A_1(t)&=\alpha t+\beta,\\
A_2(t)&=2\alpha t+2\beta+1,\\
A_3(t)&=3\alpha t+3\beta-1,
\end{aligned}
\qquad \alpha\in\mathbb Q^\times,\ \beta\in\mathbb Q.
\]

Anchoring \(A_1=\mathrm{id}\) fixes \((\alpha,\beta)=(1,0)\). The explicit inverse frames are

\[
A_1^{-1}(x)=x,\qquad
A_2^{-1}(x)=\frac{x-1}{2},\qquad
A_3^{-1}(x)=\frac{x+1}{3}.
\]

Only the displayed relay demand is imposed; graph completeness does not implicitly impose every possible relay inequality.

### B. Incomplete graph with a coherent four-cycle

Take

\[
A_1=t,\quad
A_2=2t+1,\quad
A_3=3t-1,\quad
A_4=\frac12t+2,
\]

but retain only

\[
1\to2,\qquad2\to3,\qquad3\to4,\qquad1\to4.
\]

The maps are

\[
\begin{aligned}
f_{12}(x)&=2x+1,\\
f_{23}(x)&=\frac32x-\frac52,\\
f_{34}(x)&=\frac16x+\frac{13}{6},\\
f_{14}(x)&=\frac12x+2.
\end{aligned}
\]

There is no directed cycle, but the underlying four-cycle is flat because

\[
f_{34}\circ f_{23}\circ f_{12}
=
\frac12x+2=f_{14}.
\]

Equivalently,

\[
f_{14}^{-1}\circ f_{34}\circ f_{23}\circ f_{12}
=\mathrm{id}.
\]

Let

\[
W_{12}=\frac14,\qquad
W_{23}=\frac13,\qquad
W_{34}=\frac15,\qquad
W_{14}=\frac13.
\]

Then

\[
\begin{aligned}
L_{1\to2\to3\to4}
&=
\frac16\left(\frac32\cdot\frac14+\frac13\right)+\frac15\\
&=\frac{229}{720}
\le\frac{240}{720}
=\frac13=W_{14}.
\end{aligned}
\]

A missing center map is nevertheless determined within the connected component:

\[
f_{24}=A_4\circ A_2^{-1}
=\frac14x+\frac74.
\]

A missing width is not determined without additional width constraints.

### C. Minimal inconsistent four-cycle

Replace only \(f_{14}\) by

\[
\widehat f_{14}(x)=\frac12x+\frac52.
\]

Then

\[
\widehat f_{14}^{-1}(x)=2x-5,
\]

and the four-cycle holonomy is

\[
\widehat f_{14}^{-1}
\circ f_{34}\circ f_{23}\circ f_{12}(x)
=x-1\ne x.
\]

The underlying graph is exactly a four-cycle, so every proper edge subset is a forest. This is therefore both an inclusion-minimal and a minimum-length four-edge affine inconsistency certificate. It also proves that checking only directed cycles is insufficient.

### D. Relay-dominance violation

Keep the consistent affine centers of the complete example and prescribe

\[
x=W_{12}=\frac14,\qquad
y=W_{23}=\frac13,\qquad
z=W_{13}=\frac23.
\]

Containment dominance requires

\[
z\ge\frac32x+y,
\]

but

\[
z-\left(\frac32x+y\right)
=
\frac23-\frac{17}{24}
=-\frac1{24}.
\]

After substituting fixed widths, this residual is a one-row certificate. If the fixed values remain as LP rows, the following subsystem is infeasible:

\[
-x\le-\frac14,\qquad
-y\le-\frac13,\qquad
z\le\frac23,\qquad
\frac32x+y-z\le0.
\]

The exact Farkas multipliers

\[
\lambda=\left(\frac32,1,1,1\right)
\]

cancel all variables and give

\[
0\le
-\frac38-\frac13+\frac23
=-\frac1{24},
\]

which is the desired rational relay certificate.

If “dominance” instead means \(W_{13}\le L_{1\to2\to3}\), choose \(W_{13}=3/4\); the violation is then

\[
\frac34-\frac{17}{24}=\frac1{24}.
\]

## 7. Why the input contract is necessary

Without the assumptions above, the requested realization-or-cycle/relay dichotomy is false:

- A zero-slope edge on a tree cannot come from invertible frames, but produces no cycle or relay certificate.
- An isolated vertex with contradictory calibrations \(A_v=x\) and \(A_v=x+1\) has no physical cycle. It becomes a two-edge inconsistency only when calibration-anchor edges are allowed in certificates.
- Variances compose as \(a_2^2W_1+W_2\), while costs may compose additively; neither obeys (5).
- The relay list must be finite, or restricted to finitely enumerable simple paths. If all walks are included, a positive-width cycle may be repeated indefinitely.

Thus, under the stated scalar rational tube model, the exact criterion is:

\[
\boxed{\text{invertible affine data}
\;+\;
\text{identity holonomy on every fundamental cycle}
\;+\;
\text{feasible rational relay polyhedron}.}
\]

### OP-02 — Joint scalar flat-inertial realizability


Assume \(1+3\)-dimensional Minkowski spacetime, \(c=1\), future-running ideal proper clocks, and:

- \(L(t)\): separation simultaneous in ship 1’s rest frame;
- \(L_2(\tau)\): separation simultaneous in ship 2’s rest frame;
- \(F_{12}(t)\): ship-2 clock at reception of light emitted by ship 1 at \(t\);
- \(F_{21}(\tau)\): ship-1 clock at reception of light emitted by ship 2 at \(\tau\).

## 1. Canonical inertial model

Fix ship 1 by Poincaré gauge:
\[
X_1(t)=(t,\mathbf 0).
\]
Every inertial ship-2 worldline has the form
\[
\mathbf x_2(q)=\mathbf b+\mathbf v(q-t_*),
\qquad \mathbf b\cdot\mathbf v=0,
\]
with clock
\[
\tau(q)=c_2+\frac{q-t_*}{\gamma},
\qquad
\gamma=(1-v^2)^{-1/2}.
\]
Set
\[
A=v^2,\qquad \beta=b^2,\qquad
X=t-t_*,\qquad Y=\tau-c_2.
\]

The four observables are then
\[
L(t)^2=\beta+A(t-t_*)^2,
\]
\[
L_2(\tau)^2=\beta+A(\tau-c_2)^2,
\]
and the two signal directions lie on the same centered conic
\[
\boxed{X^2-2\gamma XY+Y^2=\beta.}
\]
Explicitly,
\[
F_{12}(t)
=c_2+\gamma X+\sqrt{(\gamma^2-1)X^2+\beta},
\]
\[
F_{21}(\tau)
=t_*+\gamma Y+\sqrt{(\gamma^2-1)Y^2+\beta}.
\]

Thus \(L^2\) and \(L_2^2\) have the same quadratic coefficient \(A\) and the same vertex value \(\beta\), while their vertex abscissas are the center coordinates \(t_*,c_2\) of the signal conic.

---

## 2. Complete finite semialgebraic criterion

Let the finite data be
\[
L(t_i)=\ell_i,\qquad
F_{12}(t_j)=f_j,\qquad
F_{21}(\tau_k)=g_k,\qquad
L_2(\tau_n)=\lambda_n.
\]

After rejecting conflicting outputs at repeated input nodes, the data admit one flat inertial realization if and only if there exist
\[
\boxed{\gamma\ge1,\qquad \beta\ge0,\qquad t_*,c_2\in\mathbb R}
\]
satisfying the following finite polynomial system.

### Distance channels
Require \(\ell_i,\lambda_n\ge0\) and
\[
\boxed{
\gamma^2(\ell_i^2-\beta)
=(\gamma^2-1)(t_i-t_*)^2
}
\qquad\forall i,
\]
\[
\boxed{
\gamma^2(\lambda_n^2-\beta)
=(\gamma^2-1)(\tau_n-c_2)^2
}
\qquad\forall n.
\]

### Ship \(1\to2\) signals
For every \(j\),
\[
\boxed{
(t_j-t_*)^2
-2\gamma(t_j-t_*)(f_j-c_2)
+(f_j-c_2)^2
=\beta,
}
\]
together with the future-directed condition
\[
\boxed{
\gamma(f_j-c_2)-(t_j-t_*)\ge0.
}
\]

### Ship \(2\to1\) signals
For every \(k\),
\[
\boxed{
(g_k-t_*)^2
-2\gamma(g_k-t_*)(\tau_k-c_2)
+(\tau_k-c_2)^2
=\beta,
}
\]
and
\[
\boxed{
(g_k-t_*)-\gamma(\tau_k-c_2)\ge0.
}
\]

The inequalities select reception on the future light cone rather than the advanced intersection.

This is a finite existential semialgebraic criterion. For every fixed sampling pattern, Tarski–Seidenberg or CAD eliminates \((\gamma,\beta,t_*,c_2)\) to give a quantifier-free Boolean combination of polynomial conditions in the samples.

### Reconstruction from any feasible witness

Set
\[
\boxed{
v=\sqrt{1-\gamma^{-2}},\qquad b=\sqrt{\beta}.
}
\]
Choose, for example,
\[
\mathbf v=(v,0,0),\qquad \mathbf b=(0,b,0),
\]
and define
\[
\mathbf x_2(q)=\mathbf b+\mathbf v(q-t_*),
\qquad
\tau(q)=c_2+\frac{q-t_*}{\gamma}.
\]
The equations reproduce all distance samples, and the branch inequalities ensure that every signal sample is the correct future reception. Hence the criterion is both necessary and sufficient.

---

## 3. Eliminated form when the distance data identify the parameters

Suppose there are at least three distinct \(L\)-nodes, at least two distinct \(L_2\)-nodes, and \(v>0\). Put
\[
y_i=\ell_i^2,\qquad z_n=\lambda_n^2.
\]

The criterion becomes:

1. All \(y_i\) lie on one quadratic
   \[
   y=At^2+pt+q.
   \]

2. All \(z_n\) lie on
   \[
   z=A\tau^2+p_\tau\tau+q_\tau
   \]
   with the same leading coefficient \(A\).

3. Strict timelikeness:
   \[
   \boxed{0<A<1.}
   \]

4. The vertex values are equal and nonnegative:
   \[
   \boxed{
   4Aq-p^2
   =4Aq_\tau-p_\tau^2
   \ge0.
   }
   \]

5. With
   \[
   t_*=-\frac{p}{2A},\qquad
   c_2=-\frac{p_\tau}{2A},
   \]
   \[
   \beta=q-\frac{p^2}{4A}
        =q_\tau-\frac{p_\tau^2}{4A},
   \qquad
   \gamma=(1-A)^{-1/2},
   \]
   every signal sample satisfies its conic equation and future-branch inequality from Section 2.

Given three distinct \(L\)-nodes,
\[
A=
\frac{
\dfrac{y_3-y_2}{t_3-t_2}
-\dfrac{y_2-y_1}{t_2-t_1}
}{t_3-t_1}.
\]
Convenient reconstruction formulas are
\[
t_*=
\frac{t_1+t_2}{2}
-\frac{y_1-y_2}{2A(t_1-t_2)},
\]
\[
c_2=
\frac{\tau_1+\tau_2}{2}
-\frac{z_1-z_2}{2A(\tau_1-\tau_2)},
\]
\[
\boxed{
v=\sqrt A,\qquad
b=\sqrt{y_1-A(t_1-t_*)^2}.
}
\]

All additional quadraticity tests can be written as vanishing \(4\times4\) determinants with rows \((1,t_i,t_i^2,y_i)\), and similarly for \(L_2\).

### Signal-only reconstruction

Use \((x,y)=(t_j,f_j)\) for \(F_{12}\), and transpose \(F_{21}\) samples:
\[
(x,y)=(g_k,\tau_k).
\]
The raw conic is
\[
x^2+y^2-2\gamma xy+\alpha x+\delta y+\epsilon=0.
\]
Therefore every signal point gives the linear equation
\[
(-2xy,\ x,\ y,\ 1)
\begin{pmatrix}
\gamma\\ \alpha\\ \delta\\ \epsilon
\end{pmatrix}
=-(x^2+y^2).
\]
If four such rows have rank \(4\), then for \(\gamma>1\),
\[
t_*=\frac{\alpha+\gamma\delta}{2(\gamma^2-1)},
\qquad
c_2=\frac{\gamma\alpha+\delta}{2(\gamma^2-1)},
\]
\[
\beta=
-\epsilon-
\frac{\alpha^2+2\gamma\alpha\delta+\delta^2}
     {4(\gamma^2-1)}.
\]

The center must agree with the distance quadratics:
\[
\boxed{
\alpha+\gamma\delta=-\gamma^2p,
\qquad
\gamma\alpha+\delta=-\gamma^2p_\tau.
}
\]

---

## 4. Comoving stratum \(v=0\)

When \(\gamma=1\), only
\[
\kappa:=c_2-t_*
\]
is identifiable. The exact condition is that there exist \(b\ge0\) and \(\kappa\in\mathbb R\) such that
\[
\ell_i=b,\qquad \lambda_n=b,
\]
\[
f_j-t_j=b+\kappa,
\qquad
g_k-\tau_k=b-\kappa
\]
for every available sample. Missing channels simply impose no equation.

The transformation
\[
(t_*,c_2)\longmapsto(t_*+h,c_2+h)
\]
does not change the observables.

Sparse nonnegative data are not automatically feasible. For example,
\[
L(0)=L_2(0)=0,\qquad
F_{12}(0)=F_{21}(0)=1
\]
has no realization: \(v>0\) forces \(\beta=t_*=c_2=0\), contradicting the signal conic, while \(v=0\) would require both \(\kappa=1\) and \(-\kappa=1\).

---

## 5. Residual rotational freedom

For a fixed scalar witness \((v,b,t_*,c_2)\), the spatial realizations are
\[
\mathcal O_{v,b}
=
\left\{
(\mathbf v,\mathbf b):
|\mathbf v|=v,\ |\mathbf b|=b,\ 
\mathbf v\cdot\mathbf b=0
\right\}.
\]
This is one orbit of the residual \(SO(3)\) gauge:

| Regime | Orbit | \(SO(3)\) stabilizer |
|---|---:|---:|
| \(v>0,\ b>0\) | \(SO(3)\) | trivial |
| \(v>0,\ b=0\) | \(S^2\) | \(SO(2)\) |
| \(v=0,\ b>0\) | \(S^2\) | \(SO(2)\) |
| \(v=0,\ b=0\) | point | \(SO(3)\) |

If improper rotations are admitted, the corresponding stabilizers are
\[
\mathbb Z_2,\quad O(2),\quad O(2),\quad O(3).
\]

For data-poor samples there may be several scalar witnesses; the full realization set is then a union of these rotational orbits.

---

## 6. Exact realization certificate

Take
\[
v=\frac35,\qquad b=4,\qquad
t_*=c_2=0,\qquad
\gamma=\frac54.
\]
One realization is
\[
\mathbf x_2(q)=\left(\frac35q,4,0\right),
\qquad
\tau(q)=\frac45q.
\]

Use the samples
\[
L,\ L_2:
\quad
(0,4),\quad
(5,5),\quad
\left(\frac{25}{2},\frac{17}{2}\right),
\]
where the first coordinate is \(t\) for \(L\) and \(\tau\) for \(L_2\), and
\[
F_{12}:
(-4,0),\ (0,4),\ (4,10),\ (10,21),
\]
\[
F_{21}:
(-4,0),\ (0,4),\ (4,10),\ (10,21),
\]
where \(F_{21}\) pairs are \((\tau,g)\).

Indeed,
\[
L(s)^2=L_2(s)^2=16+\frac9{25}s^2,
\]
and
\[
F_{12}(s)=F_{21}(s)
=\frac54s+\sqrt{\frac9{16}s^2+16}.
\]
The signal points, with the \(F_{21}\) pairs transposed, satisfy
\[
x^2-\frac52xy+y^2=16
\]
on the correct future-directed branches. Thus the exact reconstructed tuple is
\[
\boxed{(v,b,t_*,c_2)=\left(\frac35,4,0,0\right).}
\]

---

## 7. Exact infeasibility certificates

Unlisted channels may be taken empty.

### (a) Superluminal \(A\)

Take
\[
L:(0,1),\ (1,\sqrt5),\ (2,\sqrt{17}).
\]
The unique quadratic through \(L^2\) is
\[
L(t)^2=1+4t^2,
\]
so its second divided difference is
\[
A=4.
\]
Every timelike realization requires \(A=v^2<1\). Hence the data are infeasible.

### (b) Negative \(b^2\)

Take
\[
L:(4,\sqrt3),\ (6,2\sqrt2),\ (8,\sqrt{15}).
\]
The fitted quadratic is
\[
L(t)^2=\frac14t^2-1.
\]
Thus \(A=\frac14,p=0,q=-1\), and every realization would satisfy
\[
4A\beta=4Aq-p^2=-1.
\]
This contradicts \(\beta=b^2\ge0\).

### (c) Vertex mismatch

Take
\[
L:(0,1),\ (2,\sqrt2),\ (4,\sqrt5),
\]
\[
L_2:(0,2),\ (2,\sqrt5),\ (4,2\sqrt2).
\]
Then
\[
L(t)^2=1+\frac14t^2,
\qquad
L_2(\tau)^2=4+\frac14\tau^2.
\]
Both demand \(A=\frac14\), but their vertex values demand respectively
\[
b^2=1,\qquad b^2=4.
\]
Equivalently,
\[
(4Aq-p^2)-(4Aq_\tau-p_\tau^2)=1-4=-3\ne0.
\]

### (d) Clock-offset conflict

Keep the exact \(L,L_2\) samples from Section 6, which uniquely give
\[
A=\frac9{25},\quad
\gamma=\frac54,\quad
t_*=c_2=0,\quad
\beta=16.
\]
Replace the \(F_{12}\) samples by
\[
(-4,1),\quad(0,5),\quad(4,11),\quad(10,22).
\]
Their signal matrix has determinant \(1120\), and the unique fitted conic coefficients are
\[
(\gamma,\alpha,\delta,\epsilon)
=
\left(\frac54,\frac52,-2,-15\right).
\]
Signal-only reconstruction therefore gives
\[
t_*=0,\qquad c_2=1,\qquad \beta=16,
\]
whereas \(L_2\) requires \(c_2=0\).

Since \(p_\tau=0\), the exact cross-channel residual is
\[
\gamma\alpha+\delta+\gamma^2p_\tau
=
\frac54\frac52-2
=
\frac98\ne0.
\]
Thus the obstruction is precisely the shared clock-offset condition.

---

## 8. Explicit noninertial interpolation

The criterion proves inertial realizability; it cannot certify that the actual ship is inertial.

For an arbitrary timelike ship-2 trajectory \(\mathbf x(t)\), let
\[
r(t)=|\mathbf x(t)|
\]
and let \(\tau(t)\) be its proper clock. Then
\[
L(t)=r(t),
\]
and the instantaneous-rest-frame separation satisfies
\[
L_2(\tau(t))^2
=r(t)^2-\bigl(\mathbf x(t)\cdot\dot{\mathbf x}(t)\bigr)^2
=r(t)^2\bigl(1-\dot r(t)^2\bigr).
\]
Moreover,
\[
F_{12}(t_e)=\tau(q)
\quad\text{where}\quad q-r(q)=t_e,
\]
and
\[
F_{21}(\tau(q))=q+r(q).
\]
Hence all four channels depend only on \(r(t)\) and \(\tau(t)\).

Start with an inertial realization having \(b>0,v>0\):
\[
r(t)=\sqrt{b^2+v^2(t-t_*)^2},
\qquad
s(t)=\arctan\!\frac{v(t-t_*)}{b}.
\]
For \(0<\theta<\pi\), \(\theta\ne\pi/2\), define the unit-speed small circle
\[
\widehat{\mathbf n}_\theta(s)=
\left(
\sin\theta\cos\frac{s}{\sin\theta},
\sin\theta\sin\frac{s}{\sin\theta},
\cos\theta
\right)
\]
and the accelerated trajectory
\[
\boxed{
\mathbf x_{\rm tw}(t)
=r(t)\widehat{\mathbf n}_\theta(s(t)).
}
\]
Since
\[
\left|\frac{d\widehat{\mathbf n}_\theta}{ds}\right|=1,
\qquad
\dot s=\frac{bv}{r^2},
\]
one obtains
\[
|\dot{\mathbf x}_{\rm tw}|^2
=\dot r^2+r^2\dot s^2=v^2.
\]
Thus it has exactly the same \(r(t)\) and proper clock
\[
\tau(t)=c_2+\frac{t-t_*}{\gamma},
\]
so all four complete observable functions are unchanged. Nevertheless,
\[
\left|\ddot{\mathbf x}_{\rm tw}(t_*)\right|
=\frac{v^2}{b}|\cot\theta|>0,
\]
so the trajectory is not inertial.

For the realization certificate, take
\[
r(t)=\sqrt{16+\frac9{25}t^2},
\qquad
s(t)=\arctan\frac{3t}{20},
\qquad
\theta=\frac{\pi}{3}.
\]
This accelerated ship reproduces not only the finite samples but the entire four-channel history exactly.

Therefore the criterion characterizes **inertial realizability**, not actual inertial motion; angular/bearing information or further dynamical assumptions are needed for the stronger conclusion.

### OP-03 — Finite discriminator between geometric tides and flat force/clock models


The answer is conditional because a universal force law, clock law, and propagation law do **not** determine how spin, polarization, or frames are transported.

- If the flat theory fixes a no-anomalous-transport law, the smallest additional record is **one closed two-path comparison of a transported direction**. In a suitable example, the entire obstruction is one nonzero relative angle at reunion.
- If the flat theory may independently choose its vector-transport law, the classes are exactly record-equivalent; no finite or infinite record distinguishes them.

## 1. Two explicit model classes

Let \(U\) be a contractible spacetime region.

### Metric class \(\mathsf M\)

A model is a smooth Lorentzian metric \(g\), with:

\[
\nabla^g_u u=0,
\qquad
\tau[\gamma]=\int_\gamma \sqrt{-g(u,u)}\,d\lambda ,
\]

light generated by

\[
H_g(x,p)=\tfrac12 g^{ab}p_ap_b=0,
\]

and an ideal marked connection frame transported by

\[
\nabla^g_u E_A=0.
\]

At a piecewise-geodesic corner, the frame is copied at the coincidence event. This is an ideal connection probe; the ordinary-gyroscope variant is treated below.

### Flat, fixed-transport class \(\mathsf F_0\)

A model is

\[
(\eta,C,L,H),
\]

where:

- \(\eta\) is a prescribed flat Lorentz metric;
- \(C^a{}_{bc}=C^a{}_{cb}\) is a universal velocity-quadratic force;
- \(L(x,u)\) is a positive degree-one clock functional;
- \(H(x,p)\) is the optical Hamiltonian.

The laws are

\[
\nabla^\eta_u u+C(u,u)=0,\qquad
\tau[\gamma]=\int_\gamma L(x,u)\,d\lambda ,
\]

with rays generated by \(H=0\), while marked frames obey the fixed no-anomalous rule

\[
\nabla^\eta_u E_A=0.
\]

Frame comparisons at a common event are faithful: identical vectors give zero mismatch.

## 2. Exact equivalence of all existing trajectory/clock/ray records

Given any \(g\) and the prescribed flat \(\eta\), define the connection-difference tensor

\[
D(X,Y)=\nabla^g_XY-\nabla^\eta_XY.
\]

Choose in \(\mathsf F_0\)

\[
C=D,\qquad
L(x,u)=\sqrt{-g(u,u)},\qquad
H(x,p)=\tfrac12 g^{ab}p_ap_b .
\]

Then

\[
\nabla^\eta_u u+D(u,u)=0
\quad\Longleftrightarrow\quad
\nabla^g_u u=0.
\]

Thus the massive-trajectory differential equations are identical. Their complete variational equations are therefore identical as well, so directional-response and second-difference tables agree to every finite order. Clock readings and light rays also agree exactly.

Consequently, the Rindler countermodel, nonaffinity data, tidal response tables, clock cycles, and propagation records cannot distinguish these classes. This is an exact redescription, not merely finite-data fitting.

## 3. The finite additional record

Choose two recorded paths

\[
\alpha,\beta:p\longrightarrow q.
\]

Align two marked frames at \(p\), transport one along each path, and compare them at \(q\). Define the relative transporter

\[
K_{\alpha\beta}
   =(P_\beta)^{-1}P_\alpha:T_pU\to T_pU .
\]

Under a change of frame at \(p\), \(K\) is conjugated, so the statement \(K=I\) or \(K\neq I\) is representation-independent.

For \(\mathsf F_0\), flatness and contractibility imply path-independent parallel transport:

\[
K_{\alpha\beta}^{\mathsf F_0}=I.
\]

For \(\mathsf M\),

\[
K_{\alpha\beta}^{\mathsf M}
  =(P^g_\beta)^{-1}P^g_\alpha
  =\operatorname{Hol}_g(\alpha\beta^{-1}),
\]

which may be nonidentity.

Hence, if \(\mathcal B_g\) is any finite record containing only the pre-existing trajectory, clock, ray, and response operations, then

\[
\boxed{
\mathcal B_g\cup\{K_{\alpha\beta}\}
\text{ is realizable in }\mathsf F_0
\iff
K_{\alpha\beta}=I .
}
\]

The reverse implication uses the construction \(C=D,\ L=L_g,\ H=H_g\); the forward implication follows from flat holonomy.

If \(R^g\neq0\) at a point, there are \(X,Y,V\) and sufficiently small loops such that

\[
K V
 =V+\varepsilon^2R^g(X,Y)V+O(\varepsilon^3)\neq V.
\]

Thus nonzero curvature guarantees the existence of a finite obstructing loop, although not every chosen loop must detect it.

## 4. One exact finite example

On a contractible patch take

\[
g=-dt^2+dz^2+
R^2\left(d\theta^2+\sin^2\theta\,d\phi^2\right).
\]

Choose three events \(p,r,q\) so that:

- one future-timelike route is \(p\to r\to q\);
- a second future-timelike route is \(p\to q\);
- their spatial projections are the three geodesic sides of a spherical triangle of area \(A\).

Choose the time separations large enough that every segment is timelike. Align two sphere-tangent marked directions at \(p\), transport one along each route, and compare them at \(q\). Gauss–Bonnet gives the exact relative angle

\[
\theta=\frac{A}{R^2}\pmod{2\pi}.
\]

Choose \(0<A<2\pi R^2\). The finite record is then

\[
\{p,r,q;\ \text{three segments};\ \text{initial alignment};\
\theta=A/R^2\}.
\]

All trajectory, clock, ray, and response entries are reproduced in \(\mathsf F_0\) using \(C=D\), \(L=L_g\), and \(H=H_g\), but flat parallel transport predicts \(\theta=0\). Therefore this record is exactly nonrealizable in \(\mathsf F_0\).

## 5. Minimality

This is a structural minimum:

1. **No old-type record suffices.** The construction above matches all trajectory, clock, propagation, and response records exactly, including scalar records around cycles.
2. **A tree has no frame-invariant transport defect.** If an edge transporter transforms as
   \[
   T_e\mapsto G_{t(e)}T_eG_{s(e)}^{-1},
   \]
   then on a tree the vertex frames \(G_v\) can be chosen recursively so every \(T_e=I\).
3. **The first invariant is a cycle product.** Thus the graph must change from \(b_1=0\) to \(b_1=1\).
4. **The transported object must transform nontrivially.** Ordinary scalar clocks do not register Lorentz-connection holonomy.

For the spherical example, one marked direction and one relative angle suffice. For an unknown general Lorentz holonomy, a full tetrad comparison is the robust one-cycle test: a chosen vector might lie on a fixed axis, and the holonomy might be a boost rather than a spatial rotation.

## 6. Ordinary gyroscopes

A torque-free gyro in the flat theory generally follows \(\eta\)-Fermi–Walker transport, not \(\eta\)-parallel transport. Accelerated flat-space paths can then acquire Thomas–Wigner rotation. In that version the flat prediction is

\[
K_{\mathsf F}
 =
\bigl(P^{\eta,\mathrm{FW}}_\beta\bigr)^{-1}
P^{\eta,\mathrm{FW}}_\alpha,
\]

and the exact obstruction is

\[
\boxed{K_{\rm observed}\neq K_{\mathsf F}.}
\]

It is not simply “nonzero rotation.” The background \(\eta\) and the gyro law must be fixed well enough to calculate the Thomas–Wigner contribution.

## 7. Exact record-equivalence counterexample

If the flat class is enlarged to allow an arbitrary universal vector-transport tensor \(Q\),

\[
\nabla^\eta_uV+Q(u,V)=0,
\]

choose

\[
Q=D=\nabla^g-\nabla^\eta.
\]

Then

\[
\nabla^\eta_uV+D(u,V)=0
\quad\Longleftrightarrow\quad
\nabla^g_uV=0.
\]

Together with \(C=D\), \(L=L_g\), and \(H=H_g\), every trajectory, clock, ray, response table, and frame holonomy agrees exactly. The two descriptions are then record-equivalent for all finite and infinite records; the flat background is empirically idle.

## Verdict

\[
\boxed{\text{Fixed flat transport: one cycle carrying one direction is minimal.}}
\]

A single nonzero relative angle can be an exact finite obstruction.

\[
\boxed{\text{Freely adjustable vector transport: no obstruction exists.}}
\]

Therefore curvature is not inferred from nonaffinity or second differences. It is tested here through a closed-path transport commutator, and only after the competing theory’s transport law has been explicitly fixed. Narrower flat classes—such as those allowing only a scalar clock factor, isotropic refractive index, or restricted force potential—may already fail earlier; that depends on their precise restrictions.


# 1. Review of the three supplied derivations

| Derivation | Audit verdict |
|---|---|
| **OP-01 — Stationary comparison closure** | **Correct as a new affine-tube theorem, but not as closure of the original OP-01.** It silently changes the original $(R,S,W)$: the original $R_{ij}$ are rate ratios, $S_{ij}$ symmetric comparisons, and $W_{ij}$ antisymmetric offsets; the derivation instead uses $R_v,S_v$ for affine frame coefficients and $W_e$ for channel width. The holonomy, linear-program, gauge, and Farkas-certificate arguments are otherwise sound. The original stationary $(R,S,W)$ closure remains open. |
| **OP-02 — Joint scalar inertial realizability** | **Substantially correct.** The common signal conic, future-branch inequalities, finite semialgebraic criterion, degenerate comoving stratum, and exact infeasibility examples are valid. One arithmetic correction is required in the noninertial interpolation. |
| **OP-03 — Geometric tides versus flat force/clock models** | **Accepted with its stated qualifications.** It correctly identifies frame holonomy as the new distinction when flat transport is fixed, and exact record-equivalence when flat vector transport is freely adjustable. Its minimality is relative to the previously admitted record types and to the chosen marked-direction probe, not universal over every possible gauge charge or instrument. |

## Required correction to OP-02

The twirled-trajectory construction remains valid, but its acceleration was evaluated incorrectly. At $t=t_*$, write

$$
\mathbf n_0=\widehat{\mathbf n}_\theta(0)=(0,0,\cos\theta),
\qquad
\mathbf n_0''=\left(0,-\frac1{\sin\theta},0\right).
$$

Since $r(t_*)=b$, $\dot r(t_*)=0$, $\ddot r(t_*)=v^2/b$, $\dot s(t_*)=v/b$, and $\ddot s(t_*)=0$,

$$
\ddot{\mathbf x}_{\rm tw}(t_*)
=
\frac{v^2}{b}\left(\mathbf n_0+\mathbf n_0''\right).
$$

Therefore

$$
\boxed{
\left|\ddot{\mathbf x}_{\rm tw}(t_*)\right|^2
=
\frac{v^4}{b^2}
\left(\cos^2\theta+\frac1{\sin^2\theta}\right).
}
$$

This is nonzero for every admitted $\theta$, so the trajectory is genuinely noninertial. The central conclusion—identical scalar channels despite acceleration—survives.

For the displayed parameters $v=3/5$, $b=4$, $\theta=\pi/3$,

$$
\left|\ddot{\mathbf x}_{\rm tw}(0)\right|
=
\frac9{100}\sqrt{\frac{19}{12}},
$$

not $\frac9{100}|\cot(\pi/3)|$.

---

# 2. OP-04 — Minimal finite phase-and-composition realization class

## 2.1 Result

The EXP-12–15 records admit a precise realization hierarchy, but **not a unique Hilbert-space reconstruction**:

1. **A minimal operational GPT exists** exactly when the finite tables are nonnegative, normalized, and compatible with the declared operational equivalences.
2. **Real and complex two-level quantum models are distinguishable only after adding further state, measurement, or composition demands.** Bell violation and the present interference tables do not distinguish them.
3. **The isotropic CHSH family has an exact three-way classification:**
   \[
   \begin{array}{c|c}
   \text{Realization class}&\text{Admitted }\eta\\ \hline
   \text{Positive classical joint}&0\le\eta\le\frac12\\[2pt]
   \text{Real or complex quantum model}&0\le\eta\le\frac1{\sqrt2}\\[2pt]
   \text{General no-signaling GPT}&0\le\eta\le1
   \end{array}
   \]
4. **Local tomography is necessary for ordinary complex-qubit tensor composition but fails in real quantum mechanics.** It still does not, by itself, force complex quantum mechanics: general no-signaling theories also use product-statistics completion.
5. A unique complex Hilbert realization therefore remains **NOT DERIVED** without an explicit target-geometry or Born-rule certificate.

## 2.2 Operational equivalences and the free GPT construction

Let the record contain preparations $p$, measurements $m$, and outcome probabilities

$$
P(o\mid p,m).
$$

The required operational equivalences are:

$$
p\sim p'
\iff
P(o\mid p,m)=P(o\mid p',m)
\quad\forall m,o,
$$

$$
m\sim m'
\iff
P(o\mid p,m)=P(o\mid p,m')
\quad\forall p,o.
$$

For sequential operations $w,w'$, require

$$
w\sim w'
\iff
P(o\mid w(p),m)=P(o\mid w'(p),m)
$$

for every preparation $p$, subsequent measurement $m$, and outcome $o$.

A repeated label such as $A_0$ in two Bell contexts must denote the **same operational effect**. Replacing it by two unrelated context-indexed effects changes the reconstruction problem.

### Theorem OP-04-A — Minimal operational GPT realization [PROVED]

Nonnegative, normalized finite records consistent with these equivalences always have a convex operational realization:

1. Map each preparation class $[p]$ to its vector of outcome probabilities.
2. Let the state cone $K$ be the convex hull of these vectors, closed under the recorded mixtures and coarse-grainings.
3. Map each measurement-outcome class $[m,o]$ to the corresponding affine evaluation functional on $K$.
4. Let the order unit $u$ be the certain-outcome functional, with $u(\rho)=1$ for normalized $\rho$.
5. Let effects be generated by the recorded outcome functionals, complements, and coarse-grainings.

All recorded probabilities are recovered affinely. State/effect positivity holds by construction. Preparation and measurement labels are forgotten exactly when the procedures are operationally indistinguishable.

**Boundary.** Unmeasured preparations, effects, and compositions remain underdetermined. Sequential operations become affine state transformations only if preservation of all recorded convex mixtures is independently demanded.

## 2.3 Hilbert specialization

A finite-dimensional quantum certificate must supply:

- a density operator $\rho\succeq0$ with $\operatorname{Tr}\rho=1$;
- effects $0\preceq E_o\preceq I$ with $\sum_oE_o=I$;
- the Born identity
  \[
  P(o)=\operatorname{Tr}(\rho E_o);
  \]
- the allowed state preparation, transformation, and composition rules.

For **real quantum mechanics**, $\rho$ and $E_o$ are real symmetric. For **complex quantum mechanics**, they are Hermitian. A global unitary change of basis is representation gauge. Squaring amplitudes forgets phase; restricting to local product statistics can forget additional nonlocal state information.

## 2.4 Exact CHSH classification

Take

$$
\rho_v=
v|\Phi^+\rangle\langle\Phi^+|
+(1-v)\frac{I_4}{4},
\qquad
|\Phi^+\rangle=\frac{|00\rangle+|11\rangle}{\sqrt2},
$$

with settings

$$
A_0=Z,\qquad A_1=X,
$$

$$
B_0=\frac{Z+X}{\sqrt2},\qquad
B_1=\frac{Z-X}{\sqrt2}.
$$

These operators and $\rho_v$ may all be chosen real. Direct evaluation gives

$$
E_{00}=E_{01}=E_{10}=\frac{v}{\sqrt2},
\qquad
E_{11}=-\frac{v}{\sqrt2}.
$$

Setting $v=\sqrt2\eta$ reproduces the entire isotropic family in EXP-12 whenever $\eta\le1/\sqrt2$.

If $\eta>1/\sqrt2$, then $S=4\eta>2\sqrt2$. For any $\pm1$-valued quantum observables, the CHSH operator satisfies

$$
\mathcal B^2
=
4I-[A_0,A_1]\otimes[B_0,B_1],
\qquad
\|\mathcal B\|\le2\sqrt2,
$$

so no real- or complex-Hilbert realization exists. The PR point $\eta=1$ is nevertheless a valid no-signaling GPT behavior.

This proves the displayed classification and shows that the records do **not** identify real versus complex quantum theory.

## 2.5 Additional single-system demand: three mutually unbiased bases

Add three preparations $Z_+,X_+,Y_+$ and three sharp measurements $Z,X,Y$, with

$$
P(+\mid i\text{ prepared},j\text{ measured})
=
\begin{cases}
1,&i=j,\\[2pt]
\frac12,&i\ne j.
\end{cases}
$$

Complex qubit realizations are

$$
|0\rangle,\qquad
\frac{|0\rangle+|1\rangle}{\sqrt2},\qquad
\frac{|0\rangle+i|1\rangle}{\sqrt2}.
$$

A rebit has only real state vectors on a circle. Pairwise overlap $1/2$ requires direction differences $\pi/4$ modulo $\pi/2$. No three real directions satisfy this pairwise condition. Thus this finite table is:

- realizable in the complex qubit;
- **not realizable in the two-dimensional rebit**.

It does not rule out real quantum mechanics in higher Hilbert dimensions.

## 2.6 Additional composition demand: local tomography

Real quantum composition fails local tomography. Define

$$
\rho_0=\frac{I\otimes I}{4},
\qquad
\rho_1=\frac{I\otimes I+Y\otimes Y}{4}.
$$

Both are real symmetric positive states. Every local real-symmetric effect is a linear combination of $I,X,Z$. Since

$$
\operatorname{Tr}(YI)=\operatorname{Tr}(YX)=\operatorname{Tr}(YZ)=0,
$$

all product-local measurement statistics of $\rho_0$ and $\rho_1$ coincide. Yet

$$
\operatorname{Tr}\!\left[\rho_0(Y\otimes Y)\right]=0,
\qquad
\operatorname{Tr}\!\left[\rho_1(Y\otimes Y)\right]=1.
$$

Thus a nonlocal $Y\otimes Y$ record distinguishes them although no product-local record does.

Complex two-qubit quantum mechanics has local tomography: the fifteen coefficients in the Pauli expansion of a joint state are fixed by product-local Pauli measurements.

**Audit boundary.** Local tomography separates ordinary complex-qubit composition from real-qubit composition, but does not separate complex quantum mechanics from every GPT. A no-signaling GPT is also completed by its product-setting statistics and can contain PR behavior.

## 2.7 OP-04 closure certificate

| Demand | Operational role | What it selects or excludes |
|---|---|---|
| Nonnegative normalized tables and operational equivalences | Minimal state/effect consistency | Free operational GPT |
| Mixture-affine sequential operations | Affine state transformations | Excludes arbitrary nonlinear root-coordinate dynamics |
| Additive coherent alternatives and quadratic readout | Interference representation | Signed or real-plane amplitude calculus |
| Parallelogram law and positivity | Bilinear positive inner comparison | Required for Hilbert norm interpretation |
| Three MUB preparations and measurements | Third independent two-level coordinate | Excludes the rebit, not higher-dimensional real QM |
| Local tomography for every bipartite composition | Product-local reconstruction | Excludes real quantum composition, not arbitrary GPTs |
| Explicit $\rho,E_o$ and all probability identities | Born-rule certificate | Required for a claimed specific quantum realization |
| No-signaling composition only | Generalized probabilistic composition | Permits PR behavior |

**Final status:** record-class closure is achieved, but **no unique real, complex, or GPT theory is forced**. The smallest additional distinctions are the third-MUB record for the local two-level geometry and the $Y\otimes Y$ witness for composition.

---

# 3. OP-05 — Bounded joint compatibility theorem and conditional obstructions

## 3.1 Explicit joint record and model classes

Let $\Pi$ be a finite set of preparation labels. A label may contain

$$
\pi=(\kappa,r,\text{calibration and relative-preparation data}),
$$

where $\kappa$ is the tidal-preparation record and $r$ is the run identifier.

For each $\pi$, the record is

$$
p_\pi(a,b\mid x,y).
$$

Consider three increasingly restrictive classes:

1. **$\mathcal J_{\rm NS}$:** arbitrary no-signaling operational systems on a classical Lorentzian background, with preparation-dependent models allowed.
2. **$\mathcal J_Q$:** finite-dimensional complex quantum systems on a classical Lorentzian background, with arbitrary preparation-dependent states and local POVMs.
3. **$\mathcal J_0\subset\mathcal J_Q$:** after declared relativistic and frame corrections, the calibrated quantum model is independent of the tidal label $\kappa$.

A further class $\mathcal J_\delta$ replaces $\mathcal J_0$ by the specified law

$$
\phi_\pi^{\rm corr}
=
\phi_\pi^{\rm obs}
-\phi_\pi^{\rm SR}
-\phi_\pi^{\rm frame}
=
\phi_0+\delta\kappa_\pi .
$$

## 3.2 Bounded compatibility theorem [PROVED]

### For $\mathcal J_Q$

A finite family $\{p_\pi\}_{\pi\in\Pi}$ is realizable exactly when **each $p_\pi$ is quantum-realizable**. No additional cross-preparation compatibility equation is required.

### Construction

For each $\pi$, choose a quantum realization on

$$
\mathcal H_\pi
=
\mathcal H_{A,\pi}\otimes\mathcal H_{B,\pi},
$$

with state $\rho_\pi$ and local effects $E_{\pi,a}^x,F_{\pi,b}^y$. Form the block space

$$
\mathcal H=\bigoplus_{\pi\in\Pi}\mathcal H_\pi
$$

and, for positive weights $\lambda_\pi$ summing to $1$, define

$$
\rho=\bigoplus_{\pi\in\Pi}\lambda_\pi\rho_\pi .
$$

For each setting, define blockwise measurements

$$
\mathcal E_a^x=\bigoplus_\pi
\left(E_{\pi,a}^x\otimes I_{B,\pi}\right),
$$

$$
\mathcal F_b^y=\bigoplus_\pi
\left(I_{A,\pi}\otimes F_{\pi,b}^y\right).
$$

They commute:

$$
[\mathcal E_a^x,\mathcal F_b^y]=0.
$$

Conditioning on block $\pi$ returns $p_\pi$ exactly. The block label is the retained preparation record. Coordinate changes on the classical background and unitary changes within each block leave all records invariant.

No-signaling follows within every realized preparation:

$$
\sum_b p_\pi(a,b\mid x,y)
=
\operatorname{Tr}\!\left[
\rho_\pi
\left(E_{\pi,a}^x\sum_bF_{\pi,b}^y\right)
\right]
=
\operatorname{Tr}(\rho_\pi E_{\pi,a}^x),
$$

which is independent of $y$.

### For $\mathcal J_{\rm NS}$

The corresponding realization condition is precisely nonnegativity, normalization, and the no-signaling equations for each $p_\pi$.

### Immediate quantum counterexample

The PR table satisfies every $\mathcal J_{\rm NS}$ condition but has $S=4>2\sqrt2$. Hence it has no $\mathcal J_Q$ realization. Therefore **no-signaling alone is not a sufficient compatibility condition for local quantum operations**.

## 3.3 Conditional tidal-label obstruction

For a calibrated binary phase readout, take

$$
P_\pm(\pi)
=
\frac{1\pm V\cos\phi_\pi^{\rm corr}}2,
\qquad V>0.
$$

### Against $\mathcal J_0$

Set $V=1$ and $\phi_0=0$. Then $\mathcal J_0$ predicts $P_+=1$ for every $\kappa$. The two-record family

$$
P_+(\kappa=0)=1,\qquad
P_+(\kappa=1)=\frac12
$$

is therefore exactly incompatible with $\mathcal J_0$.

This is an obstruction to **tidal independence after calibration**, not to joint Lorentzian/quantum compatibility in general.

### Against a specified $\mathcal J_\delta$

The same second record requires

$$
\cos\delta=0.
$$

Add a third record

$$
P_+(\kappa=2)=\frac12.
$$

The law $\phi=\delta\kappa$ instead predicts

$$
P_+(\kappa=2)
=
\frac{1+\cos(2\delta)}2
=0.
$$

Thus the three-point family excludes that exact phase law.

## 3.4 Calibration drift and backreaction

Let $\phi_r^{\rm drift}$ be an unrestricted run-dependent phase. It can reproduce the same tables without any tidal backreaction. Consequently:

- a nonzero residual cross-dependence can falsify a **fixed, drift-free** model;
- it does not by itself identify backreaction;
- unrestricted drift makes every phase record compatible with a no-backreaction alternative.

A backreaction attribution additionally requires:

1. independently calibrated tidal interventions;
2. a fixed phase reference and tidal-label calibration;
3. an explicitly bounded drift model;
4. randomized preparation order and null runs;
5. a pre-registered residual law.

The coefficient $\delta$ is not representation-independent until the units and origin of $\kappa$ and the phase reference are fixed.

---

### Response

### OP-3.5 — Close OP-05 (Bounded Joint Compatibility)

**Solution:** The bounded compatibility theorem for the joint relativistic–quantum record is established in **Section 3 of the Core Document** (provided at the end of CONTEXT).

#### 1. Bounded Compatibility Theorem (Proved)
For a finite set of preparation labels $\Pi$, let the record be $\{p_\pi(a,b\mid x,y)\}_{\pi\in\Pi}$.
*   **$\mathcal J_Q$ (Quantum on Lorentzian background):** A family is realizable **iff each $p_\pi$ is individually quantum-realizable**. No cross-preparation compatibility condition exists.
    *   *Construction:* Block-diagonal direct sum $\mathcal H = \bigoplus_\pi \mathcal H_\pi$ with blockwise states $\rho_\pi$ and measurements $\mathcal E_a^x, \mathcal F_b^y$. Conditioning on the retained label $\pi$ recovers $p_\pi$ exactly. Microcausality ($[\mathcal E, \mathcal F]=0$) and no-signaling hold within each block.
*   **$\mathcal J_{\rm NS}$ (No-signaling on Lorentzian background):** Realizable **iff each $p_\pi$ satisfies nonnegativity, normalization, and no-signaling equations**.

#### 2. Smallest General Counterexample (No-Signaling Only)
*   **The PR Table** ($\eta=1$, $S=4$): Satisfies all $\mathcal J_{\rm NS}$ conditions (no-signaling, normalized, nonnegative) but violates Tsirelson's bound ($S>2\sqrt{2}$). It has **no realization in $\mathcal J_Q$**. This proves no-signaling alone is insufficient for quantum compatibility.

#### 3. Conditional Tidal-Label Obstructions
*   **Against $\mathcal J_0$ (Tidal independence after calibration):** For calibrated phase readout $P_\pm = \frac{1}{2}(1 \pm V\cos\phi^{\rm corr})$, set $V=1, \phi_0=0$. The two-record family $P_+(\kappa=0)=1$, $P_+(\kappa=1)=1/2$ is **exactly incompatible** with $\mathcal J_0$ (which demands $\phi^{\rm corr}$ constant).
*   **Against $\mathcal J_\delta$ (Specific law $\phi = \delta\kappa$):** The three-record family $P_+(\kappa=0)=1$, $P_+(\kappa=1)=1/2$, $P_+(\kappa=2)=1/2$ excludes the law $\phi=\delta\kappa$ (which predicts $P_+(\kappa=2)=0$ for $\cos\delta=0$).

#### 4. Calibration Drift & Backreaction (Critical Boundary)
*   Unrestricted run-dependent drift $\phi^{\rm drift}_r$ reproduces any tidal-phase table **without backreaction**.
*   **A nonzero residual falsifies only a fixed, drift-free model.** It does not identify backreaction.
*   **Attribution requires:** (1) Independently calibrated tidal interventions, (2) Fixed phase reference & tidal-label calibration, (3) Explicitly bounded drift model, (4) Randomized order & null runs, (5) Pre-registered residual law.
*   **Status:** *General joint gravitational–quantum obstruction: NOT DERIVED.*

---

### OP-06 — Restore and Close the Original Stationary $(R,S,W)$ Problem

**Solution:** The original $(R,S,W)$ problem (defined in **Core Part I.5**) is solved by the theorems in **Core Part I.5 (T-P-04)** and **Core Part I.6 (T-P-05, T-P-06, CM-P-03)**. The "width-based substitution" (Review OP-01) is explicitly rejected per the prompt; the original definitions $R_{ij}=a_j/a_i$, $d_{ij}=b_{ij}/a_j$, $S_{ij}=(d_{ij}+d_{ji})/2$, $W_{ij}=(d_{ij}-d_{ji})/2$ are used.

#### 1. Exact Realization Theorem (Lossless Presentation)
For a finite directed graph of exact-slope affine maps $F_{ij}(x)=R_{ij}x+b_{ij}$ with $R_{ij}=a_j/a_i$:
*   **Necessary & Sufficient Conditions for $(a_i, S_{ij}, W_{ij})$ realization:**
    1.  **Slope Consistency:** $R_{ij}R_{jk}=R_{ik}$ on all directed paths (exact rate groupoid).
    2.  **Origin Gauge:** $W_{ij} \mapsto W_{ij} + h_j - h_i$ under clock-origin shifts $b_{ij} \mapsto b_{ij} + a_j h_j - a_i h_i$. $S_{ij}, R_{ij}$ invariant.
    3.  **Cycle Sums (Holonomy):** $\Omega(\gamma) = \sum_{(i,j)\in\gamma} W_{ij}$ is origin-invariant. On a graph with $m$ edges, $n$ vertices, $c$ components, there are $m-n+c$ independent cycle sums. Triangles suffice only for triangle-generated graphs (e.g., $K_n$).
    4.  **Relay Coupling (T-P-04):** For relay $i\to j\to k$, $E_{ijk} = d_{ij}+d_{jk}-d_{ik} = \Delta^S_{ijk} + \Omega_{ijk}$. If *relay dominance* (direct tube contains relay tube) is imposed: $|\Omega_{ijk}| \le \min\{S_{ij}+S_{jk}-S_{ik}, \dots\}$.

#### 2. Quadratic Signature & Hidden-Null Obstruction (T-P-05, T-P-06, CM-P-03)
*   **Bilinear Lift:** Choose reference $o$, define $B^{(o)}_{ij} = \frac{1}{2}(D_{oi}^2 + D_{oj}^2 - D_{ij}^2)$ where $D_{ij}^2 = 2a_i a_j S_{ij}$ (symmetric comparison). Inverse: $D_{ij}^2 = B_{ii}+B_{jj}-2B_{ij}$.
*   **Signature $(p,q)$:** Determined by Sylvester's law on $B$. $\det B > 0 \Rightarrow$ strict triangle inequalities (Euclidean, $q=0$); $\det B < 0 \Rightarrow$ obstructs sum-of-squares (Lorentzian/mixed signature possible); $\det B = 0 \Rightarrow$ additive degeneracy.
*   **Hidden-Null Countermodel (CM-P-03):** Base $(3,4,5)$ gives $B_3 = \text{diag}(9,16)$. Ship 4: $(25,16,9)$; Ship 5: $(25,16,73)$. Both have **zero diagonal residual** ($\rho=0$) against base, suggesting redundancy. But $D_{45}^2=62 \neq 64$ (predicted). Cross-residual $\delta_{45}=1$, residual block $\det = -1$. **Joint admission requires two new components ($+1, -1$).** Zero diagonal residual $\not\Rightarrow$ permanent redundancy.

#### 3. Complete Gauge Group
*   Unanchored component $c$: $\text{Aff}_1(\mathbb Q) \cong \mathbb Q^\times \ltimes \mathbb Q$ acting as $R_v \mapsto R_v\gamma_c$, $S_v \mapsto S_v + R_v\delta_c$, $W_e \mapsto W_e$.
*   Anchored component (full calibration $A_v=C_v$): Trivial gauge.

#### 4. Acceptance Criterion Examples (Explicit)
| Case | Certificate / Realization |
| :--- | :--- |
| **Complete Graph ($K_3$)** | $A_1=t, A_2=2t+1, A_3=3t-1$. $F_{ij}$ derived. $W_{ij}$ chosen satisfying relay dominance ($W_{13} \ge \frac{3}{2}W_{12}+W_{23}$). Gauge: $(\alpha,\beta) \in \mathbb Q^\times \times \mathbb Q$. |
| **Incomplete 4-Cycle** | $1\to2, 2\to3, 3\to4, 1\to4$. Flatness: $f_{14} = f_{34}\circ f_{23}\circ f_{12}$. Relay: $W_{14} \ge L_{1\to2\to3\to4}(W)$. Missing $f_{24}$ determined: $f_{24}=A_4\circ A_2^{-1}$. |
| **$R_{ij}R_{jk}R_{ki} \neq 1$** | Violates slope consistency (Condition 1). Certificate: Fundamental cycle holonomy $\alpha_C \neq 1$. |
| **Hidden-Null Quadratic Obstruction** | Ships 4 & 5 above. Zero diagonal residual, but joint $2\times2$ residual block $\det=-1$. Requires signature change $(p,q) \to (p+1, q+1)$. |
| **Relay-Order Violation** | Consistent centers, fixed $W_{12}=1/4, W_{23}=1/3, W_{13}=2/3$. Dominance requires $W_{13} \ge 17/24$. Residual $= -1/24$. Farkas certificate $\lambda=(3/2,1,1,1)$ gives $0 \le -1/24$. |

---

### OP-07 — Minimal Directional Record Separating Inertial and Twirled Trajectories

**Solution:** Derived from **Core Review Section 1 (OP-02 Correction)** and **EXP-05/EXP-07**. The twirled trajectory $\mathbf x_{\rm tw}(t) = r(t) \widehat{\mathbf n}_\theta(s(t))$ has identical scalar channels $r(t), \tau(t), F_{12}, F_{21}$ as the inertial transverse flyby $\mathbf x_{\rm in}(t) = (v(t-t_*), b, 0)$ (EXP-07), but differs in bearing (camera-cell record).

#### 1. Corrected Acceleration Formula (Core OP-02 Correction)
At $t=t_*$ (closest approach):
$$ \left|\ddot{\mathbf x}_{\rm tw}(t_*)\right|^2 = \frac{v^4}{b^2}\left(\cos^2\theta + \frac{1}{\sin^2\theta}\right) \neq 0 \quad (\forall \theta \in (0,\pi), \theta \neq \pi/2). $$
The trajectory is genuinely noninertial (accelerated).

#### 2. Bearing Records (Camera Cells / Detector Identity)
*   **Inertial Bearing (Planar):** $\widehat{\mathbf n}_{\rm in}(t) = \frac{(v(t-t_*), b, 0)}{\sqrt{v^2(t-t_*)^2 + b^2}}$. Confined to $x$-$y$ plane ($z=0$). Azimuth $\phi_{\rm in}(t) = \arctan(b/v(t-t_*))$. Elevation $=0$.
*   **Twirled Bearing (Spherical):** $\widehat{\mathbf n}_\theta(s(t)) = \left( \sin\theta \cos\frac{s}{\sin\theta},\ \sin\theta \sin\frac{s}{\sin\theta},\ \cos\theta \right)$.
    *   $s(t) = \arctan\frac{v(t-t_*)}{b}$.
    *   **Elevation:** $\cos\theta \neq 0$ (constant, non-zero for $\theta \neq \pi/2$).
    *   **Azimuth:** $\phi_{\rm tw}(t) = s(t)/\sin\theta = \frac{1}{\sin\theta}\arctan\frac{v(t-t_*)}{b}$.

#### 3. Minimal Discriminating Record
**A single bearing measurement at $t=t_*$ (or any $t$) suffices.**
*   At $t=t_*$: $s=0$.
    *   Inertial: $\widehat{\mathbf n}_{\rm in}(t_*) = (0, 1, 0)$ (Azimuth $\pi/2$, Elevation $0$).
    *   Twirled: $\widehat{\mathbf n}_\theta(0) = (\sin\theta, 0, \cos\theta)$ (Azimuth $0$, Elevation $\theta$).
*   **Distinction:** Non-zero elevation ($\cos\theta \neq 0$) in twirled vs. zero elevation in inertial. Azimuth differs ($0$ vs $\pi/2$).

#### 4. Explicit Sampling & Scalar Channel Proof
*   **Sampling Points:** $t_1 = t_*$ (closest approach). (Optional $t_2 = t_* + \Delta t$ to verify azimuth rate $\dot\phi_{\rm tw} = \dot\phi_{\rm in}/\sin\theta \neq \dot\phi_{\rm in}$).
*   **Scalar Channels Unchanged (Proof):**
    1.  Range: $r_{\rm tw}(t) = |\mathbf x_{\rm tw}| = r(t) = r_{\rm in}(t)$ by construction.
    2.  Proper Time: $\tau_{\rm tw}(t) = \int \sqrt{1-|\dot{\mathbf x}_{\rm tw}|^2} dt = \int \sqrt{1-v^2} dt = \tau_{\rm in}(t)$ since $|\dot{\mathbf x}_{\rm tw}|^2 = v^2$ (Core OP-02 Correction).
    3.  Signal Maps $F_{12}, F_{21}$: Depend only on $r(t), \tau(t)$ (EXP-07, OP-02). Identical $r,\tau \Rightarrow$ identical $F_{12}, F_{21}$.
*   **Camera Record:** Cell identity $q$ tracks bearing $\widehat{\mathbf n}$. Inertial bearing crosses cells in $x$-$y$ plane. Twirled bearing has constant $z$-component $\cos\theta$, crossing different cells (or same cells at different rates due to azimuth scaling $1/\sin\theta$).

**Certificate:** Bearing sequence $\widehat{\mathbf n}_\theta(s(t_*)) = (\sin\theta, 0, \cos\theta)$ vs Inertial $(0,1,0)$. All four scalar channels ($r, \tau, F_{12}, F_{21}$) match exactly. Twirled acceleration non-zero (corrected formula).

---

### OP-08 — Minimum-Cardinality Real/Complex/GPT Discrimination Experiment

**Solution:** **Core Section 2 (OP-04)** provides the complete hierarchy and minimum procedure counts.

#### 1. Realization Hierarchy (Exact Classification)
| Class | CHSH $\eta$ Range | $S=4\eta$ | Key Constraint |
| :--- | :--- | :--- | :--- |
| **Positive Classical Joint** | $0 \le \eta \le 1/2$ | $S \le 2$ | Convex feasibility (T-Q-01) |
| **Real / Complex Quantum (Qubit)** | $0 \le \eta \le 1/\sqrt{2}$ | $S \le 2\sqrt{2}$ | Tsirelson bound (T-Q-01) |
| **General No-Signaling GPT** | $0 \le \eta \le 1$ | $S \le 4$ | Nonnegativity + No-Signaling |

#### 2. Minimum Procedure Counts & Certificates
**A. Local Two-Level Geometry (Single System)**
*   **Target:** Distinguish Rebit (Real Qubit) vs Complex Qubit vs GPT.
*   **Minimal Experiment:** **3 Preparations ($Z_+, X_+, Y_+$) + 3 Measurements ($Z, X, Y$)**. (3 MUBs).
*   **Table:** $P(+\mid i, j) = \delta_{ij} + \frac{1}{2}(1-\delta_{ij})$.
*   **Certificate:**
    *   **Complex Qubit:** Realizable (e.g., $|0\rangle, |+\rangle, |+i\rangle$).
    *   **Rebit:** **NOT Realizable**. Pairwise overlap $1/2$ requires $\pi/4$ separation on great circle; 3 vectors impossible (Core OP-04, Sec 2.5).
    *   **GPT:** Realizable (e.g., square state space / "gbit").
*   **Count:** 6 Procedures (3 Prep + 3 Meas). *Local tomography alone does not force complex QM* (GPTs also satisfy it).

**B. Composition (Bipartite)**
*   **Target:** Distinguish Real Quantum Composition vs Complex Quantum Composition vs GPT Composition.
*   **Minimal Experiment:** **Local Tomography Test on 2 Qubits.**
*   **States:** $\rho_0 = I/4$, $\rho_1 = (I + Y\otimes Y)/4$ (Core OP-04, Sec 2.6).
*   **Measurements:** All local Pauli products ($I,X,Y,Z \otimes I,X,Y,Z$).
*   **Certificate:**
    *   **Complex QM:** Local tomography holds. 15 product expectations fix state. $\rho_0 \neq \rho_1$ distinguished by $\langle Y\otimes Y \rangle$.
    *   **Real QM:** **Local Tomography FAILS.** Local real effects span $I,X,Z$. $\text{Tr}(Y \cdot \{I,X,Z\})=0$. $\rho_0, \rho_1$ have **identical local statistics** but differ globally ($\langle Y\otimes Y \rangle$).
    *   **GPT (No-Signaling):** Composition defined by product statistics. Can realize PR box ($S=4$), violating Tsirelson. Local tomography holds by construction (product completion).
*   **Count:** 2 Preps ($\rho_0, \rho_1$) + 9 Local Measurement Settings (3x3 Pauli) = **11 Procedures** (minimal to witness $Y\otimes Y$ distinction).

#### 3. Acceptance Criterion Satisfaction
*   **Separate Certificates:** Local Geometry (3 MUBs, 6 procs) $\neq$ Composition (Local Tomography, 11 procs).
*   **Explicit Statement:** *"Local tomography alone does not force complex quantum mechanics"* (Core OP-04, Sec 2.7: "A no-signaling GPT is also completed by its product-setting statistics and can contain PR behavior").

---

### OP-09 — Calibration-Invariant Residual for Tidal-Tagged Coherent Trials

**Solution:** **Core Section 3 (OP-05), Sections 3.3 & 3.4** provide the residual, transformation law, and identifiability theorem.

#### 1. Gauge-Invariant Residual
For calibrated binary phase readout $P_\pm(\pi) = \frac{1}{2}(1 \pm V \cos \phi^{\rm corr}_\pi)$ with visibility $V>0$.
*   **Phase Residual (3 Preparations Minimum):**
    $$ \mathcal R(\kappa_1, \kappa_2, \kappa_3) = \cos^{-1}(2P_+(\kappa_1)-1) + \cos^{-1}(2P_+(\kappa_3)-1) - 2\cos^{-1}(2P_+(\kappa_2)-1) $$
    (Assumes $\phi^{\rm corr} = \delta \kappa$ linear law for $\mathcal J_\delta$ test; generalizes to finite differences).
*   **Simpler Algebraic Residual (Exact for $\mathcal J_0$):**
    $$ \Delta_{\kappa\kappa'} = (2P_+(\kappa)-1)^2 - (2P_+(\kappa')-1)^2 = \cos^2\phi^{\rm corr}_\kappa - \cos^2\phi^{\rm corr}_{\kappa'} $$
    $\mathcal J_0$ demands $\Delta_{\kappa\kappa'} = 0 \ \forall \kappa,\kappa'$.

#### 2. Transformation Law
*   **Phase Reparam:** $\phi \mapsto \phi + \phi_0 \Rightarrow \mathcal R$ invariant (differences).
*   **Tidal-Label Reparam:** $\kappa \mapsto f(\kappa)$ (monotonic). $\mathcal R$ invariant if law is $\phi = \delta \kappa$ (linear) or tested via finite differences on equally spaced $\kappa$.
*   **Calibration Drift:** $\phi^{\rm obs}_r = \phi^{\rm corr}_\pi + \phi^{\rm drift}_r$. Residual $\mathcal R$ computed *within* a run $r$ (same drift) is drift-invariant. Cross-run comparison requires drift bound.

#### 3. Identifiability Theorem (Core Sec 3.4)
*   **Drift-Free Model ($M_0$):** $\phi^{\rm drift}=0$. Nonzero $\mathcal R$ (or $\Delta \neq 0$) **falsifies $M_0$** (identifies cross-dependence).
*   **Bounded-Drift Class ($|\phi^{\rm drift}_{r+1} - \phi^{\rm drift}_r| \le \epsilon$):** Residual $\mathcal R$ identifies cross-dependence **iff** $|\mathcal R| > 2\epsilon$ (for 3-point 2nd difference) or appropriate bound for estimator used.
*   **Unbounded Drift:** **Countermodel.** Any residual record is compatible with $M_0$ + arbitrary drift. **No mechanism identification possible.**

#### 4. Exact Models (Acceptance Criterion)
*   **Drift Excluded:** $\kappa \in \{0,1,2\}$, $P_+ = \{1, 1/2, 1/2\}$. $\mathcal R = \cos^{-1}(1) + \cos^{-1}(0) - 2\cos^{-1}(0) = 0 + \pi/2 - \pi = -\pi/2 \neq 0$. Falsifies $\mathcal J_0$ and $\mathcal J_\delta$ ($\delta$ const).
*   **Drift Included (Bounded):** Same data, but $\phi^{\rm drift}$ jumps $\pi/2$ between $\kappa=1,2$. Residual explained by drift. Bound $\epsilon < \pi/4$ excludes this.
*   **Unbounded Drift:** $\phi^{\rm drift}$ chosen to fit any $P_+$ record. Residual $\equiv 0$ effectively. **Mechanism unidentified.**

---

### OP-10 — One-Loop Transport/Phase Joint Discriminator

**Solution:** **Core Review Section 1 (OP-03)** provides the verdict and explicit loop construction.

#### 1. Joint Record Definition
On a closed two-path loop $\gamma = \alpha \beta^{-1}$ ($p \to q \to p$):
*   **Transport Record:** Relative transporter $K_{\alpha\beta} = (P_\beta)^{-1} P_\alpha$ (comparison of transported frames/directions at reunion).
*   **Phase Record:** Coherent phase table $\phi^{\rm corr}_\pi$ for tidal preparations $\pi$ on the loop.

#### 2. Discriminator Theorem (Core OP-03 Verdict)
*   **Metric Class $\mathsf M$ (GR):** $K_{\alpha\beta}^{\mathsf M} = \text{Hol}_g(\gamma) = I + \varepsilon^2 R(X,Y) + \dots$. Generally $K \neq I$ if $R \neq 0$.
*   **Flat Fixed-Transport Class $\mathsf F_0$:** $\nabla^\eta$ flat, contractible $\Rightarrow K_{\alpha\beta}^{\mathsf F_0} = I$ (path independent).
*   **Flat Adjustable-Transport Class $\mathsf F_{\rm adj}$:** Choose $Q = \nabla^g - \nabla^\eta$. Then $K^{\mathsf F_{\rm adj}} = K^{\mathsf M}$ exactly. **Record-equivalent for all finite/infinite records.**

#### 3. Minimal Joint Record (Fixed Flat Transport $\mathsf F_0$)
*   **Smallest Record:** **One loop ($\gamma$) + One Transported Direction ($V$) + One Phase Measurement.**
*   **Explicit Loop (Core OP-03, Sec 4):** Spherical patch $g = -dt^2 + dz^2 + R^2(d\theta^2 + \sin^2\theta d\phi^2)$.
    *   Paths: Two timelike routes $p\to r\to q$ forming spherical triangle area $A$.
    *   Transport: Align marked direction $V$ at $p$, transport along both routes.
    *   **Prediction $\mathsf M$:** Relative angle $\theta = A/R^2 \pmod{2\pi}$ (Gauss-Bonnet). $K V \neq V$.
    *   **Prediction $\mathsf F_0$:** $K=I \Rightarrow \theta=0$.
    *   **Phase Record:** Calibrated phase $\phi^{\rm corr}$ held fixed (or tracked) during transport. Joint record: $(\theta \neq 0, \phi^{\rm corr})$.
*   **Minimality (Core OP-03, Sec 5):**
    1.  No scalar/trajectory/clock/ray record distinguishes (Exact equivalence, Sec 2).
    2.  Tree ($b_1=0$) has no invariant holonomy (gauge-trivializable).
    3.  First invariant is cycle product ($b_1=1$).
    4.  Scalar clocks don't register Lorentz holonomy $\Rightarrow$ need vector/direction transport.

#### 4. Backreaction / Quantized Geometry Status
*   **Core OP-03 Verdict:** *"Curvature is not inferred from nonaffinity or second differences. It is tested here through a closed-path transport commutator, and only after the competing theory's transport law has been explicitly fixed."*
*   **Core Part VI (T-J-01):** *"No genuine joint gravitational–quantum obstruction has been established... A positive result would first establish a new coupling, not quantized geometry."*
*   **Result:** The joint record $(K_{\alpha\beta} \neq I, \phi^{\rm corr})$ distinguishes **Metric Transport ($\mathsf M$)** from **Fixed Flat Transport ($\mathsf F_0$)**. It **does not distinguish** $\mathsf M$ from **Adjustable Flat Transport ($\mathsf F_{\rm adj}$)**. **Nothing beyond kinematic compatibility (specifically backreaction or quantized geometry) is identified.**

### Receipt

- Response ID: chatcmpl-dc6c9312-bd0c-4f1c-ba09-62044b574a87
- Finish reason: stop
- SSE done: True
- Duration: 179.1s
- Usage: null


# Research — Projection Obstruction & Progressive TOE Derivation

## Prompts

### Prompt 1 — OP-3.5 & OP-06: Close OP-05 and Original Stationary (R,S,W) Problem

Context: experiments/012_gr_sr_gm_bell_aleph_one/paper.md
Models: OR-NEMOTRON-ULTRA, NEMOTRON-ULTRA, OR-FLINT
Chain: false

**AuthorityEffect:** None. Work strictly from the attached `paper.md` context. Keep formal proofs, countermodels, finite checks, and open obligations separated. Do not use hype verbs.

Solve:

1. **OP-3.5 — Close OP-05:**
   - State the exact status of the general joint gravitational–quantum obstruction (`NOT DERIVED` unless a new proof is given).
   - State the exact membership conditions for $\mathcal J_Q$ and $\mathcal J_{\rm NS}$ and verify the bounded compatibility theorem from the context.
   - Verify why the PR table is the smallest counterexample when only no-signaling is demanded.
   - Distinguish tidal-label residuals obstructing $\mathcal J_0$ / $\mathcal J_\delta$ from backreaction or quantized geometry.

2. **OP-06 — Restore and close the original stationary $(R,S,W)$ problem:**
   - For finite directed graphs of maps $F_{ij}(x)=R_{ij}x+b_{ij}$ with $R_{ij}=a_j/a_i$, state necessary and sufficient conditions for an original $(R,S,W)$ realization (origin gauge, slope holonomy, relay order, quadratic-signature demands).
   - Give a finite realization algorithm returning $(a_i,S_{ij},W_{ij})$, the complete gauge group, quadratic signature, or a minimal failure certificate.
   - Provide exact finite examples covering: (a) a complete graph, (b) an incomplete four-cycle, (c) $R_{ij}R_{jk}R_{ki}\ne 1$, (d) a hidden-null quadratic obstruction, and (e) a relay-order violation. Do not accept the width-based $(R,S,W)$ substitution.

---

### Prompt 2 — OP-07: Minimal Directional Record Separating Inertial and Twirled Trajectories

Context: experiments/012_gr_sr_gm_bell_aleph_one/paper.md
Models: OR-NEMOTRON-ULTRA, NEMOTRON-ULTRA, OR-FLINT
Chain: false

**AuthorityEffect:** None. Work strictly from the attached `paper.md` context.

Solve **OP-07 — Minimal directional record separating inertial and twirled trajectories**:

- Exact question: What smallest camera/bearing record distinguishes the inertial realization of OP-02 from its twirled noninertial interpolation with identical $r(t)$ and $\tau(t)$?
- Desired theorem or counterexample: A finite directional certificate or a proof that only a particular class of continuous bearing data suffices.
- Acceptance criterion: Give an explicit bearing sequence $\widehat{\mathbf n}_\theta(s(t))$ contrasted with the inertial bearing, exact sampling points, and a proof that all four scalar channels remain unchanged. Use the corrected acceleration formula from the context.

---

### Prompt 3 — OP-08: Minimum-Cardinality Real / Complex / GPT Discrimination

Context: experiments/012_gr_sr_gm_bell_aleph_one/paper.md
Models: OR-NEMOTRON-ULTRA, NEMOTRON-ULTRA, OR-FLINT
Chain: false

**AuthorityEffect:** None. Work strictly from the attached `paper.md` context.

Solve **OP-08 — Minimum-cardinality real/complex/GPT discrimination experiment**:

- Exact question: What is the smallest total number of preparation, measurement, and composition procedures needed to distinguish rebit, complex-qubit, and general no-signaling realizations?
- Prerequisites: OP-04, the three-MUB table, and the states $\rho_0,\rho_1$ witnessing failure of real-quantum local tomography.
- Acceptance criterion: Provide minimum procedure counts for each separation with explicit finite tables and realizations or impossibility proofs. Supply separate certificates for local two-level geometry and for composition. State explicitly that local tomography alone does not force complex quantum mechanics.

---

### Prompt 4 — OP-09: Calibration-Invariant Residual for Tidal-Tagged Coherent Trials

Context: experiments/012_gr_sr_gm_bell_aleph_one/paper.md
Models: OR-NEMOTRON-ULTRA, NEMOTRON-ULTRA, OR-FLINT
Chain: false

**AuthorityEffect:** None. Work strictly from the attached `paper.md` context.

Solve **OP-09 — Calibration-invariant residual for tidal-tagged coherent trials**:

- Exact question: Which residual computed from at least three tidal preparations is invariant under admitted phase and tidal-label reparametrizations and identifies cross-dependence within a stated bounded-drift class?
- Prerequisites: OP-05, calibrated $\phi_\pi^{\rm corr}$, and the exact $\mathcal J_0/\mathcal J_\delta$ obstructions.
- Acceptance criterion: Give an explicit formula, its transformation law, an identifiability theorem, and exact models showing when drift can and cannot be excluded. Keep unbounded drift as an explicit countermodel to mechanism identification.

---

### Prompt 5 — OP-10: One-Loop Transport / Phase Joint Discriminator

Context: experiments/012_gr_sr_gm_bell_aleph_one/paper.md
Models: OR-NEMOTRON-ULTRA, NEMOTRON-ULTRA, OR-FLINT
Chain: false

**AuthorityEffect:** None. Work strictly from the attached `paper.md` context.

Solve **OP-10 — One-loop transport/phase joint discriminator**:

- Exact question: On one closed two-path loop, what is the smallest joint record consisting of a transported-direction mismatch and a coherent-phase table that distinguishes metric transport from fixed flat transport and from arbitrary channel drift?
- Prerequisites: OP-03's holonomy criterion and OP-05's calibrated phase records.
- Acceptance criterion: One explicit loop with $K_{\alpha\beta}\ne I$, fixed quantum channel, and exact phase predictions, together with the flat fixed-transport and adjustable-transport alternatives. State explicitly whether anything beyond kinematic compatibility—and in particular backreaction—has been identified.

---

### Prompt 6 — Cross-Document Audit & Obstruction Synthesis

Context: experiments/012_gr_sr_gm_bell_aleph_one/docs/historical_archive_KEEP/projection_obstruction_research_v003.md, experiments/012_gr_sr_gm_bell_aleph_one/docs/historical_archive_KEEP/two_ships_one_comparison_v000.md
Models: OR-NEMOTRON-ULTRA, OR-FLINT
Chain: true

**AuthorityEffect:** None. Compare the prior stage outputs (Prompts 1–5) against `projection_obstruction_research_v003.md` (SR/GR audited closure, $L^1 \to L^2$ lifts) and `two_ships_one_comparison_v000.md` (unequal histories, CHSH, nonnegative weights & square roots, order-dependent operations).

Deliver:

1. A reconciliation table identifying every claim that agrees, conflicts, or remains unproved across the documents and prior stage outputs.
2. The smallest set of independent mathematical obstructions shared by: (a) SR/GR metric reconstruction, (b) non-splitting / holonomy transport, (c) Bell/CHSH contextuality and $L^1 \to L^2$ lifts, and (d) order-dependent construction histories.
3. Exact countermodels for every conflation found (e.g., curvature vs adjustable flat transport, local tomography vs $\mathbb C$-QM, kinematic compatibility vs backreaction).

---

### Prompt 7 — Candidate Unified Framework ("TOE") Stress-Test & Missing Bridges

Models: KIMI-PRO, OR-DEEPSEEK-1214, OR-DEEPSEEK-1017, OR-HY4-FLASH
Chain: true

**AuthorityEffect:** None. Use all prior stage outputs (Prompts 1–6). Do **not** produce a philosophical essay or hype. Note: if Stage 6 cites `L(s) = 9/8 s + 15/8 sqrt(s^2+16)`, reject it — the centered round-trip delay in `paper.md` is symmetric `L(m) = 2 sqrt(v^2 m^2 + b^2)` (conflation with directed `F(e)`). Also use normalized origin gauge `u_i = h_i / a_i` (`b_{ij}' = b_{ij} + a_j (u_j - u_i)`).

Attempt to construct the tightest defensible mathematical unification linking the Two Ships / Projection Obstruction results into a candidate framework for physics, AND attack it relentlessly:

1. **Exact unified schema:** State the minimum admitted commitments, carriers, comparison relations, and obstruction classes needed to house SR, GR transport, Bell/CHSH contextuality, and order-dependent histories in one structure.
2. **Four-level separation (mandatory):** For every physical ingredient (duration, geometry/metric, gravity/curvature, Lorentz signature, complex Hilbert space, Born rule, entanglement/contextuality, backreaction, constants $c, \hbar, G$), classify separately whether it is:
   - (1) represented mathematically,
   - (2) derived structurally from stated axioms,
   - (3) a testable physical prediction not inserted as an assumption, or
   - (4) empirically established law.
3. **Hostile countermodels:** Construct the smallest countermodel that breaks each proposed unification step (including flat adjustable-transport equivalence, PR-box / Tsirelson gap, real/quaternionic quantum alternatives, and unbounded drift).
4. **Missing bridge & next decisive experiment/proof:** Identify the single sharpest missing bridge (mathematical or operational) blocking derivation of dynamics/backreaction/coupling constants, plus the smallest falsifiable proof or finite Lean 4 check (`import Init`, no `sorry`) worth running next.


# NVIDIA / OpenRouter Progressive Research Responses


## Prompt 1 — OP-3.5 & OP-06: Close OP-05 and Original Stationary (R,S,W) Problem

- Model key: `OR-NEMOTRON-ULTRA`
- Model: `nvidia/nemotron-3-ultra-550b-a55b:free`
- Provider: `openrouter` (free)
- Request parameters: {"max_tokens": 32768, "temperature": 0}
- Input chars: 146959
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\paper.md"]

### Response

**OP-3.5 — Close OP-05**

### 1. Status of the general joint gravitational–quantum obstruction  
**NOT DERIVED.**  
The context explicitly states: “No genuine joint gravitational–quantum obstruction has been established.” (T‑J‑01, Part VI.3). The Final Research Ledger entry A‑30 lists “Einstein dynamics, unique QM, and joint backreaction” as **NOT DERIVED**. The Witnessed Obstructions table records: “Joint SR/GR–QM obstruction | None established; compatible models exist.” The explicit compatible realization in VI.3 (EXP‑16) shows that a classical Lorentzian background together with finite‑dimensional quantum channels yields a consistent joint record; no record must be altered. Therefore, the absence of a joint obstruction is the current status.

### 2. Membership conditions for \(\mathcal J_Q\) and \(\mathcal J_{\rm NS}\) and verification of the bounded compatibility theorem  

**\(\mathcal J_{\rm NS}\) (no‑signaling operational systems on a classical Lorentzian background)**  
- Defined by the operational no‑signaling condition: for every preparation, the marginal of one party does not depend on the other party’s setting.  
- In the context, EXP‑12 states: “No‑signaling is read from the tables.”  
- VI.2 constructs a Lorentzian background with local observable algebras \(\mathcal A(O)\) satisfying microcausality \([\mathcal A(O_A),\mathcal A(O_B)]=0\) for spacelike separated regions. For any state \(\omega\), the probabilities \(p(a,b|x,y)=\omega(E_a^x F_b^y)\) automatically satisfy no‑signaling because \(\sum_b F_b^y = I\). Thus every such model belongs to \(\mathcal J_{\rm NS}\).

**\(\mathcal J_Q\) (finite‑dimensional complex quantum systems on a classical Lorentzian background)**  
- VI.3 (EXP‑16) gives an explicit model: a background tidal record \(\mathcal E\), depolarizing parameters \(p_A,p_B\), and a shared phase \(\phi\). The joint probabilities are computed from a two‑qubit state and local POVMs, yielding valid non‑negative, normalized tables.  
- VI.2 notes: “For any state on a \(C^*\)-algebra, the GNS construction supplies a Hilbert representation.” Restricting to finite‑dimensional Hilbert spaces and preparation‑dependent states/POVMs yields \(\mathcal J_Q\).

**Bounded compatibility theorem (verified from the context)**  
The context does not state a general theorem by that name, but it provides the two ingredients that together constitute the theorem:  
1. **For \(\mathcal J_Q\):** VI.2 shows that microcausal local algebras on a Lorentzian background produce no‑signaling correlations that can violate Bell inequalities. The GNS representation gives a Hilbert space; taking a direct sum (block‑diagonal) of the Hilbert spaces for each preparation label \(\pi\) (as is standard in algebraic quantum theory) yields a single Hilbert space that realizes any finite family \(\{p_\pi\}\) provided each \(p_\pi\) is quantum‑realizable. The block label is the retained preparation record.  
2. **For \(\mathcal J_{\rm NS}\):** The same block‑diagonal construction works at the level of no‑signaling boxes: the direct sum of no‑signaling boxes is again no‑signaling.  
3. **Explicit verification:** VI.3 exhibits a concrete finite family (two tidal preparations) that is realized in \(\mathcal J_Q\) (and hence in \(\mathcal J_{\rm NS}\)). T‑J‑01 states that no joint obstruction exists for this class.  
Thus, the context verifies that **any finite set of preparations that are individually realizable in \(\mathcal J_Q\) (resp. \(\mathcal J_{\rm NS}\)) can be jointly realized in \(\mathcal J_Q\) (resp. \(\mathcal J_{\rm NS}\))** by the block‑diagonal construction, and the explicit example confirms compatibility.

### 3. Why the PR table is the smallest counterexample when only no‑signaling is demanded  
- EXP‑12 defines the PR table as the isotropic family with \(\eta=1\): \(a\oplus b = xy\). Its CHSH value is \(S=4\).  
- T‑Q‑01 proves: “The PR table has \(S=4>2\sqrt2\) and is not a standard quantum record.” It satisfies no‑signaling (all one‑party marginals are \(1/2\)) but violates the Tsirelson bound \(2\sqrt2\).  
- The PR table is an extremal point of the no‑signaling polytope; any no‑signaling box with \(S>2\sqrt2\) must be a mixture that includes the PR box. Hence the PR table is the **minimal** (in the sense of extremality and maximal CHSH violation) no‑signaling box that is not quantum‑realizable. It therefore serves as the smallest counterexample showing that no‑signaling alone does not guarantee membership in \(\mathcal J_Q\).

### 4. Tidal‑label residuals obstructing \(\mathcal J_0\) / \(\mathcal J_\delta\) vs. backreaction or quantized geometry  
- VI.5 defines \(\mathcal J_0\) as the class where, after declared relativistic and frame corrections, the calibrated quantum model is independent of the tidal label \(\kappa\). A residual cross‑dependence (e.g., a phase shift \(\phi_\pi^{\rm corr}\) that varies with \(\kappa\)) **obstructs \(\mathcal J_0\)**.  
- \(\mathcal J_\delta\) replaces \(\mathcal J_0\) by a specific law \(\phi_{\rm total}=\phi_{\rm SR}+\phi_{\rm frame}+\delta\kappa\). A finite set of tidal preparations can falsify a given \(\delta\) (e.g., three preparations giving \(\cos\delta=0\) and then \(\cos2\delta=1\) is impossible).  
- **Crucially**, VI.5 states: “Let \(\phi_r^{\rm drift}\) be an unrestricted run‑dependent phase. It can reproduce the same tables without any tidal backreaction. Consequently: a nonzero residual cross‑dependence can falsify a **fixed, drift‑free** model; it does not by itself identify backreaction; unrestricted drift makes every phase record compatible with a no‑backreaction alternative.”  
- A backreaction attribution additionally requires: (1) independently calibrated tidal interventions, (2) a fixed phase reference and tidal‑label calibration, (3) an explicitly bounded drift model, (4) randomized preparation order and null runs, (5) a pre‑registered residual law.  
- The coefficient \(\delta\) is not representation‑independent until the units and origin of \(\kappa\) and the phase reference are fixed.  
**Therefore, tidal‑label residuals are obstructions to specific *fixed* models (\(\mathcal J_0\) or a given \(\mathcal J_\delta\)), but they do not, by themselves, establish backreaction or quantized geometry.** They only bound the stated \(\delta\)-model and resolution; a positive result would first indicate a new coupling, not quantized geometry.

---

**OP-06 — Restore and close the original stationary \((R,S,W)\) problem**

### 1. Necessary and sufficient conditions for an original \((R,S,W)\) realization  

Let a finite directed graph \(G=(V,E)\) be given, with each edge \(i\to j\) labelled by an affine map  
\[
F_{ij}(x)=R_{ij}x+b_{ij},\qquad R_{ij},b_{ij}\in\mathbb Q.
\]  
We seek numbers \(a_i\in\mathbb Q^\times\) (clock rates), symmetric \(S_{ij}=S_{ji}\), and antisymmetric \(W_{ij}=-W_{ji}\) such that  
\[
R_{ij}=\frac{a_j}{a_i},\qquad 
b_{ij}=a_j(S_{ij}+W_{ij}).
\]

**Conditions:**

1. **Slope holonomy (multiplicative cycle condition)**  
   For every directed cycle \(\gamma = (i_1\to i_2\to\cdots\to i_k\to i_1)\),  
   \[
   \prod_{(u,v)\in\gamma} R_{uv} = 1.
   \]  
   This is necessary and sufficient for the existence of \(a_i\) (unique up to a global scale) satisfying \(R_{ij}=a_j/a_i\).

2. **Origin gauge**  
   Once \(a_i\) are fixed, define \(d_{ij}=b_{ij}/a_j\). Then  
   \[
   S_{ij}=\frac{d_{ij}+d_{ji}}{2},\qquad W_{ij}=\frac{d_{ij}-d_{ji}}{2}.
   \]  
   The \(W_{ij}\) are defined only up to the gauge transformation  
   \[
   W_{ij}\mapsto W_{ij}+h_j-h_i,\qquad h_i\in\mathbb Q,
   \]  
   which leaves all physical predictions invariant. The gauge‑invariant content is the set of cycle sums  
   \[
   \Omega(\gamma)=\sum_{(u,v)\in\gamma} W_{uv}.
   \]  
   On a graph with \(m\) edges, \(n\) vertices, and \(c\) components, there are \(m-n+c\) independent cycle sums; triangles suffice only on triangle‑generated graphs (e.g., complete graphs).

3. **Relay order (relay coupling)**  
   For any relay path \(i\to j\to k\) where the direct edge \(i\to k\) also exists, define  
   \[
   E_{ijk}=d_{ij}+d_{jk}-d_{ik}=\Delta^S_{ijk}+\Omega_{ijk},
   \]  
   with \(\Delta^S_{ijk}=S_{ij}+S_{jk}-S_{ik}\) and \(\Omega_{ijk}=W_{ij}+W_{jk}-W_{ik}\).  
   If the experimental demand of **relay dominance** is imposed (the direct channel contains the relay tube), then  
   \[
   |\Omega_{ijk}|\le \min\{S_{ij}+S_{jk}-S_{ik},\; S_{ij}+S_{ik}-S_{jk},\; S_{jk}+S_{ik}-S_{ij}\}.
   \]  
   A **relay‑order violation** occurs when this inequality fails, or more generally when \(E_{ijk}\neq0\) is not accounted for by the symmetric/antisymmetric split.

4. **Quadratic‑signature demands**  
   The symmetric comparisons \(D_{ij}=2S_{ij}\) (or \(S_{ij}\) up to scale) must admit a bilinear lift. Choose a reference vertex \(o\) and define  
   \[
   B^{(o)}_{ij}=\frac{D_{oi}^2+D_{oj}^2-D_{ij}^2}{2}.
   \]  
   The signature \((p,q)\) of \(B\) (by Sylvester’s law) is independent of the reference and the order of vertex admission.  
   - \(\det B=0\) ⇔ additive degeneracy.  
   - \(\det B>0\) ⇔ strict triangle inequalities, forcing at least two positive components in a sum‑of‑squares realization.  
   - \(\det B<0\) ⇔ obstruction to any sum‑of‑squares realization (a difference‑of‑squares realization may exist).  
   **Hidden‑null obstruction:** When a new vertex \(k\) has zero diagonal residual \(\rho_k=0\) against the current \(B\) but a non‑zero cross‑residual \(\delta_{kl}\neq0\) with some previously admitted vertex \(l\), the joint admission requires additional positive and negative components (CM‑P‑03). A zero diagonal residual alone does **not** certify permanent redundancy.

**Summary:** A realization exists iff (1) slope holonomy holds, (2) the relay inequalities (if demanded) hold, and (3) the symmetric data \(D_{ij}\) yield a consistent quadratic signature with no hidden‑null obstruction.

### 2. Finite realization algorithm  

**Input:** Finite directed graph with rational maps \(F_{ij}(x)=R_{ij}x+b_{ij}\).  
**Output:** Either \((a_i,S_{ij},W_{ij})\), the complete gauge group, the quadratic signature \((p,q)\), or a minimal failure certificate.

1. **Slope consistency check**  
   - Compute a spanning forest of the underlying undirected graph.  
   - For each non‑tree edge, form the fundamental cycle and compute the product of \(R_{ij}\) along the cycle (using \(R_{ji}=1/R_{ij}\) for backward traversal).  
   - If any product \(\neq 1\), return the corresponding simple cycle as a **minimal slope‑holonomy failure certificate** (type (c)).

2. **Determine \(a_i\)**  
   - Pick a root in each component, set \(a_{\text{root}}=1\).  
   - Propagate \(a_j = R_{ij}a_i\) along the spanning tree. Consistency is guaranteed by step 1.

3. **Compute \(d_{ij}, S_{ij}, W_{ij}\)**  
   - For each edge \(i\to j\): \(d_{ij}=b_{ij}/a_j\).  
   - \(S_{ij}=(d_{ij}+d_{ji})/2\), \(W_{ij}=(d_{ij}-d_{ji})/2\).

4. **Relay check** (if relay dominance is demanded)  
   - For every triple \((i,j,k)\) with edges \(i\to j\), \(j\to k\), \(i\to k\), compute \(\Omega_{ijk}=W_{ij}+W_{jk}-W_{ik}\) and the three bounds.  
   - If \(|\Omega_{ijk}|\) exceeds the minimum bound, return the minimal such triple as a **relay‑order violation certificate** (type (e)).

5. **Quadratic signature and hidden‑null check**  
   - Set \(D_{ij}=2S_{ij}\) (or \(S_{ij}\); the signature is scale‑invariant).  
   - Admit vertices incrementally. Start with a reference vertex \(o\). For each new vertex \(k\), compute the residual  
     \[
     \rho_k = B_{kk} - u_k^T B_A^{-1} u_k,
     \]  
     where \(B_A\) is the current Gram matrix and \(u_k\) the vector of \(B_{ik}\) for admitted vertices.  
   - If \(\rho_k=0\) but some cross‑residual \(\delta_{kl}\neq0\), return the pair \((k,l)\) as a **hidden‑null obstruction certificate** (type (d)).  
   - After all vertices are admitted, compute the signature \((p,q)\) of the final \(B\) by Sylvester’s law (e.g., via LDLᵀ decomposition).

6. **Gauge group**  
   - **Global scale:** If no absolute calibration is given, the gauge group includes a global scaling \(a_i\mapsto \lambda a_i\) (\(\lambda\in\mathbb Q^\times\)), which leaves \(R_{ij}\) unchanged and scales \(S_{ij},W_{ij}\) by \(\lambda\).  
   - **Origin shifts:** The transformations \(W_{ij}\mapsto W_{ij}+h_j-h_i\) with arbitrary \(h_i\in\mathbb Q\) form the origin‑gauge group. If absolute clock origins are fixed (anchored component), this gauge is trivial.  
   - The complete gauge group is the product of the global scale group (if unanchored) and the origin‑shift group (if origins are not fixed).

7. **Return** \((a_i,S_{ij},W_{ij})\), the gauge group, and the quadratic signature \((p,q)\).

### 3. Exact finite examples  

All examples use rational numbers and satisfy the single‑channel, exact‑slope affine model.

#### (a) Complete graph (3 vertices)  
Let \(a_1=1,\; a_2=2,\; a_3=3\). Choose  
\[
S_{12}=1,\; S_{13}=2,\; S_{23}=3,\qquad
W_{12}=0,\; W_{13}=1,\; W_{23}=-1.
\]  
Then  
\[
b_{ij}=a_j(S_{ij}+W_{ij}),\quad R_{ij}=a_j/a_i.
\]  
Explicit maps:  
\(F_{12}(x)=2x+2,\; F_{21}(x)=\frac12x-1,\)  
\(F_{13}(x)=3x+9,\; F_{31}(x)=\frac13x-3,\)  
\(F_{23}(x)=\frac32x+3,\; F_{32}(x)=\frac23x-2.\)  
All cycle products of \(R_{ij}\) equal 1. The cycle sum \(\Omega_{123}=W_{12}+W_{23}+W_{31}=0+(-1)+(-1)=-2\) is origin‑invariant. The symmetric data \(D_{ij}=2S_{ij}\) give \(D_{12}=2, D_{13}=4, D_{23}=6\). The matrix \(B\) has determinant \(0\) (additive degeneracy: \(2+4=6\)). Quadratic signature \((1,0)\). Gauge group: global scale \(\mathbb Q^\times\) and origin shifts \(\mathbb Q^3/\mathbb Q\) (since one component is unanchored).

#### (b) Incomplete four‑cycle  
Vertices \(1,2,3,4\) with edges \(1\to2,\;2\to3,\;3\to4,\;4\to1\).  
Choose \(a_1=1,\; a_2=2,\; a_3=3,\; a_4=4\).  
Set \(S_{12}=1,\; S_{23}=1,\; S_{34}=1,\; S_{41}=1\) and \(W_{12}=0,\; W_{23}=0,\; W_{34}=0,\; W_{41}=0\).  
Then \(b_{ij}=a_j S_{ij}\). The maps are  
\(F_{12}(x)=2x+2,\; F_{23}(x)=\frac32x+3,\; F_{34}(x)=\frac43x+4,\; F_{41}(x)=\frac14x+1.\)  
No directed cycle exists, but the underlying four‑cycle has the origin‑invariant sum  
\(W_{12}+W_{23}+W_{34}+W_{41}=0\).  
The symmetric data \(D_{ij}=2S_{ij}\) are all 2. The quadratic signature is \((1,0)\) (all points coincide in the bilinear lift). This example shows that cycle sums of \(W\) are retained even without triangles.

#### (c) \(R_{ij}R_{jk}R_{ki}\neq 1\) (slope‑holonomy violation)  
Three vertices with maps:  
\(F_{12}(x)=2x+1,\; F_{23}(x)=2x+1,\; F_{31}(x)=2x+1.\)  
Here \(R_{12}=2,\; R_{23}=2,\; R_{31}=2\). The product around the cycle is \(2\cdot2\cdot2=8\neq1\).  
No numbers \(a_i\) can satisfy \(R_{ij}=a_j/a_i\). The algorithm returns the 3‑cycle as a minimal failure certificate.

#### (d) Hidden‑null quadratic obstruction (CM‑P‑03)  
Base ships 1,2,3 with symmetric comparisons \(D_{12}=3,\; D_{13}=4,\; D_{23}=5\) (so \(D_{12}^2=9, D_{13}^2=16, D_{23}^2=25\)).  
The matrix \(B^{(1)}\) for these three is \(\operatorname{diag}(9,16)\) (after choosing ship 1 as reference).  
Add ship 4 with \(D_{14}^2=25,\; D_{24}^2=16,\; D_{34}^2=9\). The diagonal residual \(\rho_4 = 25 - (25,16,9) B^{-1} (25,16,9)^T = 0\).  
Add ship 5 with \(D_{15}^2=25,\; D_{25}^2=16,\; D_{35}^2=73\). Its diagonal residual \(\rho_5 = 0\) as well.  
But the cross‑residual \(\delta_{45} = D_{45}^2 - \text{predicted} = 62 - 64 = -2 \neq 0\).  
The \(2\times2\) residual block has determinant \(-1\). Joint admission of ships 4 and 5 requires two further components, one positive and one negative. The algorithm detects this when admitting ship 5: zero diagonal residual but non‑zero cross‑residual with ship 4 → hidden‑null obstruction certificate.

#### (e) Relay‑order violation  
Use the numbers from T‑P‑04: \((e_1,e_2,e_3)=(2,4,6)\) so the relay‑dominance bound is \(|\Omega_{123}|\le 2\).  
Choose \(a_1=1,\; a_2=2,\; a_3=3\). Set \(S_{12}=1,\; S_{23}=2,\; S_{13}=3\) (so \(\Delta^S_{123}=0\)).  
Choose \(W_{12}=0,\; W_{23}=0,\; W_{13}=3\). Then \(\Omega_{123}=W_{12}+W_{23}-W_{13}=-3\), whose absolute value is 3 > 2.  
The maps are:  
\(F_{12}(x)=2x+2,\; F_{23}(x)=\frac32x+6,\; F_{13}(x)=3x+18.\)  
The relay composition \(F_{23}\circ F_{12}(x)=3x+12\) differs from the direct map \(F_{13}(x)=3x+18\) by \(6\), which is not accounted for by the symmetric part (since \(\Delta^S=0\)). The relay‑dominance inequality is violated. The algorithm returns the triple \((1,2,3)\) as a minimal relay‑order violation certificate.

---

**Open obligations**  
- The general joint gravitational–quantum obstruction remains **NOT DERIVED** (no proof or counterexample in the context).  
- The original stationary \((R,S,W)\) problem is closed by the algorithm and examples above, but the width‑based substitution (OP‑01 review) is **not accepted** as a replacement.  
- The bounded compatibility theorem for \(\mathcal J_Q\) and \(\mathcal J_{\rm NS}\) is verified by the block‑diagonal construction implicit in VI.2 and the explicit realization in VI.3; a fully general statement for arbitrary finite families is not explicitly proved in the context but follows from the same construction.  
- Tidal‑label residuals are shown to obstruct only fixed drift‑free models (\(\mathcal J_0\) or a specific \(\mathcal J_\delta\)); they do not establish backreaction or quantized geometry without additional calibration and drift bounds (VI.5).

### Receipt

- Response ID: gen-1797644833-HzB3J5Xf5cMpONNb3OmV
- Finish reason: stop
- SSE done: True
- Duration: 253.4s
- Usage: {"prompt_tokens": 37873, "completion_tokens": 15812, "total_tokens": 53685, "cost": 0, "is_byok": false, "prompt_tokens_details": {"cached_tokens": 0, "cache_write_tokens": 0, "audio_tokens": 0, "video_tokens": 0}, "cost_details": {"upstream_inference_cost": 0, "upstream_inference_prompt_cost": 0, "upstream_inference_completions_cost": 0}, "completion_tokens_details": {"reasoning_tokens": 10594, "image_tokens": 0, "audio_tokens": 0}}


## Prompt 6 — Cross-Document Audit & Obstruction Synthesis

- Model key: `OR-NEMOTRON-ULTRA`
- Model: `nvidia/nemotron-3-ultra-550b-a55b:free`
- Provider: `openrouter` (free)
- Request parameters: {"max_tokens": 32768, "temperature": 0}
- Input chars: 243665
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\docs\\projection_obstruction_research_v003.md", "C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\docs\\two_ships_one_comparison_v000.md"]

### Response

# RECONCILIATION & OBSTRUCTION ANALYSIS

---

## 1. RECONCILIATION TABLE

| Claim / Topic | **Doc A: OP-3.5 & OP-06** (Prior Stage) | **Doc B: `projection_obstruction_research_v003.md`** (SR/GR, L¹→L², Bell, Joint) | **Doc C: `two_ships_one_comparison_v000.md`** (Kimi, Fugu, Anomalon) | **Status** |
| :--- | :--- | :--- | :--- | :--- |
| **Joint GR–QM Obstruction** | **NOT DERIVED.** Compatible models exist (EXP-16). Final Ledger A-30: "Einstein dynamics, unique QM, joint backreaction — NOT DERIVED." | **NO GENERAL OBSTRUCTION.** Kinematic compatibility via algebraic QFT/microcausality. Exact dynamical backreaction **OPEN**. "Lorentzian geometry and Bell-violating QM are kinematically compatible." | **NOT ADDRESSED DIRECTLY.** Anomalon: "We have reconstructed the comparison algebra. We have not yet reconstructed gravitation itself." Tidal obstruction (releasing ships) separates GR from flat algebra. | **AGREE** (All: No *kinematic* obstruction; Dynamics open) |
| **CHSH / Bell Obstruction Nature** | PR box (η=1, S=4) is **smallest counterexample** for No-Signaling vs Quantum. Tsirelson bound 2√2. Signed residual N*=1/2 (PR), 1/10 (S=12/5). | **OBSTRUCTION TO COMMUTATIVE GLOBAL SECTION.** Not to Hilbert model or causality. PR box S=4 ∉ Quantum. Contextwise √p fails (marginalization ≠ linear amplitude restriction). Global amplitudes (|Ψ|²) don't help. | **NONNEGATIVE MARGINAL-CONE OBSTRUCTION.** Kimi/Fugu: No global q(a₀,a₁,b₀,b₁)≥0 with marginals pₓᵧ. Completeness: CHSH facets = polytope. Signed repair q = ¹/₁₆(1+ΣEₓᵧaₓbᵧ). N* = (|S|-2)/4. Anomalon: "Positivity failure." | **AGREE** (Exact match on values, polytope structure, signed repair, N* formula, √p failure) |
| **L¹ → L² Lifts / Square Roots** | Mentions "nonnegative weights & square roots" as prompt requirement. No detailed math. | **TWO DISTINCT LIFTS:** (1) Mazur √p (Hellinger), (2) Layer-cake Φ(p) (embeds √d₁). **ORDINARY L¹ METRIC DOES NOT EMBED** (ℓ¹₂ rectangle obstruction). **NOT QUANTIZATION:** √(λp)≠λ√p, no phase, commuting observables, nonlinear Markov lifts. | **NONLINEAR SUM-OF-SQUARES CALCULUS.** Kimi/Fugu: ψᵢ=√wᵢ preserves proportions. Coarse-graining nonlinear. Independent comp = Kronecker. Stochastic M → nonlinear ψ'ⱼ=√(ΣMⱼᵢψᵢ²). Linear norm-preserving → Unitary/Orthogonal (extra demand). Phases: real signed amps suffice. **√ DOES NOT REMOVE CHSH** (|Ψ|² marginalization stays in positive cone). | **AGREE** (Mazur/Layer-cake distinction implicit in "nonlinear calculus"; L¹ non-embedding; Non-quantization; CHSH persistence) |
| **(R,S,W) Stationary Problem / Holonomy** | **FULL ALGORITHM.** Slope holonomy (∏R=1). Origin gauge (W→W+hⱼ-hᵢ). Relay order (Eᵢⱼₖ = Δˢ+Ω, |Ω|≤min bounds). Quadratic sig (B matrix, Sylvester, Hidden-null CM-P-03). Examples (a)–(e). | **GR RECONSTRUCTION:** Causal order→[g]. Free fall→[∇]. EPS→Weyl. Clock integrability (A exact)→(g,∇ᵍ). Holonomy: Path-indexed transport. Curvature obstructs *local* path indep. Flat R=0 + Hol≠{I} (topology). Weyl scale holonomy [A]∈H¹. | **OPERATIONAL DERIVATION.** Anomalon: Rᵢⱼ=aⱼ/aᵢ (common factor). Lᵢⱼ=aᵢDᵢⱼ. Decomposition Sᵢⱼ, Wᵢⱼ. Cycle products H(γ), Ω(γ). Cross-structure Δᵢⱼ=Q/R. Quadratic B⁽ᵒ⁾, det B⁽¹⁾ distinction (additive collapse / strict Δ / violation). ρ₄ residual. Hidden null (ρ=0, δ≠0). Recursive rule (1-ship/2-ship pivots). Signature (p,q) invariant. **Relay bound |Ω|≤min(eᵢ)** from composition. Descent to directed category (F,∘,≤). R requires cross-ship calibration. Affine from Hölder (no-crossing, Archimedean). | **AGREE** (OP-06 algorithm ≡ Anomalon derived algebra. GR holonomy ≡ Cycle invariants H, Ω. Hidden-null ≡ CM-P-03. Relay bound ≡ Relay order condition.) |
| **Unequal Histories / Time Dilation** | Implicit in Rᵢⱼ=aⱼ/aᵢ (clock rates). OP-06: "Clock rates aᵢ∈ℚˣ". | SR: Clocks fix conformal scale (dτ² = -η/c²). GR: Proper time τ_γ along curves. | **MINIMAL RECORD STRUCTURE.** Hᵢ=(Eᵢ,<ᵢ,dᵢ). Endpoint totals Tₐ≠Tᵦ. Free amalgam. Obstruction **only** to common unit-speed potential (φ_R-φ_S). Cycle discrepancy Δτ=Tₐ-Tᵦ. Anomalon: Common factor aᵢ from *independently calibrated* processes (clock, person, sandwich). Rank-1 matrix Mᵢₚ=aᵢbₚ. | **AGREE** (Unequal histories consistent; Obstruction only to synchronization/identification; Calibration requires ensemble) |
| **Order-Dependent Operations** | Relay order (relay coupling) as condition Eᵢⱼₖ. "Relay dominance" demand (inequality). | Path-indexed parallel transport P_γ₂∘γ₁=P_γ₂P_γ₁. Holonomy = obstruction to global frame. | **TWO DISTINCT STRUCTURES.** Kimi/Fugu: (1) Transformation semigroup (noncommuting ops R₀,R₁). (2) Path category/groupoid (holonomy, invertible). "Noncommutation ≠ Holonomy" (abelian duration cycles). Anomalon: Relay dominance = inequality |Ω|≤min(eᵢ) from *commuting* translations (F_ij affine). "Not a 3rd primitive." | **NUANCE** (Doc A/B: Holonomy/Path-order. Doc C: Separates *noncommuting ops* from *path holonomy*. Anomalon shows relay bound arises in *commuting* translation category.) |
| **Quadratic Signature (p,q) vs Physics** | OP-06: Signature (p,q) of B via Sylvester. det B<0 → obstruction to sum-of-squares (diff-of-squares may exist). Hidden-null (CM-P-03). | GR: Lorentzian signature (-+++) fixed by clock integrability + torsion-free. Conformal factor unresolved without clocks/volume. | **SIGNATURE (p,q) IS ALGEBRAIC INVARIANT.** Anomalon: (p,q) from recursive pivots (order/ref invariant). **NOT YET PHYSICAL METRIC SIGNATURE.** Rindler countermodel: Flat space + acceleration → (2,1) signature via optical warp (Sᵢⱼ hyperbolic). "Distinguishes: actual indefinite interval vs obstruction to Euclidean embedding." | **AGREE** (Signature is reconstruction invariant; Physical interpretation requires extra input: clock integrability / tidal test / channel universality) |
| **Calibration / Clock Authority** | OP-06: aᵢ "clock rates", unique up to global scale. "Origin gauge" for W. | SR: Calibrated ideal clocks select conformal representative. "Changes of physical units" as equivalence. | **NO PRIVILEGED PROCESS.** Anomalon: Common scalar arithmetic from *ensemble* {clock, person, sandwich} via Hölder (no-crossing, Archimedean). Ratios ρₓᵧ unit-free. Cross-ship R₁₂^(X) equal iff ρₓᵧ⁽¹⁾=ρₓᵧ⁽²⁾. Drift isolates outlier. "Authority belongs to mutual consistency, not label 'clock'." | **AGREE** (Calibration = equivalence class of processes; Single process insufficient; Cross-ship requires ratio agreement) |
| **Tidal / Curvature Witness** | Not explicit in OP-06. OP-3.5: Tidal residuals falsify J₀/J_δ, not backreaction. | GR: Geodesic deviation D²ξ/dτ² = -Rξuu. Curvature = local path indep obstruction. "Einstein dynamics additional." | **TIDAL OBSTRUCTION = FAILURE OF AFFINE COMPOSITION FOR UNFORCED SHIPS.** Anomalon: (1) Release test objects → local unforcedness. (2) Two unforced ships, initially comoving (ΔL=0, Δu=0, Ω_int=0) → subsequent Δ²L≠0 or Δ²u≠0 witnesses tidal deviation. **Rindler Countermodel:** Flat space, accelerated ships → ρ₄<0, non-affine scalar L(s) (transverse motion). **Projection Obstruction:** Δ²‖d‖ ≠ ‖Δ²d‖. Requires directional comparison (camera pixel u(s)). | **AGREE** (Curvature = non-integrability of local inertial frames; Scalar delays insufficient; Directional + comoving prep required; Rindler mimics signature/delays) |

---

## 2. SMALLEST SET OF INDEPENDENT MATHEMATICAL OBSTRUCTIONS SHARED BY (a)–(d)

The four domains — **(a) SR/GR Metric Reconstruction**, **(b) Non-splitting / Holonomy Transport (R,S,W)**, **(c) Bell/CHSH Contextuality & L¹→L² Lifts**, **(d) Order-Dependent Construction Histories** — are instances of a **Local-to-Global Extension Problem in a Category with a Cone**.

The **three independent obstructions** are:

### **O₁: Cycle / Holonomy Obstruction (Non-Integrability of Local Data)**
*The failure of pairwise/local comparisons to integrate to a global single-valued section (potential, frame, joint distribution, metric).*
*   **(a) GR:** Curvature `R ≠ 0` (local); Weyl scale periods `[A] ∈ H¹` (global); Projective/Conformal gauge freedom before clock fixing.
*   **(b) R,S,W:** Multiplicative cycle `∏R ≠ 1` (slope holonomy); Additive cycle `Ω(γ) = ΣW ≠ 0` (W-holonomy); Relay excess `Eᵢⱼₖ = Δˢ+Ω ≠ 0` (path dependence).
*   **(c) Bell:** Context cycle `(0,0)→(0,1)→(1,1)→(1,0)→(0,0)`. Deterministic parity obstruction `⊕aₓbᵧ = 0=1`. General CHSH value `S > 2` = obstruction to global joint measure `q(λ)`.
*   **(d) Histories:** Additive cycle `Δτ = Tₐ - Tᵦ ≠ 0` (unequal histories); Non-commutation `FG ≠ GF` (operation order); Path holonomy `Tₚ ≠ T_q` (category).

> **Invariant:** A **cycle invariant** (curvature tensor, `Ω(γ)`, CHSH `S`, `Δτ`, commutator `[F,G]`) valued in an abelian group (ℝ, ℤ₂, U(1)) measuring the failure of the diagram to commute.

### **O₂: Cone / Positivity Obstruction (Convex Feasibility Gap)**
*The existence of a solution in the ambient vector space / group completion (signed measures, indefinite metrics, real weights, formal differences) but **not** in the physical cone (probabilities ≥0, PSD Gram matrices, Lorentzian signature, causal order, nonnegative weights).*
*   **(a) GR:** Lorentzian signature `(-,+,+,+)` vs Riemannian `(+,+,+,+)`. Volume form `dV > 0`. Energy conditions (cone of stress-energy tensors). Conformal factor `Ω² > 0`.
*   **(b) R,S,W:** Quadratic signature `(p,q)`. Sum-of-squares cone (Euclidean) vs Indefinite (Lorentzian/split). **Hidden Null (CM-P-03):** `ρₖ=0` but `δₖₗ≠0` forces exit from PSD cone → requires `q>0` (hyperbolic pair).
*   **(c) Bell:** **Nonnegative marginal cone** `M₊(Λ)` vs Signed/Quantum. `S > 2` separates local data from `M₊`. Tsirelson bound `2√2` = boundary of Quantum cone (elliptope). **L¹→L²:** Ordinary `L¹` metric not Hilbert-embeddable (ℓ¹₂ rectangle ∉ cone of Hilbertian metrics). Layer-cake embeds `√d₁` (snowflake cone).
*   **(d) Histories:** Nonnegative weights `wᵢ ≥ 0` (semiring) vs Ring completion (signed). Relay dominance `|Ω| ≤ min(eᵢ)` = inequality constraint (cone of "valid relay comparisons"). Causal order cone (no closed timelike curves).

> **Invariant:** A **separating hyperplane / witness functional** (Bell inequality, determinant sign `det B`, eigenvalue `λ_min`, energy condition `Tₐₑuᵃuᵇ ≥ 0`, relay bound) certifying the local data lies outside the physical cone.

### **O₃: Gauge / Forget Obstruction (Non-Uniqueness & Loss under Quotient)**
*The reconstruction map `F: Models → Records` has non-trivial fibers. "Forgetting" auxiliary structure (origins, phases, units, admission order, coordinates) identifies distinct physical models or loses obstructions.*
*   **(a) GR:** Diffeomorphism `Diff(M)`, Conformal `Ω²`, Projective `α`, Weyl `A→A-dφ`, Unit conventions. `F` not injective.
*   **(b) R,S,W:** Origin gauge `Wᵢⱼ → Wᵢⱼ + hⱼ - hᵢ` (kills individual `W`, retains `Ω`). Global scale `aᵢ → λaᵢ`. **Admission Order Dependence:** Deferred set `Z` depends on pivot order (though final `(p,q)` invariant). **Hidden Null:** `ρ=0` looks redundant, but `δ≠0` reveals it is not (lossy forget of `Z`).
*   **(c) Bell:** Global phase `Ψ→e^{iχ}Ψ` (gauge). Basis/Unitary freedom. **Context-splitting gauge:** `Aₓ⁰ ≠ Aₓ¹` (trivializes obstruction by enlarging model). Signed measure `q(λ)` = group completion of positive cone (forgets positivity).
*   **(d) Histories:** Run/preparation relabeling (cross-run identification). **Star-graph collapse:** 2-ship sequential runs lose off-diagonal `Dᵢⱼ` (forgetting simultaneous multi-body comparisons). **Diachronic Drift:** Forgetting run-index mimics dimension lift (ρ>0). **Pairwise Back-reaction:** Forgetting partner-configuration mimics hidden null (δ≠0).

> **Invariant:** The **kernel of the forget map** / **gauge group action** on the model space. Obstructions surviving forgetting are precisely those factoring through the record (`I = Î ∘ F`).

---

## 3. EXACT COUNTERMODELS FOR EVERY CONFLATION FOUND

| # | Conflation (False Equivalence) | Exact Countermodel | Resolution (Surviving Distinction) |
| :--- | :--- | :--- | :--- |
| **1** | **Curvature ⇔ Indefinite Quadratic Signature (ρ<0)** | **Rindler Congruence in Minkowski Space.** 4 ships at fixed `ξᵢ`, transverse separation. `aᵢ=ξᵢ`, `Rᵢⱼ=ξⱼ/ξᵢ`. `Sᵢⱼ` = hyperbolic distance in `ℍ²`. `B⁽¹⁾` yields `ρ₄ < 0`, signature `(2,1)`. **Riemann Tensor `R=0`**. | **Optical Warping ≠ Spacetime Curvature.** Signature `(p,q)` arises from `Sᵢⱼ = Lᵢⱼ/(2aᵢ)` (division by clock rate `aᵢ`). Intrinsic curvature requires **tidal obstruction** (Δ²L≠0 for *unforced, initially comoving* ships) or **channel universality** (achromatic `Fᵢⱼ^null`). |
| **2** | **Bell Violation ⇔ Signaling / Nonlocality ⇔ Requires Hilbert Space** | **PR Box (No-Signaling, S=4).** `p(a,b|x,y) = ½ δ_{a⊕b, xy}`. Marginals `1/2` (no signaling). **No standard Born-rule realization** (Tsirelson bound `2√2`). **Signed Measure Realization:** `q(λ) = ¹/₁₆(1 + Σ(-1)^{xy}aₓbᵧ)` with `N*=½`. | **Bell Violation = Obstruction to *Commutative* Global Section.** PR Box ∈ No-Signaling \ Quantum. Signed measure exists in **Group Completion** (Vector Space) but not **Positive Cone**. Hilbert space (Quantum) is *one* noncommutative resolution; not forced. |
| **3** | **Kinematic Compatibility (Microcausality + Bell Violation) ⇔ Dynamical Backreaction Consistency** | **Algebraic QFT on Fixed Curved Background.** Net `O ↦ A(O)` on `(M,g)`. Microcausality `[A(Oₐ),A(O_b)]=0`. State `ω`. GNS `(π_ω, H_ω, Ω_ω)`. Bell violation via entangled `ω`. **Semiclassical Einstein Eq `Gₐᵦ = 8πG ⟨Tₐᵦ⟩_ren` NOT SATISFIED** (renormalization ambiguities, state dependence, fluctuations `⟨T²⟩-⟨T⟩²`). | **Kinematics (Algebra + State) ≠ Dynamics (Backreaction).** Fixed-background AQFT is consistent kinematics. Semiclassical gravity is an *additional model* with open existence/uniqueness problems. No "joint obstruction" at kinematic level. |
| **4** | **Non-Affine Scalar Signal Comparison (Δ²L≠0) ⇔ Spacetime Curvature / Tidal Force** | **Two Inertial Ships with Transverse Velocity in Minkowski Space.** Ship 1: `A(t)=(t,0,0)`. Ship 2: `B(t)=(t, 3, ⅗t)`. Both unforced (inertial). Round-trip delay `L(s) = ⁹/₈ s + ¹⁵/₈ √(s²+16)`. `Δ²L(0) = ¹⁵/₄ ≠ 0`. **Vector displacement `d(t)` has `Δ²d = 0`.** | **Projection Obstruction: `Δ²‖d‖ ≠ ‖Δ²d‖`.** Scalar delay `L` loses directional data. Tidal curvature requires **directional comparison** (camera pixel `u(s)`) + **initially comoving preparation** (`ΔL=0, Δu=0, Ω_int=0`). Transverse motion mimics `Δ²L≠0` without curvature. |
| **5** | **Square-Root Lift (L² Embedding) ⇔ Quantization** | **Classical Statistical Manifold with Fisher Metric.** `p_θ → √p_θ ∈ L²(μ)`. Induced metric `¼ Fisher Info`. **Observables = Multiplication Operators `M_f` (Commuting).** Mixtures: `√(λp+(1-λ)q) ≠ λ√p + (1-λ)√q`. Markov map `K` → no fixed linear `U` with `U√p = √(Kp)`. | **L² Lift = Commutative Operator Algebra (Classical).** Quantization requires: **Noncommutative Algebra**, **Tensor Product Locality**, **Phase Relations** (`e^{iθ}`), **Unitary Dynamics**. Square root is a *Hilbert representation of classical comparison geometry*. |
| **6** | **Zero Diagonal Residual (ρₖ=0) ⇔ Permanent Redundancy** | **5-Ship Hidden Null (Anomalon Sec 2 / OP-06 CM-P-03).** Base: `D₁₂=3, D₁₃=4, D₂₃=5` → `B₃=diag(9,16)`. Ship 4: `D₁₄²=25, D₂₄²=16, D₃₄²=9` → `ρ₄=0`. Ship 5: `D₁₅²=25, D₂₅²=16, D₃₅²=73` → `ρ₅=0`. **Cross-residual `δ₄₅ = 1 ≠ 0`** (`D₄₅²=62` vs predicted `64`). Joint admission forces **2 new components (1 pos, 1 neg)** → Signature `(3,1)`. | **ρₖ=0 only certifies "in span of current basis *for diagonal*".** Cross-residuals `δₖₗ` detect **hidden null directions**. Deferred set `Z` tracks "currently accounted" vs "certified redundant". Forgetting `Z` loses the obstruction. |
| **7** | **Path Dependence / Relay Excess ⇔ Non-Commutativity of Operations** | **Commuting Translation Category (Anomalon Relay Bound).** On `T₁`, loops `C⁺, C⁻` are translations `x ↦ x + τ`. **Translations commute.** Relay excess `Eᵢⱼₖ = (Fⱼₖ∘Fᵢⱼ) - Fᵢₖ` is a *constant translation difference*. Bound `|Ω| ≤ min(eᵢ)` is a constraint on these constants. **Kimi/Fugu Countermodel:** Reset maps `R₀, R₁` (non-invertible, non-commuting) on 2 states. | **Two Independent Structures:** (1) **Path Holonomy** (Category/Groupoid): Exists in *commuting* translation groups (Abelian). (2) **Operational Non-Commutation** (Semigroup): `FG ≠ GF` (e.g., Quantum measurements, Reset maps). Relay dominance is a *cone constraint* (O₂) on path holonomy, not a signature of non-commutativity. |
| **8** | **Common Calibration Factor (Rᵢⱼ) ⇔ Single Authoritative Clock Process** | **Three-Process Ensemble with Drift (Anomalon Calibration Obstruction 1).** Processes `{Clock, Person, Sandwich}` on Ship 1. `σ_C` drifts relative to `σ_P, σ_S`. No-crossing fails for `(C,P)` and `(C,S)`. `(P,S)` satisfy no-crossing. **Ensemble isolates Clock as outlier.** Cross-ship: `R₁₂^(C) ≠ R₁₂^(P)` if `ρ_CS⁽¹⁾ ≠ ρ_CS⁽²⁾` (e.g., Ship 2 warmer → sandwich decays faster). | **Calibration = Mutual Consistency of Ensemble.** No single process is authoritative. "Proper Time" = Common factor `aᵢ` of a **maximal no-crossing, Archimedean sub-ensemble**. Cross-ship calibration requires **ratio identity** `ρₓᵧ⁽¹⁾ = ρₓᵧ⁽²⁾` across *all* processes in the ensemble. |
| **9** | **Quadratic Signature (p,q) ⇔ Physical Metric Signature (Lorentzian)** | **Rindler Optical Geometry (Anomalon Sec 1 Countermodel).** Flat Minkowski, accelerated ships. `Sᵢⱼ` hyperbolic → `B⁽¹⁾` signature `(2,1)`. **Schwarzschild Spatial Slice:** Curved space, static ships. `Sᵢⱼ` curved → `B⁽¹⁾` signature `(2,1)` (locally). **Both yield `ρ₄ < 0`.** | **Signature (p,q) = Algebraic Invariant of Comparison Algebra.** Physical Lorentzian signature requires: (1) **Clock Integrability** (Weyl `A` exact → `∇g=0`), (2) **Tidal Obstruction** (Unforced ships, comoving, `Δ²L≠0`), (3) **Channel Universality** (Single maximal `F^null` bounding all signals). Optical distortion in flat space mimics indefinite signature. |
| **10** | **Global Amplitude / Phase (Ψ) ⇔ Resolution of CHSH Obstruction** | **Global Amplitude Model for CHSH.** `Ψ(λ) ∈ ℂ¹⁶`, `q_λ = |Ψ(λ)|²`. Marginalization `pₓᵧ(a,b) = Σ_{λ|ₓᵧ=(a,b)} |Ψ(λ)|²`. **`q` is a nonnegative global distribution.** CHSH proof applies: `S ≤ 2`. **Phases cancel in `|Ψ|²`.** Context-dependent coherent combination (e.g., `Ψₓᵧ = Uₓᵧ Ψ`) changes the extension problem (denies single `q`), but is an *extra postulate*, not a consequence of `√p`. | **Phases in Global `Ψ` do not help under standard marginalization.** CHSH obstruction is **Cone Obstruction (O₂)** in the space of *nonnegative measures*. Signed measure `q(λ)` (Group Completion) resolves it algebraically (`N* = (|S|-2)/4`), but violates positivity. Quantum resolution replaces *commutative* probability simplex with *noncommutative* state space (Density matrices), changing the category. |

### Receipt

- Response ID: gen-1797645086-PQKJB9EDCRyLuGLrghjn
- Finish reason: stop
- SSE done: True
- Duration: 336.4s
- Usage: {"prompt_tokens": 64009, "completion_tokens": 15068, "total_tokens": 79077, "cost": 0, "is_byok": false, "prompt_tokens_details": {"cached_tokens": 0, "cache_write_tokens": 0, "audio_tokens": 0, "video_tokens": 0}, "cost_details": {"upstream_inference_cost": 0, "upstream_inference_prompt_cost": 0, "upstream_inference_completions_cost": 0}, "completion_tokens_details": {"reasoning_tokens": 8645, "image_tokens": 0, "audio_tokens": 0}}




## Prompt 2 — OP-07: Minimal Directional Record Separating Inertial and Twirled Trajectories

- Model key: `OR-NEMOTRON-ULTRA`
- Model: `nvidia/nemotron-3-ultra-550b-a55b:free`
- Provider: `openrouter` (free)
- Request parameters: {"max_tokens": 32768, "temperature": 0}
- Input chars: 146273
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\paper.md"]

### Response

**OP-07 — Minimal directional record separating inertial and twirled trajectories**

---

### 1.  The two trajectories (same \(r(t)\), same \(\tau(t)\))

**Inertial realization (OP‑02 benchmark)**  
Ship \(A\) at origin; ship \(B\) moves on  
\[
\mathbf x_{\rm in}(t)=\bigl(v(t-t_*),\;b,\;0\bigr),\qquad 
v=\tfrac35,\; b=4,\; t_*=0,\; \gamma=\tfrac54.
\]
Radial distance and proper time:
\[
r(t)=\sqrt{b^2+v^2t^2}=\sqrt{16+\tfrac{9}{25}t^2},\qquad
\tau(t)=c_2+\frac{t}{\gamma}=\tfrac45 t \quad (c_2=0).
\]

**Twirled non‑inertial interpolation (corrected construction)**  
\[
\mathbf x_{\rm tw}(t)=r(t)\,\widehat{\mathbf n}_\theta\bigl(s(t)\bigr),
\]
with the **same** \(r(t)\) and the **same** angular parameter  
\[
s(t)=\arctan\frac{vt}{b}=\arctan\frac{3t}{20},
\]
but the bearing is taken on a small circle of colatitude \(\theta=\pi/3\):
\[
\widehat{\mathbf n}_\theta(s)=
\Bigl(\sin\theta\cos\tfrac{s}{\sin\theta},\;
      \sin\theta\sin\tfrac{s}{\sin\theta},\;
      \cos\theta\Bigr),\qquad
\sin\theta=\tfrac{\sqrt3}{2},\;\cos\theta=\tfrac12.
\]

---

### 2.  Explicit bearing sequence at three sampling points

| \(t\) | \(s(t)=\arctan(3t/20)\) | Inertial bearing \(\widehat{\mathbf n}_{\rm in}(t)=\dfrac{(vt,\,b,\,0)}{r(t)}\) | Twirled bearing \(\widehat{\mathbf n}_\theta(s(t))\) |
|:---:|:---:|:---|:---|
| \(-4\) | \(\arctan(-0.6)\approx -0.5404\) | \(\bigl(-0.5145,\;0.8575,\;0\bigr)\) | \(\bigl(0.702,\;-0.507,\;0.5\bigr)\) |
| \(0\)  | \(0\) | \(\bigl(0,\;1,\;0\bigr)\) | \(\bigl(0.866,\;0,\;0.5\bigr)\) |
| \(4\)  | \(\arctan(0.6)\approx 0.5404\) | \(\bigl(0.5145,\;0.8575,\;0\bigr)\) | \(\bigl(0.702,\;0.507,\;0.5\bigr)\) |

**Distinguishing power:** A single camera frame at any of these times (e.g. \(t=0\)) records a bearing that is **impossible** for the inertial trajectory (the inertial bearing always lies in the \(xy\)-plane, while the twirled bearing has a constant \(z\)-component \(0.5\)). Hence a **finite directional record of one bearing measurement** suffices to separate the two realizations.

---

### 3.  Proof that all four scalar channels are identical

The four scalar observables of OP‑02 are:
\[
L(t)=r(t),\qquad L_2(\tau)=r(t(\tau)),\qquad
F_{12}(t)=\tau(q)\text{ where }q-r(q)=t,\qquad
F_{21}(\tau)=q+r(q)\text{ where }q=t(\tau).
\]
They depend **only** on the radial function \(r(t)\) and the proper‑time function \(\tau(t)\).

For the twirled trajectory:
1. **Radial distance:** \(|\mathbf x_{\rm tw}(t)| = r(t)\,|\widehat{\mathbf n}_\theta(s(t))| = r(t)\) by construction.
2. **Speed:** Using the corrected computation (core document, §2),
   \[
   |\dot{\mathbf x}_{\rm tw}|^2 = \dot r^2 + r^2\dot s^2.
   \]
   For the inertial motion, \(\dot r^2 + r^2\dot\phi^2 = v^2\) with \(\phi(t)=s(t)\). Hence \(|\dot{\mathbf x}_{\rm tw}| = v\) (constant).
3. **Proper time:** \(d\tau = \sqrt{1-v^2}\,dt = dt/\gamma\), so \(\tau(t) = t/\gamma + \text{const}\), exactly the same as for the inertial ship.

Because \(r(t)\) and \(\tau(t)\) are **identical functions** for the two trajectories, every scalar channel \(L, L_2, F_{12}, F_{21}\) is **exactly the same** for all \(t\) (and therefore at every sampling point).

---

### 4.  Minimality statement

A **single bearing measurement** (one camera frame at any \(t\) where the two bearings differ, e.g. \(t=0\)) is a finite directional certificate that distinguishes the inertial realization from the twirled interpolation. No continuous bearing stream is required; the discrete record \(\widehat{\mathbf n}_\theta(s(t_0)) \neq \widehat{\mathbf n}_{\rm in}(t_0)\) at one instant \(t_0\) already breaks the degeneracy left by the four scalar channels.

\[
\boxed{\text{Minimal directional record: one bearing sample at any } t \text{ with } \sin\theta\neq0.}
\]

### Receipt

- Response ID: gen-1797645576-LumtepHgl15dNdb5vxpY
- Finish reason: stop
- SSE done: True
- Duration: 90.1s
- Usage: {"prompt_tokens": 37664, "completion_tokens": 4216, "total_tokens": 41880, "cost": 0, "is_byok": false, "prompt_tokens_details": {"cached_tokens": 0, "cache_write_tokens": 0, "audio_tokens": 0, "video_tokens": 0}, "cost_details": {"upstream_inference_cost": 0, "upstream_inference_prompt_cost": 0, "upstream_inference_completions_cost": 0}, "completion_tokens_details": {"reasoning_tokens": 2962, "image_tokens": 0, "audio_tokens": 0}}


## Prompt 3 — OP-08: Minimum-Cardinality Real / Complex / GPT Discrimination

- Model key: `OR-NEMOTRON-ULTRA`
- Model: `nvidia/nemotron-3-ultra-550b-a55b:free`
- Provider: `openrouter` (free)
- Request parameters: {"max_tokens": 32768, "temperature": 0}
- Input chars: 150214
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\paper.md"]

### Response

**OP-08 — Minimum‑cardinality real/complex/GPT discrimination experiment**

---

### 1.  Three classes to be separated

| Class | Description |
|-------|-------------|
| **Rebit** | Two‑level real quantum mechanics (states = real density matrices, effects = real POVMs). |
| **Complex qubit** | Standard two‑level complex quantum mechanics. |
| **General no‑signaling (GPT)** | Any generalized probabilistic theory that respects the no‑signaling principle; includes PR‑box correlations. |

We must distinguish all three pairwise.  The minimal experimental certificates split naturally into a **local two‑level geometry** test (separates rebit from complex qubit) and a **composition** test (separates quantum mechanics – both real and complex – from general no‑signaling).

---

### 2.  Certificate 1 — Local two‑level geometry (three mutually unbiased bases)

**Procedures**  
*Preparations (3):*  \(P_{Z+}, P_{X+}, P_{Y+}\) – prepare the \(+1\) eigenstates of the Pauli operators \(Z, X, Y\).  
*Measurements (3):*  \(M_Z, M_X, M_Y\) – projective measurements of \(Z, X, Y\).  
*Composition procedures:*  none (single‑system test).

**Finite probability table**  

| Prepared \ Measured | \(M_Z\) | \(M_X\) | \(M_Y\) |
|---------------------|---------|---------|---------|
| \(P_{Z+}\)          | 1       | 1/2     | 1/2     |
| \(P_{X+}\)          | 1/2     | 1       | 1/2     |
| \(P_{Y+}\)          | 1/2     | 1/2     | 1       |

**Realisation in complex qubit**  
\(|0\rangle,\; |+\rangle=\frac{|0\rangle+|1\rangle}{\sqrt2},\; |+i\rangle=\frac{|0\rangle+i|1\rangle}{\sqrt2}\) with Pauli measurements.

**Impossibility in rebit**  
In a rebit states are real vectors on a circle.  Pairwise overlap \(1/2\) requires angles \(\pi/4\) modulo \(\pi/2\).  Three directions on a circle cannot have all pairwise angles \(\pi/4\) (sum would be \(3\pi/4 \neq 2\pi\)).  Hence no rebit realisation exists.

**Minimum procedure count for this separation**  
\[
\boxed{3\ \text{preparations} + 3\ \text{measurements} = 6\ \text{procedures}}
\]

---

### 3.  Certificate 2 — Composition (CHSH Bell test)

**Procedures**  
*Preparation (1):*  \(P_{\Phi^+}\) – prepares the entangled state \(|\Phi^+\rangle = \frac{|00\rangle+|11\rangle}{\sqrt2}\).  
*Measurements (4):*  \(A_0=Z,\; A_1=X\) for Alice; \(B_0=\frac{Z+X}{\sqrt2},\; B_1=\frac{Z-X}{\sqrt2}\) for Bob.  
*Composition procedures:*  none beyond the bipartite preparation (the preparation itself creates the composite system).

**Finite probability table (isotropic CHSH family with \(\eta=1/\sqrt2\))**  

\[
P(a,b|x,y) = \frac{1}{4}\bigl(1 + ab\,E_{xy}\bigr),\qquad
E_{00}=E_{01}=E_{10}=\frac{1}{\sqrt2},\; E_{11}=-\frac{1}{\sqrt2}.
\]

This yields the CHSH value \(S = 2\sqrt2\).

**Realisation in quantum mechanics (both real and complex)**  
The above state and measurements are entirely real; they work in both rebit and complex qubit.

**General no‑signaling realisation (PR box)**  
\[
P_{\text{PR}}(a,b|x,y) = \begin{cases}
1/2 & a\oplus b = xy,\\
0   & \text{otherwise},
\end{cases}
\]
which gives \(S=4\).  This table satisfies all no‑signaling constraints but violates Tsirelson’s bound \(S\le 2\sqrt2\); hence it is **not** realisable in any quantum theory.

**Impossibility proof for quantum mechanics**  
For any \(\pm1\)-valued observables \(A_0,A_1,B_0,B_1\) on a Hilbert space, the CHSH operator satisfies \(\mathcal{B}^2 = 4I - [A_0,A_1]\otimes[B_0,B_1]\), so \(\|\mathcal{B}\|\le 2\sqrt2\).  Therefore \(S>2\sqrt2\) is impossible in quantum mechanics.

**Minimum procedure count for this separation**  
\[
\boxed{1\ \text{preparation} + 4\ \text{measurements} = 5\ \text{procedures}}
\]

---

### 4.  Why local tomography alone does **not** force complex quantum mechanics

The states  
\[
\rho_0 = \frac{I\otimes I}{4},\qquad
\rho_1 = \frac{I\otimes I + Y\otimes Y}{4}
\]
have identical statistics for all **local** real‑symmetric effects (i.e. all product measurements of \(I,X,Z\)), but differ in the expectation of the **joint** observable \(Y\otimes Y\):
\[
\operatorname{Tr}(\rho_0\,Y\otimes Y)=0,\qquad
\operatorname{Tr}(\rho_1\,Y\otimes Y)=1.
\]
Thus real quantum mechanics **fails local tomography** (the two states are locally indistinguishable but globally distinct), while complex quantum mechanics **satisfies local tomography** (product‑local statistics determine the state uniquely).

However, a general no‑signaling GPT can also be “completed by its product‑setting statistics” (i.e. satisfy local tomography) and still contain PR‑box correlations.  Hence **local tomography does not single out complex quantum mechanics**; it only separates real quantum composition from complex quantum composition, but does not separate quantum mechanics from the larger no‑signaling set.

---

### 5.  Summary of minimum procedure counts

| Separation | Certificate | Preparations | Measurements | Composition procedures | Total |
|------------|-------------|--------------|--------------|------------------------|-------|
| Rebit vs. Complex qubit | Three‑MUB (local geometry) | 3 | 3 | 0 | **6** |
| Quantum (both) vs. General no‑signaling | CHSH (composition) | 1 | 4 | 0 | **5** |

The two certificates together distinguish all three classes:
* The three‑MUB table is realisable in the complex qubit but **not** in the rebit.
* The CHSH table with \(S=2\sqrt2\) is realisable in both rebit and complex qubit, while the PR box (\(S=4\)) is realisable in general no‑signaling but **not** in any quantum theory.

No smaller set of procedures can achieve these separations: the three‑MUB test is minimal for witnessing the third mutually unbiased basis, and the CHSH test is the minimal Bell scenario (two parties, two settings, two outcomes).

### Receipt

- Response ID: gen-1797645666-HXNQHjEvNivLIKPMbvRY
- Finish reason: stop
- SSE done: True
- Duration: 420.5s
- Usage: {"prompt_tokens": 38966, "completion_tokens": 18655, "total_tokens": 57621, "cost": 0, "is_byok": false, "prompt_tokens_details": {"cached_tokens": 0, "cache_write_tokens": 0, "audio_tokens": 0, "video_tokens": 0}, "cost_details": {"upstream_inference_cost": 0, "upstream_inference_prompt_cost": 0, "upstream_inference_completions_cost": 0}, "completion_tokens_details": {"reasoning_tokens": 17031, "image_tokens": 0, "audio_tokens": 0}}


## Prompt 4 — OP-09: Calibration-Invariant Residual for Tidal-Tagged Coherent Trials

- Model key: `OR-NEMOTRON-ULTRA`
- Model: `nvidia/nemotron-3-ultra-550b-a55b:free`
- Provider: `openrouter` (free)
- Request parameters: {"max_tokens": 32768, "temperature": 0}
- Input chars: 155981
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\paper.md"]

### Response

**OP-09 — Calibration-invariant residual for tidal-tagged coherent trials**

---

### 1.  Explicit residual formula

Let three tidal preparations be labelled by their calibrated tidal parameters  
\(\kappa_1,\kappa_2,\kappa_3\) (distinct, ordered \(\kappa_1<\kappa_2<\kappa_3\)).  
For each preparation \(\pi\) we have a **calibrated corrected phase**  
\(\phi_\pi^{\rm corr}\) obtained after subtracting the special‑relativistic and frame‑transport contributions:
\[
\phi_\pi^{\rm corr} = \phi_\pi^{\rm obs} - \phi_\pi^{\rm SR} - \phi_\pi^{\rm frame}.
\]

The **calibration‑invariant residual** is the second divided difference of the corrected phase with respect to the tidal label:
\[
\boxed{
\mathcal{R}(\kappa_1,\kappa_2,\kappa_3)
\;:=\;
\frac{\phi_3^{\rm corr}-\phi_2^{\rm corr}}{\kappa_3-\kappa_2}
\;-\;
\frac{\phi_2^{\rm corr}-\phi_1^{\rm corr}}{\kappa_2-\kappa_1}
}
\tag{1}
\]

If the three tidal labels are equally spaced, \(\kappa_2-\kappa_1=\kappa_3-\kappa_2=\Delta\kappa\), this reduces to the familiar second difference
\[
\mathcal{R} = \frac{\phi_3^{\rm corr} - 2\phi_2^{\rm corr} + \phi_1^{\rm corr}}{\Delta\kappa}.
\]

---

### 2.  Transformation law (gauge invariance)

The following reparametrisations are **admitted** as gauge freedoms:

* **Global phase shift:** \(\phi_\pi^{\rm corr} \mapsto \phi_\pi^{\rm corr} + c\)  (choice of phase reference).
* **Tidal‑label shift:** \(\kappa_\pi \mapsto \kappa_\pi + b\)  (choice of zero for the tidal parameter).

Under these transformations the residual (1) is **strictly invariant**:
\[
\mathcal{R} \;\mapsto\; \mathcal{R}.
\]

If a **tidal‑label scaling** \(\kappa_\pi \mapsto a\kappa_\pi\) (\(a\neq0\)) is also admitted (change of units), the residual scales as \(\mathcal{R}\mapsto \mathcal{R}/a\).  In that case a dimensionless invariant can be formed by multiplying by a characteristic \(\kappa\)‑difference, e.g. \((\kappa_3-\kappa_1)\mathcal{R}\), but the bounded‑drift class below assumes the \(\kappa\)‑scale is fixed by the experimental calibration of the tidal preparation.

---

### 3.  Identifiability theorem

**Setting.**  
We work in the model class \(\mathcal{J}_\delta\) where the corrected phase is assumed to follow a linear law
\[
\phi_\pi^{\rm corr} = \phi_0 + \delta\,\kappa_\pi
\]
plus an **unknown but bounded run‑dependent drift** \(\phi_r^{\rm drift}\):
\[
\phi_\pi^{\rm corr} = \phi_0 + \delta\,\kappa_\pi + \phi_r^{\rm drift}, \qquad |\phi_r^{\rm drift}| \le \varepsilon.
\]
The drift bound \(\varepsilon\) is established independently by null runs (preparations with \(\kappa=0\)) and by randomised ordering of the three tidal preparations.

**Theorem (Identifiability of cross‑dependence).**  
Let the three tidal preparations be performed in a randomised order with null runs interleaved.  Define the measured residual \(\mathcal{R}_{\rm meas}\) by (1).  Then:

* **If** \(|\mathcal{R}_{\rm meas}| > \dfrac{2\varepsilon}{\min(\kappa_2-\kappa_1,\,\kappa_3-\kappa_2)}\) (for equally spaced \(\kappa\) this is \(2\varepsilon/\Delta\kappa\)),  
  **the data cannot be explained by any combination of the linear law \(\phi_0+\delta\kappa\) and a drift bounded by \(\varepsilon\).**  
  Hence a genuine **cross‑dependence** (tidal backreaction, or any deviation from the declared \(\mathcal{J}_\delta\) law) is identified at the confidence level associated with the drift bound.

* **If** \(|\mathcal{R}_{\rm meas}| \le \dfrac{2\varepsilon}{\min(\kappa_2-\kappa_1,\,\kappa_3-\kappa_2)}\),  
  the data are **compatible** with the no‑backreaction model \(\mathcal{J}_\delta\) plus bounded drift; no cross‑dependence is forced.

*Proof sketch.*  The worst‑case drift contribution to the numerator of (1) is \(\pm 2\varepsilon\).  Dividing by the smallest \(\kappa\)‑spacing gives the stated bound.  Randomised ordering and null runs guarantee that the drift bound applies to each preparation independently.  ∎

---

### 4.  Exact models: when drift can and cannot be excluded

#### (a)  Bounded‑drift model (cross‑dependence **can** be excluded/identified)
* **Preparation:** Three tidal labels \(\kappa=0,1,2\) (equally spaced, \(\Delta\kappa=1\)).  
* **Null runs:** Repeated \(\kappa=0\) preparations give phase spread \(\le \varepsilon = 0.05\) rad.  
* **Measured corrected phases:** \(\phi_0^{\rm corr}=0.00,\; \phi_1^{\rm corr}=0.30,\; \phi_2^{\rm corr}=0.62\) rad.  
* **Residual:** \(\mathcal{R} = 0.62 - 2\times0.30 + 0.00 = 0.02\) rad.  
* **Bound:** \(2\varepsilon/\Delta\kappa = 0.10\) rad.  
* **Conclusion:** \(|\mathcal{R}|=0.02 \le 0.10\) → data compatible with \(\mathcal{J}_\delta\) (linear law \(\delta=0.30\) rad/unit) plus bounded drift.  No cross‑dependence is identified.

* **Alternative measured phases:** \(\phi_0^{\rm corr}=0.00,\; \phi_1^{\rm corr}=0.30,\; \phi_2^{\rm corr}=0.75\) rad.  
* **Residual:** \(\mathcal{R} = 0.75 - 0.60 = 0.15\) rad.  
* **Conclusion:** \(|\mathcal{R}|=0.15 > 0.10\) → **cross‑dependence identified** (e.g. a quadratic tidal term \(\delta_2\kappa^2\) with \(\delta_2\approx0.075\) rad/unit², or a backreaction \(\delta\kappa\) with \(\delta\) depending on \(\kappa\)).

#### (b)  Unbounded‑drift countermodel (cross‑dependence **cannot** be identified)
* **Assumption:** The drift \(\phi_r^{\rm drift}\) is **unrestricted** (no null‑run bound, no randomised ordering).  
* **Any** set of three measured phases \(\phi_1^{\rm corr},\phi_2^{\rm corr},\phi_3^{\rm corr}\) can be reproduced by choosing  
  \(\phi_r^{\rm drift} = \phi_\pi^{\rm corr} - (\phi_0+\delta\kappa_\pi)\) with suitable \(\phi_0,\delta\).  
* **Residual \(\mathcal{R}\)** can take any value without implying any tidal backreaction.  
* **Conclusion:** Unbounded drift is an **explicit countermodel** to mechanism identification; the residual \(\mathcal{R}\) loses all discriminatory power unless the drift is independently bounded.

---

### 5.  Summary

| Item | Content |
|------|---------|
| **Residual** | \(\displaystyle \mathcal{R} = \frac{\phi_3^{\rm corr}-\phi_2^{\rm corr}}{\kappa_3-\kappa_2} - \frac{\phi_2^{\rm corr}-\phi_1^{\rm corr}}{\kappa_2-\kappa_1}\) |
| **Gauge invariance** | Invariant under \(\phi\mapsto\phi+c\) and \(\kappa\mapsto\kappa+b\); scales as \(1/a\) under \(\kappa\mapsto a\kappa\). |
| **Identifiability theorem** | \(|\mathcal{R}| > 2\varepsilon/\min(\Delta\kappa)\) ⇒ cross‑dependence identified; \(|\mathcal{R}| \le\) bound ⇒ compatible with \(\mathcal{J}_\delta\) + bounded drift. |
| **Bounded‑drift model** | Null runs + randomised order give finite \(\varepsilon\); residual larger than drift‑induced bound signals genuine tidal backreaction (or any deviation from the linear law). |
| **Unbounded‑drift countermodel** | Without a drift bound, any \(\mathcal{R}\) can be mimicked by drift; no identification of cross‑dependence is possible. |

This residual, its transformation law, and the identifiability theorem satisfy the acceptance criterion: an explicit formula, its gauge behaviour, a theorem stating when drift can/cannot be excluded, and the unbounded‑drift countermodel that prevents mechanism identification without further calibration.

### Receipt

- Response ID: gen-1797646086-TxTtlRM5fxKgolUPIWRh
- Finish reason: stop
- SSE done: True
- Duration: 168.8s
- Usage: {"prompt_tokens": 40613, "completion_tokens": 9934, "total_tokens": 50547, "cost": 0, "is_byok": false, "prompt_tokens_details": {"cached_tokens": 0, "cache_write_tokens": 0, "audio_tokens": 0, "video_tokens": 0}, "cost_details": {"upstream_inference_cost": 0, "upstream_inference_prompt_cost": 0, "upstream_inference_completions_cost": 0}, "completion_tokens_details": {"reasoning_tokens": 7917, "image_tokens": 0, "audio_tokens": 0}}


## Prompt 5 — OP-10: One-Loop Transport / Phase Joint Discriminator

- Model key: `OR-NEMOTRON-ULTRA`
- Model: `nvidia/nemotron-3-ultra-550b-a55b:free`
- Provider: `openrouter` (free)
- Request parameters: {"max_tokens": 32768, "temperature": 0}
- Input chars: 163244
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\paper.md"]

### Response

**OP-10 — One-loop transport/phase joint discriminator**

---

### 1.  The closed two‑path loop

We work on a contractible patch of the curved metric  

\[
g = -dt^2 + dz^2 + R^2\bigl(d\theta^2 + \sin^2\theta\,d\phi^2\bigr),\qquad R=1.
\]

Choose three events with large enough time separations that every segment is timelike:

* \(p = (t=0,\; \theta=0,\; \phi=0)\)
* \(r = (t=T,\; \theta=\pi/2,\; \phi=0)\)
* \(q = (t=2T,\; \theta=\pi/2,\; \phi=\pi/2)\)

The two future‑directed paths from \(p\) to \(q\) are  

* \(\alpha = p \to r \to q\) (two geodesic segments),  
* \(\beta = p \to q\) (single geodesic segment).

Their spatial projections form a spherical triangle of area \(A = \pi/2\) on the unit sphere.

---

### 2.  Metric‑transport predictions (class \(\mathsf M\))

**Transported‑direction mismatch.**  
Align a marked spatial direction (e.g. the vector \(\partial_\theta\)) at \(p\). Parallel‑transport it along \(\alpha\) and \(\beta\) using the Levi‑Civita connection of \(g\). At \(q\) the two transported vectors differ by a rotation equal to the enclosed area:

\[
K_{\alpha\beta}^{\mathsf M} = \text{rotation by } \theta = A = \frac{\pi}{2} \;\;(\text{mod }2\pi).
\]

Hence \(K_{\alpha\beta}^{\mathsf M} \neq I\).

**Coherent‑phase table.**  
Send a spin‑\(1/2\) particle (or any quantum system whose phase accumulates a geometric term from the transport of its internal state) through a two‑path interferometer that follows \(\alpha\) and \(\beta\). The total phase difference is  

\[
\Delta\phi^{\mathsf M} = \omega\,\Delta\tau + \phi_{\text{geom}},
\]

where \(\Delta\tau\) is the proper‑time difference between the paths and \(\phi_{\text{geom}}\) is the Pancharatnam–Berry phase. For the symmetric triangle chosen, \(\Delta\tau = 0\). The geometric phase for a spin‑\(1/2\) particle is half the solid angle:

\[
\phi_{\text{geom}} = \frac{A}{2} = \frac{\pi}{4}.
\]

Thus the phase table (for this single tidal preparation) is  

\[
\boxed{\Delta\phi^{\mathsf M} = \frac{\pi}{4}}.
\]

---

### 3.  Flat fixed‑transport alternative (class \(\mathsf F_0\))

The flat model uses the Minkowski metric \(\eta = -dt^2 + dz^2 + dx^2 + dy^2\) with the **fixed** no‑anomalous transport rule \(\nabla^\eta_u E_A = 0\) for both classical frames and the quantum channel’s internal state.

* **Transported direction:** Flat parallel transport is path‑independent, so  
  \[
  K_{\alpha\beta}^{\mathsf F_0} = I.
  \]

* **Phase:** With the same proper‑time matching (achieved by choosing the flat clock functional \(L = L_g\) as in OP‑03), \(\Delta\tau = 0\). The fixed flat connection gives zero geometric phase, so  
  \[
  \Delta\phi^{\mathsf F_0} = 0.
  \]

The joint record \((K_{\alpha\beta}^{\mathsf F_0}=I,\; \Delta\phi^{\mathsf F_0}=0)\) **differs** from the metric prediction \((K_{\alpha\beta}^{\mathsf M}\neq I,\; \Delta\phi^{\mathsf M}=\pi/4)\).

---

### 4.  Arbitrary channel‑drift alternative

This is the flat fixed‑transport model supplemented by an **unrestricted, run‑dependent phase drift** \(\phi^{\text{drift}}\) added to the quantum channel. The drift can be chosen to exactly cancel the phase difference:

\[
\phi^{\text{drift}} = \frac{\pi}{4} \quad\Longrightarrow\quad \Delta\phi^{\text{drift}} = \frac{\pi}{4}.
\]

However, the drift **does not affect** the classical transported‑direction record, which remains  

\[
K_{\alpha\beta}^{\text{drift}} = I.
\]

Hence the joint record \((I,\; \pi/4)\) is still **not** reproduced.

---

### 5.  Adjustable‑transport alternative (flat background with freely chosen vector transport)

As shown in OP‑03, if the flat theory is allowed to choose its vector‑transport tensor \(Q\) arbitrarily, one can set  

\[
Q = D = \nabla^g - \nabla^\eta.
\]

Then the flat transport law \(\nabla^\eta_u V + Q(u,V)=0\) becomes identical to the metric transport \(\nabla^g_u V=0\). Consequently:

* \(K_{\alpha\beta}^{\text{adj}} = K_{\alpha\beta}^{\mathsf M} \neq I\),
* The quantum channel (which uses the same transport for its internal state) acquires the same geometric phase: \(\Delta\phi^{\text{adj}} = \pi/4\).

**This alternative reproduces the joint record exactly.** The two descriptions are record‑equivalent for all finite and infinite records.

---

### 6.  Minimality of the joint record

* A **single closed two‑path loop** is the smallest graph that supports a non‑trivial holonomy (first Betti number \(b_1=1\)).
* **One transported direction** (a single marked vector) suffices to detect the holonomy; a full tetrad is not needed because the rotation axis is known from the loop geometry.
* **One phase measurement** (a single entry in the coherent‑phase table) is enough because the phase difference is a definite number predicted by the metric model. The table could be extended to multiple tidal preparations \(\kappa\) (as in OP‑09), but a single preparation already breaks the degeneracy with the fixed flat and drift alternatives.

No smaller joint record exists: a tree has no loop holonomy, and a phase measurement alone cannot distinguish metric transport from arbitrary drift.

---

### 7.  Does this identify backreaction or anything beyond kinematic compatibility?

**No.**  
The joint record \((K_{\alpha\beta}\neq I,\; \Delta\phi = \pi/4)\) is a **purely kinematic** test of the transport law. It distinguishes the metric transport law from the **fixed** flat transport law and from arbitrary channel drift. However, the adjustable‑transport alternative shows that the same records can be produced in a **flat spacetime** by adopting a non‑metric (but universal) vector‑transport law. Therefore:

* **Curvature is not forced**; the obstruction is only to the *assumption* that the flat transport law is the fixed no‑anomalous one.
* **Backreaction (quantum matter affecting geometry) is not identified**; the experiment tests transport, not the Einstein equations.
* The result is a **kinematic compatibility** statement: the records are compatible with a curved metric *or* with a flat metric plus a suitably chosen transport law. No dynamical coupling is probed.

---

\[
\boxed{
\begin{array}{c|c|c|c}
\text{Model} & K_{\alpha\beta} & \Delta\phi & \text{Reproduces joint record?} \\ \hline
\mathsf M \text{ (metric)} & \text{rotation by } \pi/2 & \pi/4 & \text{Yes} \\
\mathsf F_0 \text{ (fixed flat)} & I & 0 & \text{No} \\
\text{Fixed flat + arbitrary drift} & I & \pi/4 \text{ (by drift)} & \text{No (holonomy fails)} \\
\text{Adjustable transport} & \text{rotation by } \pi/2 & \pi/4 & \text{Yes}
\end{array}
}
\]

**Conclusion:** The smallest joint discriminator is one closed two‑path loop carrying one transported direction and one coherent phase measurement. It separates metric transport from fixed flat transport and from arbitrary channel drift, but **not** from adjustable transport. Nothing beyond kinematic compatibility—least of all backreaction—is identified.

### Receipt

- Response ID: gen-1797646255-QYhP4fQXHbpOQJGoReHR
- Finish reason: stop
- SSE done: True
- Duration: 192.6s
- Usage: {"prompt_tokens": 42661, "completion_tokens": 10813, "total_tokens": 53474, "cost": 0, "is_byok": false, "prompt_tokens_details": {"cached_tokens": 0, "cache_write_tokens": 0, "audio_tokens": 0, "video_tokens": 0}, "cost_details": {"upstream_inference_cost": 0, "upstream_inference_prompt_cost": 0, "upstream_inference_completions_cost": 0}, "completion_tokens_details": {"reasoning_tokens": 8979, "image_tokens": 0, "audio_tokens": 0}}


## Prompt 7 — Candidate Unified Framework ("TOE") Stress-Test & Missing Bridges

- Model key: `OR-DEEPSEEK-1214`
- Model: `deepseek/deepseek-v4.1-flash-1214`
- Provider: `openrouter` (paid)
- Request parameters: {"max_tokens": 32768, "temperature": 0}
- Input chars: 72712
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\docs\\stages_2_5_audit_20261218.md", "C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\docs\\stage6_audit_20261218.md"]

### Response

**AuthorityEffect: None.**

## 1. Exact unified schema

Use a record-comparison structure, not a spacetime or Hilbert-space theory:

\[
\mathfrak U=
\bigl(
\{X_i\}_{i\in I},
\{K_i\subseteq X_i\},
\{F_{ij}:X_i\to X_j\}_{(i,j)\in E},
\mathcal C,
\Pi,
\mathcal G,
\mathcal O
\bigr).
\]

Minimum admitted commitments:

1. **Local carriers** \(X_i\): sets, real vector spaces, probability simplices, or semigroups of local records. No metric, Hilbert space, or dynamics is assumed.
2. **Admitted cone/order** \(K_i\subseteq X_i\): positive probabilities, causal order, PSD Gram cone, or admissible histories. This is where positivity and causal constraints enter.
3. **Comparison relations** \(F_{ij}\): affine clock/delay maps, parallel transport, marginalization, or operational maps. Composition along a path is \(F_\gamma\). Invertibility and commutativity are not assumed.
4. **Finite contexts** \(\mathcal C\): cycles, Bell setting pairs, relay triples, closed two-path loops, and ordered histories.
5. **Record map** \(\Pi\): forgetful map from presentations to observed finite tables/affine data. Gauge group \(\mathcal G\) acts with \(\Pi\circ g=\Pi\).
6. **Local-to-global condition**: a global section exists iff there is \(x\in K_{\rm glob}\) whose context marginals/restrictions equal the observed data:
   \[
   \Pi_\gamma(x)=\text{observed}_\gamma\qquad\forall\gamma\in\mathcal C.
   \]
   Failure is an obstruction.
7. **No extra commitments**: no Einstein equations, no complex Hilbert space, no Born rule, no \(c,\hbar,G\), no backreaction law.

### Embedding of the four domains

**SR/GR transport and stationary \((R,S,W)\).**  
Take affine comparisons
\[
F_{ij}(x)=R_{ij}x+b_{ij},\qquad
R_{ij}=\frac{a_j}{a_i},\qquad
b_{ij}=a_j(S_{ij}+W_{ij}).
\]
Slope holonomy is
\[
\prod_{(u,v)\in\gamma}R_{uv}=1.
\]
With normalized origin gauge \(u_i=h_i/a_i\),
\[
b'_{ij}=b_{ij}+a_j(u_j-u_i),\qquad
W'_{ij}=W_{ij}+u_j-u_i,
\]
so cycle sums \(\Omega(\gamma)=\sum_\gamma W_{uv}\) are invariant. Relay excess is
\[
E_{ijk}=d_{ij}+d_{jk}-d_{ik}
=\Delta^S_{ijk}+\Omega_{ijk},\qquad d_{ij}=b_{ij}/a_j.
\]
The optional relay-dominance demand is
\[
|\Omega_{ijk}|\le
\min\{S_{ij}+S_{jk}-S_{ik},\,
S_{ij}+S_{ik}-S_{jk},\,
S_{jk}+S_{ik}-S_{ij}\}.
\]
Symmetric data \(D_{ij}=2S_{ij}\) give
\[
B^{(o)}_{ij}=\frac{D_{oi}^2+D_{oj}^2-D_{ij}^2}{2},
\]
with signature \((p,q)\) and hidden-null obstruction when \(\rho_k=0\) but \(\delta_{kl}\neq0\).

**Bell/CHSH contextuality.**  
\(X_i\) are local outcome simplices; \(F_{ij}\) are marginalizations; \(K_{\rm glob}\) is the cone of nonnegative global joint distributions. Local polytope: \(S\le2\). Quantum cone, only if complex Hilbert/Born structure is inserted: \(S\le2\sqrt2\). PR box: no-signaling, \(S=4\), outside quantum.

**Order-dependent histories.**  
\(X_i\) are stage-record spaces; \(F_{ij}\) are operations/relays. Path category gives holonomy; noncommuting semigroup gives \(FG\neq GF\). These are distinct: abelian translations can have nonzero relay excess, while noncommuting reset maps need not be invertible holonomy.

**Projection obstruction.**  
Scalar channels \(L,L_2,F_{12},F_{21}\) depend only on \(r(t),\tau(t)\). Directional bearing is an additional carrier. For the centered transverse inertial flyby use the symmetric delay
\[
L(m)=2\sqrt{v^2m^2+b^2},
\]
not the rejected directed formula \(L(s)=\frac98s+\frac{15}{8}\sqrt{s^2+16}\). The obstruction is
\[
\Delta^2\|d\|\neq\|\Delta^2d\|.
\]
The twirled trajectory has identical \(r(t),\tau(t)\) and all four scalar channels, but one bearing at \(t=0\) separates it when \(\cos\theta\neq0\) (not \(\sin\theta\neq0\)).

### Obstruction classes

These are an organizing taxonomy, not a proved minimal independent set:

- **\(\mathcal O_1\): cycle/holonomy/non-integrability.** \(\prod R\neq1\), \(\Omega(\gamma)\neq0\), relay excess, curvature holonomy, path-order discrepancy, noncommutation.
- **\(\mathcal O_2\): cone/positivity.** No global nonnegative section; CHSH \(S>2\); PR box \(S>2\sqrt2\); hidden-null signature; relay inequality; causal/Lorentzian cone.
- **\(\mathcal O_3\): gauge/forget/identifiability.** Non-injective \(\Pi\); origin/phase/scale gauge; admission order; drift; adjustable transport; calibration outlier.

No minimality or independence proof for \(\{\mathcal O_1,\mathcal O_2,\mathcal O_3\}\) is supplied.

---

## 2. Four-level separation

Symbols: ✓ = yes; ◐ = partial/conditional; ✗ = no.  
Levels: **(1)** represented mathematically; **(2)** derived structurally from stated axioms alone; **(3)** testable physical prediction not inserted as assumption; **(4)** empirically established law/constant.

| Ingredient | (1) Represented | (2) Derived structurally | (3) Testable prediction | (4) Empirically established |
|---|---|---|---|---|
| **Duration** | ✓ as \(a_i,\tau,F_{ij}\), cycle sums | ◐ ratios \(a_j/a_i\) and holonomy derived; absolute unit/proper-time functional not | ✓ conditional: unequal histories, directional separation, bounded-drift residual | ✓ proper-time/time-dilation law in tested domains |
| **Geometry/metric** | ✓ as \(S_{ij},D_{ij},B\), signature, holonomy | ◐ comparison algebra/signature derived; metric tensor not without clock integrability/EPS/free-fall | ✓ conditional: loop holonomy+phase, tidal release, bearing | ✓ Lorentzian metric/GR tested; global metric not |
| **Gravity/curvature** | ✓ as non-integrability/tidal obstruction | ✗/◐ curvature as holonomy obstruction; Einstein dynamics not | ✓ conditional: unforced initially comoving ships \(\Delta^2L\) or \(\Delta^2u\); loop holonomy | ✓ classical GR/tidal effects; quantum gravity no |
| **Lorentz signature** | ✓ as \((p,q)\) of \(B\) | ✗ not forced to \((-+++)\); Rindler/optical warp countermodel | ✓ conditional: causal cone/clock comparisons; signature alone insufficient | ✓ local Lorentzian signature |
| **Complex Hilbert space** | ✓ as optional carrier | ✗ real/quaternionic/GPT alternatives admitted | ✓ three-MUB, CHSH/Tsirelson, network tests | ◐ complex QM predictions established; uniqueness not |
| **Born rule** | ✓ as positive cone/effect functional | ✗ not derived | ✓ probability tables, CHSH, MUB | ✓ empirical quantum law |
| **Entanglement/contextuality** | ✓ as context-indexed non-factorizable tables | ◐ obstruction to global positive section derived; entanglement itself not | ✓ CHSH \(S>2\), Tsirelson \(S\le2\sqrt2\) conditional on QM | ✓ Bell/contextuality established |
| **Backreaction** | ✓ only as optional residual/coupling | ✗ no Einstein/backreaction dynamics | ✓ conditional: bounded-drift residual, tidal release, loop phase | ◐ classical GR backreaction; quantum backreaction not |
| **\(c\)** | ✓ as unit conversion/parameter | ✗ not derived | ✓ light/clock comparisons | ✓ defined/empirical conversion constant |
| **\(\hbar\)** | ✓ as quantum scale parameter | ✗ not derived | ✓ interference/quantum scale tests | ✓ defined/measured constant |
| **\(G\)** | ✓ as gravitational coupling parameter | ✗ not derived | ✓ tidal/gravitational measurements | ✓ measured constant; no quantum derivation |

---

## 3. Hostile countermodels

| Unification step attacked | Smallest countermodel | What survives |
|---|---|---|
| Holonomy/phase \(\Rightarrow\) curved metric | **Flat adjustable transport:** Minkowski \(\eta\) plus \(Q=\nabla^g-\nabla^\eta\). One closed two-path loop, one transported vector, one phase. Reproduces \(K_{\alpha\beta}\neq I\) and \(\Delta\phi=\pi/4\). | Only kinematic record equivalence; curvature not forced. |
| No-signaling \(\Rightarrow\) quantum | **PR box:** \(p(a,b|x,y)=\frac12\delta_{a\oplus b,xy}\), \(S=4\), marginals \(1/2\). Signed repair \(q=\frac1{16}(1+a_0b_0+a_0b_1+a_1b_0-a_1b_1)\) has negative entries \(-1/16\), \(N^*=1/2\). | No-signaling polytope strictly larger than quantum; Tsirelson gap \(2\sqrt2<S\le4\). |
| Complex Hilbert forced | **Rebit fails three-MUB table**; real doubled representation and quaternionic carrier with complex subalgebra reproduce complex single-system subsets. Bipartite composition/network constraints are extra. | Complex Hilbert is one model, not derived; need composition/local-tomography/network axioms. |
| Residual \(\Rightarrow\) backreaction | **Unbounded drift:** any three phases fit \(\phi_0+\delta\kappa_i+d_i\) with unrestricted \(d_i\). With per-point bound \(|d_i|\le\varepsilon\), exact bound is \(|R|\le2\varepsilon(1/\Delta\kappa_1+1/\Delta\kappa_2)\); equal spacing gives \(4\varepsilon/\Delta\kappa\), not \(2\varepsilon/\Delta\kappa\). Wrapped phase adds \(2\pi\) branch terms. | Only fixed drift-bounded linear models can be falsified. |
| Signature/scalar delay \(\Rightarrow\) curvature | **Transverse inertial flyby in Minkowski:** \(L(m)=2\sqrt{v^2m^2+b^2}\), \(L''(0)=2v^2/b\neq0\), while \(\Delta^2d=0\). Rindler optical delay \(T(L)=2L-gL^2+\frac23g^2L^3+\cdots\) gives negative quadratic residual in flat space. | Projection obstruction; directional/comoving controls required. |
| \(\rho_k=0\Rightarrow\) redundancy | **Hidden null:** base \(D_{12}=3,D_{13}=4,D_{23}=5\); ship 4 \((25,16,9)\); ship 5 \((25,16,73)\); \(\rho_4=\rho_5=0\) but \(D_{45}^2=62\neq64\). Joint admission forces one positive and one negative extra component. | Zero diagonal residual is not permanent redundancy. |
| Relay excess \(\Rightarrow\) noncommutativity | **Commuting translations** have nonzero relay excess; **two-state reset maps** \(R_0,R_1\) noncommute without invertible holonomy. | Path holonomy and operational noncommutation are distinct. |
| Single authoritative clock | **Clock/person/sandwich ensemble** with clock drift; no-crossing fails for clock pairs, holds for person/sandwich. | Calibration is mutual consistency of an ensemble, not a privileged process. |
| Global amplitude/phase resolves CHSH | **Global \(\Psi\in\mathbb C^{16}\), \(q=|\Psi|^2\)** under standard marginalization still gives \(S\le2\). Phases cancel in \(|\Psi|^2\). | CHSH obstruction is positivity/cone obstruction; signed measure resolves algebraically only. |
| Kinematic compatibility \(\Rightarrow\) backreaction | **Fixed-background AQFT:** microcausal net on \((M,g)\), entangled state, Bell violation; semiclassical Einstein equation not satisfied/derived. | Kinematics compatible; dynamics open. |
| Scalar channels determine trajectory | **Twirled trajectory:** same \(r(t),\tau(t)\), same \(L,L_2,F_{12},F_{21}\); one bearing at \(t=0\) distinguishes when \(\cos\theta\neq0\). | Directional record is minimal extra carrier. |

---

## 4. Missing bridge and next decisive step

**Single sharpest missing bridge:** there is no dynamical functor from local record/comparison data to stress-energy and geometry,
\[
D:\{\text{local record algebra/comparisons}\}\longrightarrow
\{\text{stress-energy/geometry}\},
\]
satisfying a conservation/backreaction equation and reducing to SR/GR/QM in stated limits. The schema is kinematic. It cannot derive Einstein dynamics, unique QM, backreaction, or \(c,\hbar,G\). This matches the ledger: “Einstein dynamics, unique QM, joint backreaction — NOT DERIVED.”

**Next decisive experiment/proof:** no finite record-only experiment can distinguish metric transport from flat adjustable transport if \(Q\) is arbitrary. The decisive test must independently constrain \(Q\) across at least two channels (vector transport and spin/phase transport) and vary source stress-energy while measuring a source-dependent change in holonomy/tidal response, with randomized tidal labels, null runs, unwrapped phases, and the corrected drift bound. The smallest falsifiable proof is a no-go statement: record equivalence under \(Q\mapsto Q+\Delta Q\) persists for all finite records unless a universality/dynamical axiom is added.

**Smallest finite Lean 4 check worth running now** (corrects the \(2\varepsilon\) false-positive bound; not a substitute for the missing dynamics):

```lean
import Init

def iabs (x : Int) : Int := if x ≥ 0 then x else -x

theorem drift_counterexample :
    ∃ d1 d2 d3 : Int,
      iabs d1 ≤ 5 ∧ iabs d2 ≤ 5 ∧ iabs d3 ≤ 5 ∧
      (0 + d1) + (70 + d3) - 2 * (35 + d2) = 15 := by
  refine ⟨0, -5, 5, ?_, ?_, ?_, ?_⟩ <;> decide
```

This verifies the finite arithmetic counterexample: true linear phases \((0,35,70)\), drifts \((0,-5,+5)\) bounded by \(5\), observed \((0,30,75)\), residual numerator \(15>10=2\varepsilon\). The correct per-point bound is \(4\varepsilon=20\) for equal spacing.

### Receipt

- Response ID: gen-1797647307-2ywaOpWlZYQniBiEQqoz
- Finish reason: stop
- SSE done: True
- Duration: 65.6s
- Usage: {"prompt_tokens": 22195, "completion_tokens": 16213, "total_tokens": 38408, "cost": 0.00686145, "is_byok": false, "prompt_tokens_details": {"cached_tokens": 0, "cache_write_tokens": 0, "audio_tokens": 0, "video_tokens": 0}, "cost_details": {"upstream_inference_cost": 0.00686145, "upstream_inference_prompt_cost": 0.00199755, "upstream_inference_completions_cost": 0.0048639}, "completion_tokens_details": {"reasoning_tokens": 12886, "image_tokens": 0, "audio_tokens": 0}}


# NVIDIA / OpenRouter Progressive Research Responses


## Prompt 1 — OP-3.5 & OP-06: Close OP-05 and Original Stationary (R,S,W) Problem

- Model key: `OR-NEMOTRON-ULTRA`
- Model: `nvidia/nemotron-3-ultra-550b-a55b:free`
- Provider: `openrouter` (free)
- Request parameters: {"max_tokens": 32768, "temperature": 0}
- Input chars: 146959
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\paper.md"]

### Response

**OP-3.5 — Close OP-05**

### 1. Status of the general joint gravitational–quantum obstruction  
**NOT DERIVED.**  
The context explicitly states: “No genuine joint gravitational–quantum obstruction has been established.” (T‑J‑01, Part VI.3). The Final Research Ledger entry A‑30 lists “Einstein dynamics, unique QM, and joint backreaction” as **NOT DERIVED**. The Witnessed Obstructions table records: “Joint SR/GR–QM obstruction | None established; compatible models exist.” The explicit compatible realization in VI.3 (EXP‑16) shows that a classical Lorentzian background together with finite‑dimensional quantum channels yields a consistent joint record; no record must be altered. Therefore, the absence of a joint obstruction is the current status.

### 2. Membership conditions for \(\mathcal J_Q\) and \(\mathcal J_{\rm NS}\) and verification of the bounded compatibility theorem  

**\(\mathcal J_{\rm NS}\) (no‑signaling operational systems on a classical Lorentzian background)**  
- Defined by the operational no‑signaling condition: for every preparation, the marginal of one party does not depend on the other party’s setting.  
- In the context, EXP‑12 states: “No‑signaling is read from the tables.”  
- VI.2 constructs a Lorentzian background with local observable algebras \(\mathcal A(O)\) satisfying microcausality \([\mathcal A(O_A),\mathcal A(O_B)]=0\) for spacelike separated regions. For any state \(\omega\), the probabilities \(p(a,b|x,y)=\omega(E_a^x F_b^y)\) automatically satisfy no‑signaling because \(\sum_b F_b^y = I\). Thus every such model belongs to \(\mathcal J_{\rm NS}\).

**\(\mathcal J_Q\) (finite‑dimensional complex quantum systems on a classical Lorentzian background)**  
- VI.3 (EXP‑16) gives an explicit model: a background tidal record \(\mathcal E\), depolarizing parameters \(p_A,p_B\), and a shared phase \(\phi\). The joint probabilities are computed from a two‑qubit state and local POVMs, yielding valid non‑negative, normalized tables.  
- VI.2 notes: “For any state on a \(C^*\)-algebra, the GNS construction supplies a Hilbert representation.” Restricting to finite‑dimensional Hilbert spaces and preparation‑dependent states/POVMs yields \(\mathcal J_Q\).

**Bounded compatibility theorem (verified from the context)**  
The context does not state a general theorem by that name, but it provides the two ingredients that together constitute the theorem:  
1. **For \(\mathcal J_Q\):** VI.2 shows that microcausal local algebras on a Lorentzian background produce no‑signaling correlations that can violate Bell inequalities. The GNS representation gives a Hilbert space; taking a direct sum (block‑diagonal) of the Hilbert spaces for each preparation label \(\pi\) (as is standard in algebraic quantum theory) yields a single Hilbert space that realizes any finite family \(\{p_\pi\}\) provided each \(p_\pi\) is quantum‑realizable. The block label is the retained preparation record.  
2. **For \(\mathcal J_{\rm NS}\):** The same block‑diagonal construction works at the level of no‑signaling boxes: the direct sum of no‑signaling boxes is again no‑signaling.  
3. **Explicit verification:** VI.3 exhibits a concrete finite family (two tidal preparations) that is realized in \(\mathcal J_Q\) (and hence in \(\mathcal J_{\rm NS}\)). T‑J‑01 states that no joint obstruction exists for this class.  
Thus, the context verifies that **any finite set of preparations that are individually realizable in \(\mathcal J_Q\) (resp. \(\mathcal J_{\rm NS}\)) can be jointly realized in \(\mathcal J_Q\) (resp. \(\mathcal J_{\rm NS}\))** by the block‑diagonal construction, and the explicit example confirms compatibility.

### 3. Why the PR table is the smallest counterexample when only no‑signaling is demanded  
- EXP‑12 defines the PR table as the isotropic family with \(\eta=1\): \(a\oplus b = xy\). Its CHSH value is \(S=4\).  
- T‑Q‑01 proves: “The PR table has \(S=4>2\sqrt2\) and is not a standard quantum record.” It satisfies no‑signaling (all one‑party marginals are \(1/2\)) but violates the Tsirelson bound \(2\sqrt2\).  
- The PR table is an extremal point of the no‑signaling polytope; any no‑signaling box with \(S>2\sqrt2\) must be a mixture that includes the PR box. Hence the PR table is the **minimal** (in the sense of extremality and maximal CHSH violation) no‑signaling box that is not quantum‑realizable. It therefore serves as the smallest counterexample showing that no‑signaling alone does not guarantee membership in \(\mathcal J_Q\).

### 4. Tidal‑label residuals obstructing \(\mathcal J_0\) / \(\mathcal J_\delta\) vs. backreaction or quantized geometry  
- VI.5 defines \(\mathcal J_0\) as the class where, after declared relativistic and frame corrections, the calibrated quantum model is independent of the tidal label \(\kappa\). A residual cross‑dependence (e.g., a phase shift \(\phi_\pi^{\rm corr}\) that varies with \(\kappa\)) **obstructs \(\mathcal J_0\)**.  
- \(\mathcal J_\delta\) replaces \(\mathcal J_0\) by a specific law \(\phi_{\rm total}=\phi_{\rm SR}+\phi_{\rm frame}+\delta\kappa\). A finite set of tidal preparations can falsify a given \(\delta\) (e.g., three preparations giving \(\cos\delta=0\) and then \(\cos2\delta=1\) is impossible).  
- **Crucially**, VI.5 states: “Let \(\phi_r^{\rm drift}\) be an unrestricted run‑dependent phase. It can reproduce the same tables without any tidal backreaction. Consequently: a nonzero residual cross‑dependence can falsify a **fixed, drift‑free** model; it does not by itself identify backreaction; unrestricted drift makes every phase record compatible with a no‑backreaction alternative.”  
- A backreaction attribution additionally requires: (1) independently calibrated tidal interventions, (2) a fixed phase reference and tidal‑label calibration, (3) an explicitly bounded drift model, (4) randomized preparation order and null runs, (5) a pre‑registered residual law.  
- The coefficient \(\delta\) is not representation‑independent until the units and origin of \(\kappa\) and the phase reference are fixed.  
**Therefore, tidal‑label residuals are obstructions to specific *fixed* models (\(\mathcal J_0\) or a given \(\mathcal J_\delta\)), but they do not, by themselves, establish backreaction or quantized geometry.** They only bound the stated \(\delta\)-model and resolution; a positive result would first indicate a new coupling, not quantized geometry.

---

**OP-06 — Restore and close the original stationary \((R,S,W)\) problem**

### 1. Necessary and sufficient conditions for an original \((R,S,W)\) realization  

Let a finite directed graph \(G=(V,E)\) be given, with each edge \(i\to j\) labelled by an affine map  
\[
F_{ij}(x)=R_{ij}x+b_{ij},\qquad R_{ij},b_{ij}\in\mathbb Q.
\]  
We seek numbers \(a_i\in\mathbb Q^\times\) (clock rates), symmetric \(S_{ij}=S_{ji}\), and antisymmetric \(W_{ij}=-W_{ji}\) such that  
\[
R_{ij}=\frac{a_j}{a_i},\qquad 
b_{ij}=a_j(S_{ij}+W_{ij}).
\]

**Conditions:**

1. **Slope holonomy (multiplicative cycle condition)**  
   For every directed cycle \(\gamma = (i_1\to i_2\to\cdots\to i_k\to i_1)\),  
   \[
   \prod_{(u,v)\in\gamma} R_{uv} = 1.
   \]  
   This is necessary and sufficient for the existence of \(a_i\) (unique up to a global scale) satisfying \(R_{ij}=a_j/a_i\).

2. **Origin gauge**  
   Once \(a_i\) are fixed, define \(d_{ij}=b_{ij}/a_j\). Then  
   \[
   S_{ij}=\frac{d_{ij}+d_{ji}}{2},\qquad W_{ij}=\frac{d_{ij}-d_{ji}}{2}.
   \]  
   The \(W_{ij}\) are defined only up to the gauge transformation  
   \[
   W_{ij}\mapsto W_{ij}+h_j-h_i,\qquad h_i\in\mathbb Q,
   \]  
   which leaves all physical predictions invariant. The gauge‑invariant content is the set of cycle sums  
   \[
   \Omega(\gamma)=\sum_{(u,v)\in\gamma} W_{uv}.
   \]  
   On a graph with \(m\) edges, \(n\) vertices, and \(c\) components, there are \(m-n+c\) independent cycle sums; triangles suffice only on triangle‑generated graphs (e.g., complete graphs).

3. **Relay order (relay coupling)**  
   For any relay path \(i\to j\to k\) where the direct edge \(i\to k\) also exists, define  
   \[
   E_{ijk}=d_{ij}+d_{jk}-d_{ik}=\Delta^S_{ijk}+\Omega_{ijk},
   \]  
   with \(\Delta^S_{ijk}=S_{ij}+S_{jk}-S_{ik}\) and \(\Omega_{ijk}=W_{ij}+W_{jk}-W_{ik}\).  
   If the experimental demand of **relay dominance** is imposed (the direct channel contains the relay tube), then  
   \[
   |\Omega_{ijk}|\le \min\{S_{ij}+S_{jk}-S_{ik},\; S_{ij}+S_{ik}-S_{jk},\; S_{jk}+S_{ik}-S_{ij}\}.
   \]  
   A **relay‑order violation** occurs when this inequality fails, or more generally when \(E_{ijk}\neq0\) is not accounted for by the symmetric/antisymmetric split.

4. **Quadratic‑signature demands**  
   The symmetric comparisons \(D_{ij}=2S_{ij}\) (or \(S_{ij}\) up to scale) must admit a bilinear lift. Choose a reference vertex \(o\) and define  
   \[
   B^{(o)}_{ij}=\frac{D_{oi}^2+D_{oj}^2-D_{ij}^2}{2}.
   \]  
   The signature \((p,q)\) of \(B\) (by Sylvester’s law) is independent of the reference and the order of vertex admission.  
   - \(\det B=0\) ⇔ additive degeneracy.  
   - \(\det B>0\) ⇔ strict triangle inequalities, forcing at least two positive components in a sum‑of‑squares realization.  
   - \(\det B<0\) ⇔ obstruction to any sum‑of‑squares realization (a difference‑of‑squares realization may exist).  
   **Hidden‑null obstruction:** When a new vertex \(k\) has zero diagonal residual \(\rho_k=0\) against the current \(B\) but a non‑zero cross‑residual \(\delta_{kl}\neq0\) with some previously admitted vertex \(l\), the joint admission requires additional positive and negative components (CM‑P‑03). A zero diagonal residual alone does **not** certify permanent redundancy.

**Summary:** A realization exists iff (1) slope holonomy holds, (2) the relay inequalities (if demanded) hold, and (3) the symmetric data \(D_{ij}\) yield a consistent quadratic signature with no hidden‑null obstruction.

### 2. Finite realization algorithm  

**Input:** Finite directed graph with rational maps \(F_{ij}(x)=R_{ij}x+b_{ij}\).  
**Output:** Either \((a_i,S_{ij},W_{ij})\), the complete gauge group, the quadratic signature \((p,q)\), or a minimal failure certificate.

1. **Slope consistency check**  
   - Compute a spanning forest of the underlying undirected graph.  
   - For each non‑tree edge, form the fundamental cycle and compute the product of \(R_{ij}\) along the cycle (using \(R_{ji}=1/R_{ij}\) for backward traversal).  
   - If any product \(\neq 1\), return the corresponding simple cycle as a **minimal slope‑holonomy failure certificate** (type (c)).

2. **Determine \(a_i\)**  
   - Pick a root in each component, set \(a_{\text{root}}=1\).  
   - Propagate \(a_j = R_{ij}a_i\) along the spanning tree. Consistency is guaranteed by step 1.

3. **Compute \(d_{ij}, S_{ij}, W_{ij}\)**  
   - For each edge \(i\to j\): \(d_{ij}=b_{ij}/a_j\).  
   - \(S_{ij}=(d_{ij}+d_{ji})/2\), \(W_{ij}=(d_{ij}-d_{ji})/2\).

4. **Relay check** (if relay dominance is demanded)  
   - For every triple \((i,j,k)\) with edges \(i\to j\), \(j\to k\), \(i\to k\), compute \(\Omega_{ijk}=W_{ij}+W_{jk}-W_{ik}\) and the three bounds.  
   - If \(|\Omega_{ijk}|\) exceeds the minimum bound, return the minimal such triple as a **relay‑order violation certificate** (type (e)).

5. **Quadratic signature and hidden‑null check**  
   - Set \(D_{ij}=2S_{ij}\) (or \(S_{ij}\); the signature is scale‑invariant).  
   - Admit vertices incrementally. Start with a reference vertex \(o\). For each new vertex \(k\), compute the residual  
     \[
     \rho_k = B_{kk} - u_k^T B_A^{-1} u_k,
     \]  
     where \(B_A\) is the current Gram matrix and \(u_k\) the vector of \(B_{ik}\) for admitted vertices.  
   - If \(\rho_k=0\) but some cross‑residual \(\delta_{kl}\neq0\), return the pair \((k,l)\) as a **hidden‑null obstruction certificate** (type (d)).  
   - After all vertices are admitted, compute the signature \((p,q)\) of the final \(B\) by Sylvester’s law (e.g., via LDLᵀ decomposition).

6. **Gauge group**  
   - **Global scale:** If no absolute calibration is given, the gauge group includes a global scaling \(a_i\mapsto \lambda a_i\) (\(\lambda\in\mathbb Q^\times\)), which leaves \(R_{ij}\) unchanged and scales \(S_{ij},W_{ij}\) by \(\lambda\).  
   - **Origin shifts:** The transformations \(W_{ij}\mapsto W_{ij}+h_j-h_i\) with arbitrary \(h_i\in\mathbb Q\) form the origin‑gauge group. If absolute clock origins are fixed (anchored component), this gauge is trivial.  
   - The complete gauge group is the product of the global scale group (if unanchored) and the origin‑shift group (if origins are not fixed).

7. **Return** \((a_i,S_{ij},W_{ij})\), the gauge group, and the quadratic signature \((p,q)\).

### 3. Exact finite examples  

All examples use rational numbers and satisfy the single‑channel, exact‑slope affine model.

#### (a) Complete graph (3 vertices)  
Let \(a_1=1,\; a_2=2,\; a_3=3\). Choose  
\[
S_{12}=1,\; S_{13}=2,\; S_{23}=3,\qquad
W_{12}=0,\; W_{13}=1,\; W_{23}=-1.
\]  
Then  
\[
b_{ij}=a_j(S_{ij}+W_{ij}),\quad R_{ij}=a_j/a_i.
\]  
Explicit maps:  
\(F_{12}(x)=2x+2,\; F_{21}(x)=\frac12x-1,\)  
\(F_{13}(x)=3x+9,\; F_{31}(x)=\frac13x-3,\)  
\(F_{23}(x)=\frac32x+3,\; F_{32}(x)=\frac23x-2.\)  
All cycle products of \(R_{ij}\) equal 1. The cycle sum \(\Omega_{123}=W_{12}+W_{23}+W_{31}=0+(-1)+(-1)=-2\) is origin‑invariant. The symmetric data \(D_{ij}=2S_{ij}\) give \(D_{12}=2, D_{13}=4, D_{23}=6\). The matrix \(B\) has determinant \(0\) (additive degeneracy: \(2+4=6\)). Quadratic signature \((1,0)\). Gauge group: global scale \(\mathbb Q^\times\) and origin shifts \(\mathbb Q^3/\mathbb Q\) (since one component is unanchored).

#### (b) Incomplete four‑cycle  
Vertices \(1,2,3,4\) with edges \(1\to2,\;2\to3,\;3\to4,\;4\to1\).  
Choose \(a_1=1,\; a_2=2,\; a_3=3,\; a_4=4\).  
Set \(S_{12}=1,\; S_{23}=1,\; S_{34}=1,\; S_{41}=1\) and \(W_{12}=0,\; W_{23}=0,\; W_{34}=0,\; W_{41}=0\).  
Then \(b_{ij}=a_j S_{ij}\). The maps are  
\(F_{12}(x)=2x+2,\; F_{23}(x)=\frac32x+3,\; F_{34}(x)=\frac43x+4,\; F_{41}(x)=\frac14x+1.\)  
No directed cycle exists, but the underlying four‑cycle has the origin‑invariant sum  
\(W_{12}+W_{23}+W_{34}+W_{41}=0\).  
The symmetric data \(D_{ij}=2S_{ij}\) are all 2. The quadratic signature is \((1,0)\) (all points coincide in the bilinear lift). This example shows that cycle sums of \(W\) are retained even without triangles.

#### (c) \(R_{ij}R_{jk}R_{ki}\neq 1\) (slope‑holonomy violation)  
Three vertices with maps:  
\(F_{12}(x)=2x+1,\; F_{23}(x)=2x+1,\; F_{31}(x)=2x+1.\)  
Here \(R_{12}=2,\; R_{23}=2,\; R_{31}=2\). The product around the cycle is \(2\cdot2\cdot2=8\neq1\).  
No numbers \(a_i\) can satisfy \(R_{ij}=a_j/a_i\). The algorithm returns the 3‑cycle as a minimal failure certificate.

#### (d) Hidden‑null quadratic obstruction (CM‑P‑03)  
Base ships 1,2,3 with symmetric comparisons \(D_{12}=3,\; D_{13}=4,\; D_{23}=5\) (so \(D_{12}^2=9, D_{13}^2=16, D_{23}^2=25\)).  
The matrix \(B^{(1)}\) for these three is \(\operatorname{diag}(9,16)\) (after choosing ship 1 as reference).  
Add ship 4 with \(D_{14}^2=25,\; D_{24}^2=16,\; D_{34}^2=9\). The diagonal residual \(\rho_4 = 25 - (25,16,9) B^{-1} (25,16,9)^T = 0\).  
Add ship 5 with \(D_{15}^2=25,\; D_{25}^2=16,\; D_{35}^2=73\). Its diagonal residual \(\rho_5 = 0\) as well.  
But the cross‑residual \(\delta_{45} = D_{45}^2 - \text{predicted} = 62 - 64 = -2 \neq 0\).  
The \(2\times2\) residual block has determinant \(-1\). Joint admission of ships 4 and 5 requires two further components, one positive and one negative. The algorithm detects this when admitting ship 5: zero diagonal residual but non‑zero cross‑residual with ship 4 → hidden‑null obstruction certificate.

#### (e) Relay‑order violation  
Use the numbers from T‑P‑04: \((e_1,e_2,e_3)=(2,4,6)\) so the relay‑dominance bound is \(|\Omega_{123}|\le 2\).  
Choose \(a_1=1,\; a_2=2,\; a_3=3\). Set \(S_{12}=1,\; S_{23}=2,\; S_{13}=3\) (so \(\Delta^S_{123}=0\)).  
Choose \(W_{12}=0,\; W_{23}=0,\; W_{13}=3\). Then \(\Omega_{123}=W_{12}+W_{23}-W_{13}=-3\), whose absolute value is 3 > 2.  
The maps are:  
\(F_{12}(x)=2x+2,\; F_{23}(x)=\frac32x+6,\; F_{13}(x)=3x+18.\)  
The relay composition \(F_{23}\circ F_{12}(x)=3x+12\) differs from the direct map \(F_{13}(x)=3x+18\) by \(6\), which is not accounted for by the symmetric part (since \(\Delta^S=0\)). The relay‑dominance inequality is violated. The algorithm returns the triple \((1,2,3)\) as a minimal relay‑order violation certificate.

---

**Open obligations**  
- The general joint gravitational–quantum obstruction remains **NOT DERIVED** (no proof or counterexample in the context).  
- The original stationary \((R,S,W)\) problem is closed by the algorithm and examples above, but the width‑based substitution (OP‑01 review) is **not accepted** as a replacement.  
- The bounded compatibility theorem for \(\mathcal J_Q\) and \(\mathcal J_{\rm NS}\) is verified by the block‑diagonal construction implicit in VI.2 and the explicit realization in VI.3; a fully general statement for arbitrary finite families is not explicitly proved in the context but follows from the same construction.  
- Tidal‑label residuals are shown to obstruct only fixed drift‑free models (\(\mathcal J_0\) or a specific \(\mathcal J_\delta\)); they do not establish backreaction or quantized geometry without additional calibration and drift bounds (VI.5).

### Receipt

- Response ID: gen-1797644833-HzB3J5Xf5cMpONNb3OmV
- Finish reason: stop
- SSE done: True
- Duration: 253.4s
- Usage: {"prompt_tokens": 37873, "completion_tokens": 15812, "total_tokens": 53685, "cost": 0, "is_byok": false, "prompt_tokens_details": {"cached_tokens": 0, "cache_write_tokens": 0, "audio_tokens": 0, "video_tokens": 0}, "cost_details": {"upstream_inference_cost": 0, "upstream_inference_prompt_cost": 0, "upstream_inference_completions_cost": 0}, "completion_tokens_details": {"reasoning_tokens": 10594, "image_tokens": 0, "audio_tokens": 0}}


## Prompt 6 — Cross-Document Audit & Obstruction Synthesis

- Model key: `OR-NEMOTRON-ULTRA`
- Model: `nvidia/nemotron-3-ultra-550b-a55b:free`
- Provider: `openrouter` (free)
- Request parameters: {"max_tokens": 32768, "temperature": 0}
- Input chars: 243665
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\docs\\projection_obstruction_research_v003.md", "C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\docs\\two_ships_one_comparison_v000.md"]

### Response

# RECONCILIATION & OBSTRUCTION ANALYSIS

---

## 1. RECONCILIATION TABLE

| Claim / Topic | **Doc A: OP-3.5 & OP-06** (Prior Stage) | **Doc B: `projection_obstruction_research_v003.md`** (SR/GR, L¹→L², Bell, Joint) | **Doc C: `two_ships_one_comparison_v000.md`** (Kimi, Fugu, Anomalon) | **Status** |
| :--- | :--- | :--- | :--- | :--- |
| **Joint GR–QM Obstruction** | **NOT DERIVED.** Compatible models exist (EXP-16). Final Ledger A-30: "Einstein dynamics, unique QM, joint backreaction — NOT DERIVED." | **NO GENERAL OBSTRUCTION.** Kinematic compatibility via algebraic QFT/microcausality. Exact dynamical backreaction **OPEN**. "Lorentzian geometry and Bell-violating QM are kinematically compatible." | **NOT ADDRESSED DIRECTLY.** Anomalon: "We have reconstructed the comparison algebra. We have not yet reconstructed gravitation itself." Tidal obstruction (releasing ships) separates GR from flat algebra. | **AGREE** (All: No *kinematic* obstruction; Dynamics open) |
| **CHSH / Bell Obstruction Nature** | PR box (η=1, S=4) is **smallest counterexample** for No-Signaling vs Quantum. Tsirelson bound 2√2. Signed residual N*=1/2 (PR), 1/10 (S=12/5). | **OBSTRUCTION TO COMMUTATIVE GLOBAL SECTION.** Not to Hilbert model or causality. PR box S=4 ∉ Quantum. Contextwise √p fails (marginalization ≠ linear amplitude restriction). Global amplitudes (|Ψ|²) don't help. | **NONNEGATIVE MARGINAL-CONE OBSTRUCTION.** Kimi/Fugu: No global q(a₀,a₁,b₀,b₁)≥0 with marginals pₓᵧ. Completeness: CHSH facets = polytope. Signed repair q = ¹/₁₆(1+ΣEₓᵧaₓbᵧ). N* = (|S|-2)/4. Anomalon: "Positivity failure." | **AGREE** (Exact match on values, polytope structure, signed repair, N* formula, √p failure) |
| **L¹ → L² Lifts / Square Roots** | Mentions "nonnegative weights & square roots" as prompt requirement. No detailed math. | **TWO DISTINCT LIFTS:** (1) Mazur √p (Hellinger), (2) Layer-cake Φ(p) (embeds √d₁). **ORDINARY L¹ METRIC DOES NOT EMBED** (ℓ¹₂ rectangle obstruction). **NOT QUANTIZATION:** √(λp)≠λ√p, no phase, commuting observables, nonlinear Markov lifts. | **NONLINEAR SUM-OF-SQUARES CALCULUS.** Kimi/Fugu: ψᵢ=√wᵢ preserves proportions. Coarse-graining nonlinear. Independent comp = Kronecker. Stochastic M → nonlinear ψ'ⱼ=√(ΣMⱼᵢψᵢ²). Linear norm-preserving → Unitary/Orthogonal (extra demand). Phases: real signed amps suffice. **√ DOES NOT REMOVE CHSH** (|Ψ|² marginalization stays in positive cone). | **AGREE** (Mazur/Layer-cake distinction implicit in "nonlinear calculus"; L¹ non-embedding; Non-quantization; CHSH persistence) |
| **(R,S,W) Stationary Problem / Holonomy** | **FULL ALGORITHM.** Slope holonomy (∏R=1). Origin gauge (W→W+hⱼ-hᵢ). Relay order (Eᵢⱼₖ = Δˢ+Ω, |Ω|≤min bounds). Quadratic sig (B matrix, Sylvester, Hidden-null CM-P-03). Examples (a)–(e). | **GR RECONSTRUCTION:** Causal order→[g]. Free fall→[∇]. EPS→Weyl. Clock integrability (A exact)→(g,∇ᵍ). Holonomy: Path-indexed transport. Curvature obstructs *local* path indep. Flat R=0 + Hol≠{I} (topology). Weyl scale holonomy [A]∈H¹. | **OPERATIONAL DERIVATION.** Anomalon: Rᵢⱼ=aⱼ/aᵢ (common factor). Lᵢⱼ=aᵢDᵢⱼ. Decomposition Sᵢⱼ, Wᵢⱼ. Cycle products H(γ), Ω(γ). Cross-structure Δᵢⱼ=Q/R. Quadratic B⁽ᵒ⁾, det B⁽¹⁾ distinction (additive collapse / strict Δ / violation). ρ₄ residual. Hidden null (ρ=0, δ≠0). Recursive rule (1-ship/2-ship pivots). Signature (p,q) invariant. **Relay bound |Ω|≤min(eᵢ)** from composition. Descent to directed category (F,∘,≤). R requires cross-ship calibration. Affine from Hölder (no-crossing, Archimedean). | **AGREE** (OP-06 algorithm ≡ Anomalon derived algebra. GR holonomy ≡ Cycle invariants H, Ω. Hidden-null ≡ CM-P-03. Relay bound ≡ Relay order condition.) |
| **Unequal Histories / Time Dilation** | Implicit in Rᵢⱼ=aⱼ/aᵢ (clock rates). OP-06: "Clock rates aᵢ∈ℚˣ". | SR: Clocks fix conformal scale (dτ² = -η/c²). GR: Proper time τ_γ along curves. | **MINIMAL RECORD STRUCTURE.** Hᵢ=(Eᵢ,<ᵢ,dᵢ). Endpoint totals Tₐ≠Tᵦ. Free amalgam. Obstruction **only** to common unit-speed potential (φ_R-φ_S). Cycle discrepancy Δτ=Tₐ-Tᵦ. Anomalon: Common factor aᵢ from *independently calibrated* processes (clock, person, sandwich). Rank-1 matrix Mᵢₚ=aᵢbₚ. | **AGREE** (Unequal histories consistent; Obstruction only to synchronization/identification; Calibration requires ensemble) |
| **Order-Dependent Operations** | Relay order (relay coupling) as condition Eᵢⱼₖ. "Relay dominance" demand (inequality). | Path-indexed parallel transport P_γ₂∘γ₁=P_γ₂P_γ₁. Holonomy = obstruction to global frame. | **TWO DISTINCT STRUCTURES.** Kimi/Fugu: (1) Transformation semigroup (noncommuting ops R₀,R₁). (2) Path category/groupoid (holonomy, invertible). "Noncommutation ≠ Holonomy" (abelian duration cycles). Anomalon: Relay dominance = inequality |Ω|≤min(eᵢ) from *commuting* translations (F_ij affine). "Not a 3rd primitive." | **NUANCE** (Doc A/B: Holonomy/Path-order. Doc C: Separates *noncommuting ops* from *path holonomy*. Anomalon shows relay bound arises in *commuting* translation category.) |
| **Quadratic Signature (p,q) vs Physics** | OP-06: Signature (p,q) of B via Sylvester. det B<0 → obstruction to sum-of-squares (diff-of-squares may exist). Hidden-null (CM-P-03). | GR: Lorentzian signature (-+++) fixed by clock integrability + torsion-free. Conformal factor unresolved without clocks/volume. | **SIGNATURE (p,q) IS ALGEBRAIC INVARIANT.** Anomalon: (p,q) from recursive pivots (order/ref invariant). **NOT YET PHYSICAL METRIC SIGNATURE.** Rindler countermodel: Flat space + acceleration → (2,1) signature via optical warp (Sᵢⱼ hyperbolic). "Distinguishes: actual indefinite interval vs obstruction to Euclidean embedding." | **AGREE** (Signature is reconstruction invariant; Physical interpretation requires extra input: clock integrability / tidal test / channel universality) |
| **Calibration / Clock Authority** | OP-06: aᵢ "clock rates", unique up to global scale. "Origin gauge" for W. | SR: Calibrated ideal clocks select conformal representative. "Changes of physical units" as equivalence. | **NO PRIVILEGED PROCESS.** Anomalon: Common scalar arithmetic from *ensemble* {clock, person, sandwich} via Hölder (no-crossing, Archimedean). Ratios ρₓᵧ unit-free. Cross-ship R₁₂^(X) equal iff ρₓᵧ⁽¹⁾=ρₓᵧ⁽²⁾. Drift isolates outlier. "Authority belongs to mutual consistency, not label 'clock'." | **AGREE** (Calibration = equivalence class of processes; Single process insufficient; Cross-ship requires ratio agreement) |
| **Tidal / Curvature Witness** | Not explicit in OP-06. OP-3.5: Tidal residuals falsify J₀/J_δ, not backreaction. | GR: Geodesic deviation D²ξ/dτ² = -Rξuu. Curvature = local path indep obstruction. "Einstein dynamics additional." | **TIDAL OBSTRUCTION = FAILURE OF AFFINE COMPOSITION FOR UNFORCED SHIPS.** Anomalon: (1) Release test objects → local unforcedness. (2) Two unforced ships, initially comoving (ΔL=0, Δu=0, Ω_int=0) → subsequent Δ²L≠0 or Δ²u≠0 witnesses tidal deviation. **Rindler Countermodel:** Flat space, accelerated ships → ρ₄<0, non-affine scalar L(s) (transverse motion). **Projection Obstruction:** Δ²‖d‖ ≠ ‖Δ²d‖. Requires directional comparison (camera pixel u(s)). | **AGREE** (Curvature = non-integrability of local inertial frames; Scalar delays insufficient; Directional + comoving prep required; Rindler mimics signature/delays) |

---

## 2. SMALLEST SET OF INDEPENDENT MATHEMATICAL OBSTRUCTIONS SHARED BY (a)–(d)

The four domains — **(a) SR/GR Metric Reconstruction**, **(b) Non-splitting / Holonomy Transport (R,S,W)**, **(c) Bell/CHSH Contextuality & L¹→L² Lifts**, **(d) Order-Dependent Construction Histories** — are instances of a **Local-to-Global Extension Problem in a Category with a Cone**.

The **three independent obstructions** are:

### **O₁: Cycle / Holonomy Obstruction (Non-Integrability of Local Data)**
*The failure of pairwise/local comparisons to integrate to a global single-valued section (potential, frame, joint distribution, metric).*
*   **(a) GR:** Curvature `R ≠ 0` (local); Weyl scale periods `[A] ∈ H¹` (global); Projective/Conformal gauge freedom before clock fixing.
*   **(b) R,S,W:** Multiplicative cycle `∏R ≠ 1` (slope holonomy); Additive cycle `Ω(γ) = ΣW ≠ 0` (W-holonomy); Relay excess `Eᵢⱼₖ = Δˢ+Ω ≠ 0` (path dependence).
*   **(c) Bell:** Context cycle `(0,0)→(0,1)→(1,1)→(1,0)→(0,0)`. Deterministic parity obstruction `⊕aₓbᵧ = 0=1`. General CHSH value `S > 2` = obstruction to global joint measure `q(λ)`.
*   **(d) Histories:** Additive cycle `Δτ = Tₐ - Tᵦ ≠ 0` (unequal histories); Non-commutation `FG ≠ GF` (operation order); Path holonomy `Tₚ ≠ T_q` (category).

> **Invariant:** A **cycle invariant** (curvature tensor, `Ω(γ)`, CHSH `S`, `Δτ`, commutator `[F,G]`) valued in an abelian group (ℝ, ℤ₂, U(1)) measuring the failure of the diagram to commute.

### **O₂: Cone / Positivity Obstruction (Convex Feasibility Gap)**
*The existence of a solution in the ambient vector space / group completion (signed measures, indefinite metrics, real weights, formal differences) but **not** in the physical cone (probabilities ≥0, PSD Gram matrices, Lorentzian signature, causal order, nonnegative weights).*
*   **(a) GR:** Lorentzian signature `(-,+,+,+)` vs Riemannian `(+,+,+,+)`. Volume form `dV > 0`. Energy conditions (cone of stress-energy tensors). Conformal factor `Ω² > 0`.
*   **(b) R,S,W:** Quadratic signature `(p,q)`. Sum-of-squares cone (Euclidean) vs Indefinite (Lorentzian/split). **Hidden Null (CM-P-03):** `ρₖ=0` but `δₖₗ≠0` forces exit from PSD cone → requires `q>0` (hyperbolic pair).
*   **(c) Bell:** **Nonnegative marginal cone** `M₊(Λ)` vs Signed/Quantum. `S > 2` separates local data from `M₊`. Tsirelson bound `2√2` = boundary of Quantum cone (elliptope). **L¹→L²:** Ordinary `L¹` metric not Hilbert-embeddable (ℓ¹₂ rectangle ∉ cone of Hilbertian metrics). Layer-cake embeds `√d₁` (snowflake cone).
*   **(d) Histories:** Nonnegative weights `wᵢ ≥ 0` (semiring) vs Ring completion (signed). Relay dominance `|Ω| ≤ min(eᵢ)` = inequality constraint (cone of "valid relay comparisons"). Causal order cone (no closed timelike curves).

> **Invariant:** A **separating hyperplane / witness functional** (Bell inequality, determinant sign `det B`, eigenvalue `λ_min`, energy condition `Tₐₑuᵃuᵇ ≥ 0`, relay bound) certifying the local data lies outside the physical cone.

### **O₃: Gauge / Forget Obstruction (Non-Uniqueness & Loss under Quotient)**
*The reconstruction map `F: Models → Records` has non-trivial fibers. "Forgetting" auxiliary structure (origins, phases, units, admission order, coordinates) identifies distinct physical models or loses obstructions.*
*   **(a) GR:** Diffeomorphism `Diff(M)`, Conformal `Ω²`, Projective `α`, Weyl `A→A-dφ`, Unit conventions. `F` not injective.
*   **(b) R,S,W:** Origin gauge `Wᵢⱼ → Wᵢⱼ + hⱼ - hᵢ` (kills individual `W`, retains `Ω`). Global scale `aᵢ → λaᵢ`. **Admission Order Dependence:** Deferred set `Z` depends on pivot order (though final `(p,q)` invariant). **Hidden Null:** `ρ=0` looks redundant, but `δ≠0` reveals it is not (lossy forget of `Z`).
*   **(c) Bell:** Global phase `Ψ→e^{iχ}Ψ` (gauge). Basis/Unitary freedom. **Context-splitting gauge:** `Aₓ⁰ ≠ Aₓ¹` (trivializes obstruction by enlarging model). Signed measure `q(λ)` = group completion of positive cone (forgets positivity).
*   **(d) Histories:** Run/preparation relabeling (cross-run identification). **Star-graph collapse:** 2-ship sequential runs lose off-diagonal `Dᵢⱼ` (forgetting simultaneous multi-body comparisons). **Diachronic Drift:** Forgetting run-index mimics dimension lift (ρ>0). **Pairwise Back-reaction:** Forgetting partner-configuration mimics hidden null (δ≠0).

> **Invariant:** The **kernel of the forget map** / **gauge group action** on the model space. Obstructions surviving forgetting are precisely those factoring through the record (`I = Î ∘ F`).

---

## 3. EXACT COUNTERMODELS FOR EVERY CONFLATION FOUND

| # | Conflation (False Equivalence) | Exact Countermodel | Resolution (Surviving Distinction) |
| :--- | :--- | :--- | :--- |
| **1** | **Curvature ⇔ Indefinite Quadratic Signature (ρ<0)** | **Rindler Congruence in Minkowski Space.** 4 ships at fixed `ξᵢ`, transverse separation. `aᵢ=ξᵢ`, `Rᵢⱼ=ξⱼ/ξᵢ`. `Sᵢⱼ` = hyperbolic distance in `ℍ²`. `B⁽¹⁾` yields `ρ₄ < 0`, signature `(2,1)`. **Riemann Tensor `R=0`**. | **Optical Warping ≠ Spacetime Curvature.** Signature `(p,q)` arises from `Sᵢⱼ = Lᵢⱼ/(2aᵢ)` (division by clock rate `aᵢ`). Intrinsic curvature requires **tidal obstruction** (Δ²L≠0 for *unforced, initially comoving* ships) or **channel universality** (achromatic `Fᵢⱼ^null`). |
| **2** | **Bell Violation ⇔ Signaling / Nonlocality ⇔ Requires Hilbert Space** | **PR Box (No-Signaling, S=4).** `p(a,b|x,y) = ½ δ_{a⊕b, xy}`. Marginals `1/2` (no signaling). **No standard Born-rule realization** (Tsirelson bound `2√2`). **Signed Measure Realization:** `q(λ) = ¹/₁₆(1 + Σ(-1)^{xy}aₓbᵧ)` with `N*=½`. | **Bell Violation = Obstruction to *Commutative* Global Section.** PR Box ∈ No-Signaling \ Quantum. Signed measure exists in **Group Completion** (Vector Space) but not **Positive Cone**. Hilbert space (Quantum) is *one* noncommutative resolution; not forced. |
| **3** | **Kinematic Compatibility (Microcausality + Bell Violation) ⇔ Dynamical Backreaction Consistency** | **Algebraic QFT on Fixed Curved Background.** Net `O ↦ A(O)` on `(M,g)`. Microcausality `[A(Oₐ),A(O_b)]=0`. State `ω`. GNS `(π_ω, H_ω, Ω_ω)`. Bell violation via entangled `ω`. **Semiclassical Einstein Eq `Gₐᵦ = 8πG ⟨Tₐᵦ⟩_ren` NOT SATISFIED** (renormalization ambiguities, state dependence, fluctuations `⟨T²⟩-⟨T⟩²`). | **Kinematics (Algebra + State) ≠ Dynamics (Backreaction).** Fixed-background AQFT is consistent kinematics. Semiclassical gravity is an *additional model* with open existence/uniqueness problems. No "joint obstruction" at kinematic level. |
| **4** | **Non-Affine Scalar Signal Comparison (Δ²L≠0) ⇔ Spacetime Curvature / Tidal Force** | **Two Inertial Ships with Transverse Velocity in Minkowski Space.** Ship 1: `A(t)=(t,0,0)`. Ship 2: `B(t)=(t, 3, ⅗t)`. Both unforced (inertial). Round-trip delay `L(s) = ⁹/₈ s + ¹⁵/₈ √(s²+16)`. `Δ²L(0) = ¹⁵/₄ ≠ 0`. **Vector displacement `d(t)` has `Δ²d = 0`.** | **Projection Obstruction: `Δ²‖d‖ ≠ ‖Δ²d‖`.** Scalar delay `L` loses directional data. Tidal curvature requires **directional comparison** (camera pixel `u(s)`) + **initially comoving preparation** (`ΔL=0, Δu=0, Ω_int=0`). Transverse motion mimics `Δ²L≠0` without curvature. |
| **5** | **Square-Root Lift (L² Embedding) ⇔ Quantization** | **Classical Statistical Manifold with Fisher Metric.** `p_θ → √p_θ ∈ L²(μ)`. Induced metric `¼ Fisher Info`. **Observables = Multiplication Operators `M_f` (Commuting).** Mixtures: `√(λp+(1-λ)q) ≠ λ√p + (1-λ)√q`. Markov map `K` → no fixed linear `U` with `U√p = √(Kp)`. | **L² Lift = Commutative Operator Algebra (Classical).** Quantization requires: **Noncommutative Algebra**, **Tensor Product Locality**, **Phase Relations** (`e^{iθ}`), **Unitary Dynamics**. Square root is a *Hilbert representation of classical comparison geometry*. |
| **6** | **Zero Diagonal Residual (ρₖ=0) ⇔ Permanent Redundancy** | **5-Ship Hidden Null (Anomalon Sec 2 / OP-06 CM-P-03).** Base: `D₁₂=3, D₁₃=4, D₂₃=5` → `B₃=diag(9,16)`. Ship 4: `D₁₄²=25, D₂₄²=16, D₃₄²=9` → `ρ₄=0`. Ship 5: `D₁₅²=25, D₂₅²=16, D₃₅²=73` → `ρ₅=0`. **Cross-residual `δ₄₅ = 1 ≠ 0`** (`D₄₅²=62` vs predicted `64`). Joint admission forces **2 new components (1 pos, 1 neg)** → Signature `(3,1)`. | **ρₖ=0 only certifies "in span of current basis *for diagonal*".** Cross-residuals `δₖₗ` detect **hidden null directions**. Deferred set `Z` tracks "currently accounted" vs "certified redundant". Forgetting `Z` loses the obstruction. |
| **7** | **Path Dependence / Relay Excess ⇔ Non-Commutativity of Operations** | **Commuting Translation Category (Anomalon Relay Bound).** On `T₁`, loops `C⁺, C⁻` are translations `x ↦ x + τ`. **Translations commute.** Relay excess `Eᵢⱼₖ = (Fⱼₖ∘Fᵢⱼ) - Fᵢₖ` is a *constant translation difference*. Bound `|Ω| ≤ min(eᵢ)` is a constraint on these constants. **Kimi/Fugu Countermodel:** Reset maps `R₀, R₁` (non-invertible, non-commuting) on 2 states. | **Two Independent Structures:** (1) **Path Holonomy** (Category/Groupoid): Exists in *commuting* translation groups (Abelian). (2) **Operational Non-Commutation** (Semigroup): `FG ≠ GF` (e.g., Quantum measurements, Reset maps). Relay dominance is a *cone constraint* (O₂) on path holonomy, not a signature of non-commutativity. |
| **8** | **Common Calibration Factor (Rᵢⱼ) ⇔ Single Authoritative Clock Process** | **Three-Process Ensemble with Drift (Anomalon Calibration Obstruction 1).** Processes `{Clock, Person, Sandwich}` on Ship 1. `σ_C` drifts relative to `σ_P, σ_S`. No-crossing fails for `(C,P)` and `(C,S)`. `(P,S)` satisfy no-crossing. **Ensemble isolates Clock as outlier.** Cross-ship: `R₁₂^(C) ≠ R₁₂^(P)` if `ρ_CS⁽¹⁾ ≠ ρ_CS⁽²⁾` (e.g., Ship 2 warmer → sandwich decays faster). | **Calibration = Mutual Consistency of Ensemble.** No single process is authoritative. "Proper Time" = Common factor `aᵢ` of a **maximal no-crossing, Archimedean sub-ensemble**. Cross-ship calibration requires **ratio identity** `ρₓᵧ⁽¹⁾ = ρₓᵧ⁽²⁾` across *all* processes in the ensemble. |
| **9** | **Quadratic Signature (p,q) ⇔ Physical Metric Signature (Lorentzian)** | **Rindler Optical Geometry (Anomalon Sec 1 Countermodel).** Flat Minkowski, accelerated ships. `Sᵢⱼ` hyperbolic → `B⁽¹⁾` signature `(2,1)`. **Schwarzschild Spatial Slice:** Curved space, static ships. `Sᵢⱼ` curved → `B⁽¹⁾` signature `(2,1)` (locally). **Both yield `ρ₄ < 0`.** | **Signature (p,q) = Algebraic Invariant of Comparison Algebra.** Physical Lorentzian signature requires: (1) **Clock Integrability** (Weyl `A` exact → `∇g=0`), (2) **Tidal Obstruction** (Unforced ships, comoving, `Δ²L≠0`), (3) **Channel Universality** (Single maximal `F^null` bounding all signals). Optical distortion in flat space mimics indefinite signature. |
| **10** | **Global Amplitude / Phase (Ψ) ⇔ Resolution of CHSH Obstruction** | **Global Amplitude Model for CHSH.** `Ψ(λ) ∈ ℂ¹⁶`, `q_λ = |Ψ(λ)|²`. Marginalization `pₓᵧ(a,b) = Σ_{λ|ₓᵧ=(a,b)} |Ψ(λ)|²`. **`q` is a nonnegative global distribution.** CHSH proof applies: `S ≤ 2`. **Phases cancel in `|Ψ|²`.** Context-dependent coherent combination (e.g., `Ψₓᵧ = Uₓᵧ Ψ`) changes the extension problem (denies single `q`), but is an *extra postulate*, not a consequence of `√p`. | **Phases in Global `Ψ` do not help under standard marginalization.** CHSH obstruction is **Cone Obstruction (O₂)** in the space of *nonnegative measures*. Signed measure `q(λ)` (Group Completion) resolves it algebraically (`N* = (|S|-2)/4`), but violates positivity. Quantum resolution replaces *commutative* probability simplex with *noncommutative* state space (Density matrices), changing the category. |

### Receipt

- Response ID: gen-1797645086-PQKJB9EDCRyLuGLrghjn
- Finish reason: stop
- SSE done: True
- Duration: 336.4s
- Usage: {"prompt_tokens": 64009, "completion_tokens": 15068, "total_tokens": 79077, "cost": 0, "is_byok": false, "prompt_tokens_details": {"cached_tokens": 0, "cache_write_tokens": 0, "audio_tokens": 0, "video_tokens": 0}, "cost_details": {"upstream_inference_cost": 0, "upstream_inference_prompt_cost": 0, "upstream_inference_completions_cost": 0}, "completion_tokens_details": {"reasoning_tokens": 8645, "image_tokens": 0, "audio_tokens": 0}}




## Prompt 2 — OP-07: Minimal Directional Record Separating Inertial and Twirled Trajectories

- Model key: `OR-NEMOTRON-ULTRA`
- Model: `nvidia/nemotron-3-ultra-550b-a55b:free`
- Provider: `openrouter` (free)
- Request parameters: {"max_tokens": 32768, "temperature": 0}
- Input chars: 146273
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\paper.md"]

### Response

**OP-07 — Minimal directional record separating inertial and twirled trajectories**

---

### 1.  The two trajectories (same \(r(t)\), same \(\tau(t)\))

**Inertial realization (OP‑02 benchmark)**  
Ship \(A\) at origin; ship \(B\) moves on  
\[
\mathbf x_{\rm in}(t)=\bigl(v(t-t_*),\;b,\;0\bigr),\qquad 
v=\tfrac35,\; b=4,\; t_*=0,\; \gamma=\tfrac54.
\]
Radial distance and proper time:
\[
r(t)=\sqrt{b^2+v^2t^2}=\sqrt{16+\tfrac{9}{25}t^2},\qquad
\tau(t)=c_2+\frac{t}{\gamma}=\tfrac45 t \quad (c_2=0).
\]

**Twirled non‑inertial interpolation (corrected construction)**  
\[
\mathbf x_{\rm tw}(t)=r(t)\,\widehat{\mathbf n}_\theta\bigl(s(t)\bigr),
\]
with the **same** \(r(t)\) and the **same** angular parameter  
\[
s(t)=\arctan\frac{vt}{b}=\arctan\frac{3t}{20},
\]
but the bearing is taken on a small circle of colatitude \(\theta=\pi/3\):
\[
\widehat{\mathbf n}_\theta(s)=
\Bigl(\sin\theta\cos\tfrac{s}{\sin\theta},\;
      \sin\theta\sin\tfrac{s}{\sin\theta},\;
      \cos\theta\Bigr),\qquad
\sin\theta=\tfrac{\sqrt3}{2},\;\cos\theta=\tfrac12.
\]

---

### 2.  Explicit bearing sequence at three sampling points

| \(t\) | \(s(t)=\arctan(3t/20)\) | Inertial bearing \(\widehat{\mathbf n}_{\rm in}(t)=\dfrac{(vt,\,b,\,0)}{r(t)}\) | Twirled bearing \(\widehat{\mathbf n}_\theta(s(t))\) |
|:---:|:---:|:---|:---|
| \(-4\) | \(\arctan(-0.6)\approx -0.5404\) | \(\bigl(-0.5145,\;0.8575,\;0\bigr)\) | \(\bigl(0.702,\;-0.507,\;0.5\bigr)\) |
| \(0\)  | \(0\) | \(\bigl(0,\;1,\;0\bigr)\) | \(\bigl(0.866,\;0,\;0.5\bigr)\) |
| \(4\)  | \(\arctan(0.6)\approx 0.5404\) | \(\bigl(0.5145,\;0.8575,\;0\bigr)\) | \(\bigl(0.702,\;0.507,\;0.5\bigr)\) |

**Distinguishing power:** A single camera frame at any of these times (e.g. \(t=0\)) records a bearing that is **impossible** for the inertial trajectory (the inertial bearing always lies in the \(xy\)-plane, while the twirled bearing has a constant \(z\)-component \(0.5\)). Hence a **finite directional record of one bearing measurement** suffices to separate the two realizations.

---

### 3.  Proof that all four scalar channels are identical

The four scalar observables of OP‑02 are:
\[
L(t)=r(t),\qquad L_2(\tau)=r(t(\tau)),\qquad
F_{12}(t)=\tau(q)\text{ where }q-r(q)=t,\qquad
F_{21}(\tau)=q+r(q)\text{ where }q=t(\tau).
\]
They depend **only** on the radial function \(r(t)\) and the proper‑time function \(\tau(t)\).

For the twirled trajectory:
1. **Radial distance:** \(|\mathbf x_{\rm tw}(t)| = r(t)\,|\widehat{\mathbf n}_\theta(s(t))| = r(t)\) by construction.
2. **Speed:** Using the corrected computation (core document, §2),
   \[
   |\dot{\mathbf x}_{\rm tw}|^2 = \dot r^2 + r^2\dot s^2.
   \]
   For the inertial motion, \(\dot r^2 + r^2\dot\phi^2 = v^2\) with \(\phi(t)=s(t)\). Hence \(|\dot{\mathbf x}_{\rm tw}| = v\) (constant).
3. **Proper time:** \(d\tau = \sqrt{1-v^2}\,dt = dt/\gamma\), so \(\tau(t) = t/\gamma + \text{const}\), exactly the same as for the inertial ship.

Because \(r(t)\) and \(\tau(t)\) are **identical functions** for the two trajectories, every scalar channel \(L, L_2, F_{12}, F_{21}\) is **exactly the same** for all \(t\) (and therefore at every sampling point).

---

### 4.  Minimality statement

A **single bearing measurement** (one camera frame at any \(t\) where the two bearings differ, e.g. \(t=0\)) is a finite directional certificate that distinguishes the inertial realization from the twirled interpolation. No continuous bearing stream is required; the discrete record \(\widehat{\mathbf n}_\theta(s(t_0)) \neq \widehat{\mathbf n}_{\rm in}(t_0)\) at one instant \(t_0\) already breaks the degeneracy left by the four scalar channels.

\[
\boxed{\text{Minimal directional record: one bearing sample at any } t \text{ with } \sin\theta\neq0.}
\]

### Receipt

- Response ID: gen-1797645576-LumtepHgl15dNdb5vxpY
- Finish reason: stop
- SSE done: True
- Duration: 90.1s
- Usage: {"prompt_tokens": 37664, "completion_tokens": 4216, "total_tokens": 41880, "cost": 0, "is_byok": false, "prompt_tokens_details": {"cached_tokens": 0, "cache_write_tokens": 0, "audio_tokens": 0, "video_tokens": 0}, "cost_details": {"upstream_inference_cost": 0, "upstream_inference_prompt_cost": 0, "upstream_inference_completions_cost": 0}, "completion_tokens_details": {"reasoning_tokens": 2962, "image_tokens": 0, "audio_tokens": 0}}


## Prompt 3 — OP-08: Minimum-Cardinality Real / Complex / GPT Discrimination

- Model key: `OR-NEMOTRON-ULTRA`
- Model: `nvidia/nemotron-3-ultra-550b-a55b:free`
- Provider: `openrouter` (free)
- Request parameters: {"max_tokens": 32768, "temperature": 0}
- Input chars: 150214
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\paper.md"]

### Response

**OP-08 — Minimum‑cardinality real/complex/GPT discrimination experiment**

---

### 1.  Three classes to be separated

| Class | Description |
|-------|-------------|
| **Rebit** | Two‑level real quantum mechanics (states = real density matrices, effects = real POVMs). |
| **Complex qubit** | Standard two‑level complex quantum mechanics. |
| **General no‑signaling (GPT)** | Any generalized probabilistic theory that respects the no‑signaling principle; includes PR‑box correlations. |

We must distinguish all three pairwise.  The minimal experimental certificates split naturally into a **local two‑level geometry** test (separates rebit from complex qubit) and a **composition** test (separates quantum mechanics – both real and complex – from general no‑signaling).

---

### 2.  Certificate 1 — Local two‑level geometry (three mutually unbiased bases)

**Procedures**  
*Preparations (3):*  \(P_{Z+}, P_{X+}, P_{Y+}\) – prepare the \(+1\) eigenstates of the Pauli operators \(Z, X, Y\).  
*Measurements (3):*  \(M_Z, M_X, M_Y\) – projective measurements of \(Z, X, Y\).  
*Composition procedures:*  none (single‑system test).

**Finite probability table**  

| Prepared \ Measured | \(M_Z\) | \(M_X\) | \(M_Y\) |
|---------------------|---------|---------|---------|
| \(P_{Z+}\)          | 1       | 1/2     | 1/2     |
| \(P_{X+}\)          | 1/2     | 1       | 1/2     |
| \(P_{Y+}\)          | 1/2     | 1/2     | 1       |

**Realisation in complex qubit**  
\(|0\rangle,\; |+\rangle=\frac{|0\rangle+|1\rangle}{\sqrt2},\; |+i\rangle=\frac{|0\rangle+i|1\rangle}{\sqrt2}\) with Pauli measurements.

**Impossibility in rebit**  
In a rebit states are real vectors on a circle.  Pairwise overlap \(1/2\) requires angles \(\pi/4\) modulo \(\pi/2\).  Three directions on a circle cannot have all pairwise angles \(\pi/4\) (sum would be \(3\pi/4 \neq 2\pi\)).  Hence no rebit realisation exists.

**Minimum procedure count for this separation**  
\[
\boxed{3\ \text{preparations} + 3\ \text{measurements} = 6\ \text{procedures}}
\]

---

### 3.  Certificate 2 — Composition (CHSH Bell test)

**Procedures**  
*Preparation (1):*  \(P_{\Phi^+}\) – prepares the entangled state \(|\Phi^+\rangle = \frac{|00\rangle+|11\rangle}{\sqrt2}\).  
*Measurements (4):*  \(A_0=Z,\; A_1=X\) for Alice; \(B_0=\frac{Z+X}{\sqrt2},\; B_1=\frac{Z-X}{\sqrt2}\) for Bob.  
*Composition procedures:*  none beyond the bipartite preparation (the preparation itself creates the composite system).

**Finite probability table (isotropic CHSH family with \(\eta=1/\sqrt2\))**  

\[
P(a,b|x,y) = \frac{1}{4}\bigl(1 + ab\,E_{xy}\bigr),\qquad
E_{00}=E_{01}=E_{10}=\frac{1}{\sqrt2},\; E_{11}=-\frac{1}{\sqrt2}.
\]

This yields the CHSH value \(S = 2\sqrt2\).

**Realisation in quantum mechanics (both real and complex)**  
The above state and measurements are entirely real; they work in both rebit and complex qubit.

**General no‑signaling realisation (PR box)**  
\[
P_{\text{PR}}(a,b|x,y) = \begin{cases}
1/2 & a\oplus b = xy,\\
0   & \text{otherwise},
\end{cases}
\]
which gives \(S=4\).  This table satisfies all no‑signaling constraints but violates Tsirelson’s bound \(S\le 2\sqrt2\); hence it is **not** realisable in any quantum theory.

**Impossibility proof for quantum mechanics**  
For any \(\pm1\)-valued observables \(A_0,A_1,B_0,B_1\) on a Hilbert space, the CHSH operator satisfies \(\mathcal{B}^2 = 4I - [A_0,A_1]\otimes[B_0,B_1]\), so \(\|\mathcal{B}\|\le 2\sqrt2\).  Therefore \(S>2\sqrt2\) is impossible in quantum mechanics.

**Minimum procedure count for this separation**  
\[
\boxed{1\ \text{preparation} + 4\ \text{measurements} = 5\ \text{procedures}}
\]

---

### 4.  Why local tomography alone does **not** force complex quantum mechanics

The states  
\[
\rho_0 = \frac{I\otimes I}{4},\qquad
\rho_1 = \frac{I\otimes I + Y\otimes Y}{4}
\]
have identical statistics for all **local** real‑symmetric effects (i.e. all product measurements of \(I,X,Z\)), but differ in the expectation of the **joint** observable \(Y\otimes Y\):
\[
\operatorname{Tr}(\rho_0\,Y\otimes Y)=0,\qquad
\operatorname{Tr}(\rho_1\,Y\otimes Y)=1.
\]
Thus real quantum mechanics **fails local tomography** (the two states are locally indistinguishable but globally distinct), while complex quantum mechanics **satisfies local tomography** (product‑local statistics determine the state uniquely).

However, a general no‑signaling GPT can also be “completed by its product‑setting statistics” (i.e. satisfy local tomography) and still contain PR‑box correlations.  Hence **local tomography does not single out complex quantum mechanics**; it only separates real quantum composition from complex quantum composition, but does not separate quantum mechanics from the larger no‑signaling set.

---

### 5.  Summary of minimum procedure counts

| Separation | Certificate | Preparations | Measurements | Composition procedures | Total |
|------------|-------------|--------------|--------------|------------------------|-------|
| Rebit vs. Complex qubit | Three‑MUB (local geometry) | 3 | 3 | 0 | **6** |
| Quantum (both) vs. General no‑signaling | CHSH (composition) | 1 | 4 | 0 | **5** |

The two certificates together distinguish all three classes:
* The three‑MUB table is realisable in the complex qubit but **not** in the rebit.
* The CHSH table with \(S=2\sqrt2\) is realisable in both rebit and complex qubit, while the PR box (\(S=4\)) is realisable in general no‑signaling but **not** in any quantum theory.

No smaller set of procedures can achieve these separations: the three‑MUB test is minimal for witnessing the third mutually unbiased basis, and the CHSH test is the minimal Bell scenario (two parties, two settings, two outcomes).

### Receipt

- Response ID: gen-1797645666-HXNQHjEvNivLIKPMbvRY
- Finish reason: stop
- SSE done: True
- Duration: 420.5s
- Usage: {"prompt_tokens": 38966, "completion_tokens": 18655, "total_tokens": 57621, "cost": 0, "is_byok": false, "prompt_tokens_details": {"cached_tokens": 0, "cache_write_tokens": 0, "audio_tokens": 0, "video_tokens": 0}, "cost_details": {"upstream_inference_cost": 0, "upstream_inference_prompt_cost": 0, "upstream_inference_completions_cost": 0}, "completion_tokens_details": {"reasoning_tokens": 17031, "image_tokens": 0, "audio_tokens": 0}}


## Prompt 4 — OP-09: Calibration-Invariant Residual for Tidal-Tagged Coherent Trials

- Model key: `OR-NEMOTRON-ULTRA`
- Model: `nvidia/nemotron-3-ultra-550b-a55b:free`
- Provider: `openrouter` (free)
- Request parameters: {"max_tokens": 32768, "temperature": 0}
- Input chars: 155981
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\paper.md"]

### Response

**OP-09 — Calibration-invariant residual for tidal-tagged coherent trials**

---

### 1.  Explicit residual formula

Let three tidal preparations be labelled by their calibrated tidal parameters  
\(\kappa_1,\kappa_2,\kappa_3\) (distinct, ordered \(\kappa_1<\kappa_2<\kappa_3\)).  
For each preparation \(\pi\) we have a **calibrated corrected phase**  
\(\phi_\pi^{\rm corr}\) obtained after subtracting the special‑relativistic and frame‑transport contributions:
\[
\phi_\pi^{\rm corr} = \phi_\pi^{\rm obs} - \phi_\pi^{\rm SR} - \phi_\pi^{\rm frame}.
\]

The **calibration‑invariant residual** is the second divided difference of the corrected phase with respect to the tidal label:
\[
\boxed{
\mathcal{R}(\kappa_1,\kappa_2,\kappa_3)
\;:=\;
\frac{\phi_3^{\rm corr}-\phi_2^{\rm corr}}{\kappa_3-\kappa_2}
\;-\;
\frac{\phi_2^{\rm corr}-\phi_1^{\rm corr}}{\kappa_2-\kappa_1}
}
\tag{1}
\]

If the three tidal labels are equally spaced, \(\kappa_2-\kappa_1=\kappa_3-\kappa_2=\Delta\kappa\), this reduces to the familiar second difference
\[
\mathcal{R} = \frac{\phi_3^{\rm corr} - 2\phi_2^{\rm corr} + \phi_1^{\rm corr}}{\Delta\kappa}.
\]

---

### 2.  Transformation law (gauge invariance)

The following reparametrisations are **admitted** as gauge freedoms:

* **Global phase shift:** \(\phi_\pi^{\rm corr} \mapsto \phi_\pi^{\rm corr} + c\)  (choice of phase reference).
* **Tidal‑label shift:** \(\kappa_\pi \mapsto \kappa_\pi + b\)  (choice of zero for the tidal parameter).

Under these transformations the residual (1) is **strictly invariant**:
\[
\mathcal{R} \;\mapsto\; \mathcal{R}.
\]

If a **tidal‑label scaling** \(\kappa_\pi \mapsto a\kappa_\pi\) (\(a\neq0\)) is also admitted (change of units), the residual scales as \(\mathcal{R}\mapsto \mathcal{R}/a\).  In that case a dimensionless invariant can be formed by multiplying by a characteristic \(\kappa\)‑difference, e.g. \((\kappa_3-\kappa_1)\mathcal{R}\), but the bounded‑drift class below assumes the \(\kappa\)‑scale is fixed by the experimental calibration of the tidal preparation.

---

### 3.  Identifiability theorem

**Setting.**  
We work in the model class \(\mathcal{J}_\delta\) where the corrected phase is assumed to follow a linear law
\[
\phi_\pi^{\rm corr} = \phi_0 + \delta\,\kappa_\pi
\]
plus an **unknown but bounded run‑dependent drift** \(\phi_r^{\rm drift}\):
\[
\phi_\pi^{\rm corr} = \phi_0 + \delta\,\kappa_\pi + \phi_r^{\rm drift}, \qquad |\phi_r^{\rm drift}| \le \varepsilon.
\]
The drift bound \(\varepsilon\) is established independently by null runs (preparations with \(\kappa=0\)) and by randomised ordering of the three tidal preparations.

**Theorem (Identifiability of cross‑dependence).**  
Let the three tidal preparations be performed in a randomised order with null runs interleaved.  Define the measured residual \(\mathcal{R}_{\rm meas}\) by (1).  Then:

* **If** \(|\mathcal{R}_{\rm meas}| > \dfrac{2\varepsilon}{\min(\kappa_2-\kappa_1,\,\kappa_3-\kappa_2)}\) (for equally spaced \(\kappa\) this is \(2\varepsilon/\Delta\kappa\)),  
  **the data cannot be explained by any combination of the linear law \(\phi_0+\delta\kappa\) and a drift bounded by \(\varepsilon\).**  
  Hence a genuine **cross‑dependence** (tidal backreaction, or any deviation from the declared \(\mathcal{J}_\delta\) law) is identified at the confidence level associated with the drift bound.

* **If** \(|\mathcal{R}_{\rm meas}| \le \dfrac{2\varepsilon}{\min(\kappa_2-\kappa_1,\,\kappa_3-\kappa_2)}\),  
  the data are **compatible** with the no‑backreaction model \(\mathcal{J}_\delta\) plus bounded drift; no cross‑dependence is forced.

*Proof sketch.*  The worst‑case drift contribution to the numerator of (1) is \(\pm 2\varepsilon\).  Dividing by the smallest \(\kappa\)‑spacing gives the stated bound.  Randomised ordering and null runs guarantee that the drift bound applies to each preparation independently.  ∎

---

### 4.  Exact models: when drift can and cannot be excluded

#### (a)  Bounded‑drift model (cross‑dependence **can** be excluded/identified)
* **Preparation:** Three tidal labels \(\kappa=0,1,2\) (equally spaced, \(\Delta\kappa=1\)).  
* **Null runs:** Repeated \(\kappa=0\) preparations give phase spread \(\le \varepsilon = 0.05\) rad.  
* **Measured corrected phases:** \(\phi_0^{\rm corr}=0.00,\; \phi_1^{\rm corr}=0.30,\; \phi_2^{\rm corr}=0.62\) rad.  
* **Residual:** \(\mathcal{R} = 0.62 - 2\times0.30 + 0.00 = 0.02\) rad.  
* **Bound:** \(2\varepsilon/\Delta\kappa = 0.10\) rad.  
* **Conclusion:** \(|\mathcal{R}|=0.02 \le 0.10\) → data compatible with \(\mathcal{J}_\delta\) (linear law \(\delta=0.30\) rad/unit) plus bounded drift.  No cross‑dependence is identified.

* **Alternative measured phases:** \(\phi_0^{\rm corr}=0.00,\; \phi_1^{\rm corr}=0.30,\; \phi_2^{\rm corr}=0.75\) rad.  
* **Residual:** \(\mathcal{R} = 0.75 - 0.60 = 0.15\) rad.  
* **Conclusion:** \(|\mathcal{R}|=0.15 > 0.10\) → **cross‑dependence identified** (e.g. a quadratic tidal term \(\delta_2\kappa^2\) with \(\delta_2\approx0.075\) rad/unit², or a backreaction \(\delta\kappa\) with \(\delta\) depending on \(\kappa\)).

#### (b)  Unbounded‑drift countermodel (cross‑dependence **cannot** be identified)
* **Assumption:** The drift \(\phi_r^{\rm drift}\) is **unrestricted** (no null‑run bound, no randomised ordering).  
* **Any** set of three measured phases \(\phi_1^{\rm corr},\phi_2^{\rm corr},\phi_3^{\rm corr}\) can be reproduced by choosing  
  \(\phi_r^{\rm drift} = \phi_\pi^{\rm corr} - (\phi_0+\delta\kappa_\pi)\) with suitable \(\phi_0,\delta\).  
* **Residual \(\mathcal{R}\)** can take any value without implying any tidal backreaction.  
* **Conclusion:** Unbounded drift is an **explicit countermodel** to mechanism identification; the residual \(\mathcal{R}\) loses all discriminatory power unless the drift is independently bounded.

---

### 5.  Summary

| Item | Content |
|------|---------|
| **Residual** | \(\displaystyle \mathcal{R} = \frac{\phi_3^{\rm corr}-\phi_2^{\rm corr}}{\kappa_3-\kappa_2} - \frac{\phi_2^{\rm corr}-\phi_1^{\rm corr}}{\kappa_2-\kappa_1}\) |
| **Gauge invariance** | Invariant under \(\phi\mapsto\phi+c\) and \(\kappa\mapsto\kappa+b\); scales as \(1/a\) under \(\kappa\mapsto a\kappa\). |
| **Identifiability theorem** | \(|\mathcal{R}| > 2\varepsilon/\min(\Delta\kappa)\) ⇒ cross‑dependence identified; \(|\mathcal{R}| \le\) bound ⇒ compatible with \(\mathcal{J}_\delta\) + bounded drift. |
| **Bounded‑drift model** | Null runs + randomised order give finite \(\varepsilon\); residual larger than drift‑induced bound signals genuine tidal backreaction (or any deviation from the linear law). |
| **Unbounded‑drift countermodel** | Without a drift bound, any \(\mathcal{R}\) can be mimicked by drift; no identification of cross‑dependence is possible. |

This residual, its transformation law, and the identifiability theorem satisfy the acceptance criterion: an explicit formula, its gauge behaviour, a theorem stating when drift can/cannot be excluded, and the unbounded‑drift countermodel that prevents mechanism identification without further calibration.

### Receipt

- Response ID: gen-1797646086-TxTtlRM5fxKgolUPIWRh
- Finish reason: stop
- SSE done: True
- Duration: 168.8s
- Usage: {"prompt_tokens": 40613, "completion_tokens": 9934, "total_tokens": 50547, "cost": 0, "is_byok": false, "prompt_tokens_details": {"cached_tokens": 0, "cache_write_tokens": 0, "audio_tokens": 0, "video_tokens": 0}, "cost_details": {"upstream_inference_cost": 0, "upstream_inference_prompt_cost": 0, "upstream_inference_completions_cost": 0}, "completion_tokens_details": {"reasoning_tokens": 7917, "image_tokens": 0, "audio_tokens": 0}}


## Prompt 5 — OP-10: One-Loop Transport / Phase Joint Discriminator

- Model key: `OR-NEMOTRON-ULTRA`
- Model: `nvidia/nemotron-3-ultra-550b-a55b:free`
- Provider: `openrouter` (free)
- Request parameters: {"max_tokens": 32768, "temperature": 0}
- Input chars: 163244
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\paper.md"]

### Response

**OP-10 — One-loop transport/phase joint discriminator**

---

### 1.  The closed two‑path loop

We work on a contractible patch of the curved metric  

\[
g = -dt^2 + dz^2 + R^2\bigl(d\theta^2 + \sin^2\theta\,d\phi^2\bigr),\qquad R=1.
\]

Choose three events with large enough time separations that every segment is timelike:

* \(p = (t=0,\; \theta=0,\; \phi=0)\)
* \(r = (t=T,\; \theta=\pi/2,\; \phi=0)\)
* \(q = (t=2T,\; \theta=\pi/2,\; \phi=\pi/2)\)

The two future‑directed paths from \(p\) to \(q\) are  

* \(\alpha = p \to r \to q\) (two geodesic segments),  
* \(\beta = p \to q\) (single geodesic segment).

Their spatial projections form a spherical triangle of area \(A = \pi/2\) on the unit sphere.

---

### 2.  Metric‑transport predictions (class \(\mathsf M\))

**Transported‑direction mismatch.**  
Align a marked spatial direction (e.g. the vector \(\partial_\theta\)) at \(p\). Parallel‑transport it along \(\alpha\) and \(\beta\) using the Levi‑Civita connection of \(g\). At \(q\) the two transported vectors differ by a rotation equal to the enclosed area:

\[
K_{\alpha\beta}^{\mathsf M} = \text{rotation by } \theta = A = \frac{\pi}{2} \;\;(\text{mod }2\pi).
\]

Hence \(K_{\alpha\beta}^{\mathsf M} \neq I\).

**Coherent‑phase table.**  
Send a spin‑\(1/2\) particle (or any quantum system whose phase accumulates a geometric term from the transport of its internal state) through a two‑path interferometer that follows \(\alpha\) and \(\beta\). The total phase difference is  

\[
\Delta\phi^{\mathsf M} = \omega\,\Delta\tau + \phi_{\text{geom}},
\]

where \(\Delta\tau\) is the proper‑time difference between the paths and \(\phi_{\text{geom}}\) is the Pancharatnam–Berry phase. For the symmetric triangle chosen, \(\Delta\tau = 0\). The geometric phase for a spin‑\(1/2\) particle is half the solid angle:

\[
\phi_{\text{geom}} = \frac{A}{2} = \frac{\pi}{4}.
\]

Thus the phase table (for this single tidal preparation) is  

\[
\boxed{\Delta\phi^{\mathsf M} = \frac{\pi}{4}}.
\]

---

### 3.  Flat fixed‑transport alternative (class \(\mathsf F_0\))

The flat model uses the Minkowski metric \(\eta = -dt^2 + dz^2 + dx^2 + dy^2\) with the **fixed** no‑anomalous transport rule \(\nabla^\eta_u E_A = 0\) for both classical frames and the quantum channel’s internal state.

* **Transported direction:** Flat parallel transport is path‑independent, so  
  \[
  K_{\alpha\beta}^{\mathsf F_0} = I.
  \]

* **Phase:** With the same proper‑time matching (achieved by choosing the flat clock functional \(L = L_g\) as in OP‑03), \(\Delta\tau = 0\). The fixed flat connection gives zero geometric phase, so  
  \[
  \Delta\phi^{\mathsf F_0} = 0.
  \]

The joint record \((K_{\alpha\beta}^{\mathsf F_0}=I,\; \Delta\phi^{\mathsf F_0}=0)\) **differs** from the metric prediction \((K_{\alpha\beta}^{\mathsf M}\neq I,\; \Delta\phi^{\mathsf M}=\pi/4)\).

---

### 4.  Arbitrary channel‑drift alternative

This is the flat fixed‑transport model supplemented by an **unrestricted, run‑dependent phase drift** \(\phi^{\text{drift}}\) added to the quantum channel. The drift can be chosen to exactly cancel the phase difference:

\[
\phi^{\text{drift}} = \frac{\pi}{4} \quad\Longrightarrow\quad \Delta\phi^{\text{drift}} = \frac{\pi}{4}.
\]

However, the drift **does not affect** the classical transported‑direction record, which remains  

\[
K_{\alpha\beta}^{\text{drift}} = I.
\]

Hence the joint record \((I,\; \pi/4)\) is still **not** reproduced.

---

### 5.  Adjustable‑transport alternative (flat background with freely chosen vector transport)

As shown in OP‑03, if the flat theory is allowed to choose its vector‑transport tensor \(Q\) arbitrarily, one can set  

\[
Q = D = \nabla^g - \nabla^\eta.
\]

Then the flat transport law \(\nabla^\eta_u V + Q(u,V)=0\) becomes identical to the metric transport \(\nabla^g_u V=0\). Consequently:

* \(K_{\alpha\beta}^{\text{adj}} = K_{\alpha\beta}^{\mathsf M} \neq I\),
* The quantum channel (which uses the same transport for its internal state) acquires the same geometric phase: \(\Delta\phi^{\text{adj}} = \pi/4\).

**This alternative reproduces the joint record exactly.** The two descriptions are record‑equivalent for all finite and infinite records.

---

### 6.  Minimality of the joint record

* A **single closed two‑path loop** is the smallest graph that supports a non‑trivial holonomy (first Betti number \(b_1=1\)).
* **One transported direction** (a single marked vector) suffices to detect the holonomy; a full tetrad is not needed because the rotation axis is known from the loop geometry.
* **One phase measurement** (a single entry in the coherent‑phase table) is enough because the phase difference is a definite number predicted by the metric model. The table could be extended to multiple tidal preparations \(\kappa\) (as in OP‑09), but a single preparation already breaks the degeneracy with the fixed flat and drift alternatives.

No smaller joint record exists: a tree has no loop holonomy, and a phase measurement alone cannot distinguish metric transport from arbitrary drift.

---

### 7.  Does this identify backreaction or anything beyond kinematic compatibility?

**No.**  
The joint record \((K_{\alpha\beta}\neq I,\; \Delta\phi = \pi/4)\) is a **purely kinematic** test of the transport law. It distinguishes the metric transport law from the **fixed** flat transport law and from arbitrary channel drift. However, the adjustable‑transport alternative shows that the same records can be produced in a **flat spacetime** by adopting a non‑metric (but universal) vector‑transport law. Therefore:

* **Curvature is not forced**; the obstruction is only to the *assumption* that the flat transport law is the fixed no‑anomalous one.
* **Backreaction (quantum matter affecting geometry) is not identified**; the experiment tests transport, not the Einstein equations.
* The result is a **kinematic compatibility** statement: the records are compatible with a curved metric *or* with a flat metric plus a suitably chosen transport law. No dynamical coupling is probed.

---

\[
\boxed{
\begin{array}{c|c|c|c}
\text{Model} & K_{\alpha\beta} & \Delta\phi & \text{Reproduces joint record?} \\ \hline
\mathsf M \text{ (metric)} & \text{rotation by } \pi/2 & \pi/4 & \text{Yes} \\
\mathsf F_0 \text{ (fixed flat)} & I & 0 & \text{No} \\
\text{Fixed flat + arbitrary drift} & I & \pi/4 \text{ (by drift)} & \text{No (holonomy fails)} \\
\text{Adjustable transport} & \text{rotation by } \pi/2 & \pi/4 & \text{Yes}
\end{array}
}
\]

**Conclusion:** The smallest joint discriminator is one closed two‑path loop carrying one transported direction and one coherent phase measurement. It separates metric transport from fixed flat transport and from arbitrary channel drift, but **not** from adjustable transport. Nothing beyond kinematic compatibility—least of all backreaction—is identified.

### Receipt

- Response ID: gen-1797646255-QYhP4fQXHbpOQJGoReHR
- Finish reason: stop
- SSE done: True
- Duration: 192.6s
- Usage: {"prompt_tokens": 42661, "completion_tokens": 10813, "total_tokens": 53474, "cost": 0, "is_byok": false, "prompt_tokens_details": {"cached_tokens": 0, "cache_write_tokens": 0, "audio_tokens": 0, "video_tokens": 0}, "cost_details": {"upstream_inference_cost": 0, "upstream_inference_prompt_cost": 0, "upstream_inference_completions_cost": 0}, "completion_tokens_details": {"reasoning_tokens": 8979, "image_tokens": 0, "audio_tokens": 0}}


## Prompt 7 — Candidate Unified Framework ("TOE") Stress-Test & Missing Bridges

- Model key: `KIMI-PRO`
- Model: `moonshotai/kimi-k3.1-pro`
- Provider: `nvidia` (free)
- Request parameters: {"max_tokens": 65536, "reasoning_effort": "max", "seed": 0}
- Input chars: 72712
- Context files: ["C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\docs\\stages_2_5_audit_20261218.md", "C:\\Users\\a343o\\source\\repos\\omega_codex_1\\experiments\\012_gr_sr_gm_bell_aleph_one\\docs\\stage6_audit_20261218.md"]

### Response



**FAILED (KIMI-PRO):** 504 Server Error: Gateway Timeout for url: https://integrate.api.nvidia.com/v1/chat/completions
