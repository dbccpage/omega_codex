# Two Ships: Canonical Experimental Specification

## Correction receipt — Track D R01–R12 (2026-12-18)

- **R01 T-P-02:** free action does not imply total pointwise order (lexicographic countermodel); uniform displacement / compatible bi-order now explicit before Hölder.
- **R02 T-SR-03:** $F_{AB}$/$F_{BA}$ distinguished by domain/center; paired identity reproved, $F_{BA}\ne F_{AB}^{-1}$.
- **R03 EXP-11:** active right-handed rotation matrices supplied and compositions verified exactly.
- **R04 T-P-05:** $D_{ii}=0$, symmetry, units explicit; table reconstruction, PSD Gram, indefinite realization, minimal dimension separated.
- **R05:** stationary $(R_{ij},S_{ij},W_{ij})$ separated from affine-frame/tube $(\alpha_v,\beta_v,\omega_e)$; nonzero round-trip delay vs identity affine holonomy distinguished.
- **R06 EPS:** null compatibility alone does not pin Weyl $A$; non-null projective data do; log length transport fenced to non-null vectors; local closedness vs global exactness preserved.
- **R07/R11:** finite-test rule separates universal certification, model-class exclusion (e.g. CHSH), and individual obstruction certificates (e.g. determinant/rank); a margin is an obstruction value, not by itself robustness or a universal license: robustness requires a certified bound on the margin's variation under admissible perturbations, compared with the error budget (see the $\operatorname{diag}(N,1/N)$ counterexample in the finite-test rule). EXP-11 consolidated to one canonical record-level statement (scalar / directional / oriented-frame; two angular coordinates locally suffice; no unsupported minimality).
- **R08 CM-P-03 / T-P-06 restored:** zero individual Schur residuals, joint residual $[[0,1],[1,0]]$ (det $-1$, spectrum $\{-1,1\}$), signature gains $(0,0)/(0,0)/(1,1)$; minimal Euclidean dimension $=\operatorname{rank}B$ (PSD) and minimal indefinite signature $(p,q)$, dimension $p+q$, for inertia $(p,q,r)$. PSD companion: a PSD residual with $R_{ii}=0$ forces $R_{ij}=0$ for all $j$, so CM-P-03 is separate admissibility without joint Euclidean admissibility, not two redundant vectors inside an already valid Euclidean Gram realization.
- **R09 EPS III.7/III.8 restored:** Weyl connection and $(g,A)$ gauge displays, $dA=0$ local vs global exactness, period obstruction $[A]\in H^1_{\mathrm{dR}}(M)$, T-GR-05; null vectors have no intrinsic length and affine parametrization needs a normalization/reference. Placeholder displays removed.
- **R10 OP-01:** affine frames/tube widths renamed throughout to $(\alpha_v,\beta_v,\omega_e)$; $(R_{ij},S_{ij},W_{ij})$ reserved pair-indexed stationary; invertible affine ($\alpha_v\ne0$) vs positive-slope clock ($\alpha_v>0$); no editorial reinterpretation or line-number references; OP-06 open.
- **R12:** reproducible exact checker committed at `code/check_track_d_exact.py` (Fraction-only, fail-closed); executed, see receipt in final report. Lean declarations are supplied in `fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean` (joint Schur scalar obstruction `joint_schur_residual_zero_diag_obstruction`, CM-P-03 witness `cm_p_03_joint_schur_residual`, PSD companion `psd_zero_diag_forces_zero_cross`), compiled against its import closure with the pinned Lean v4.33.0 core-only toolchain per receipts (42 public theorems, axiom audit captured); no aggregate Aleph build is claimed.
- **Recalculated exactly (Python Fractions/SymPy, executed):** hidden null cross-residual det $=-1$, scalar inertial feasibility, flat second-difference $-3$, Bell negativity $1/2,1/4,1/10$, rational affine/Farkas certificates. The Python recalculation does not itself verify the Lean declarations; their status is as stated in R12.
- AuthorityEffect: None. GenesisEffect: None.


## 1. Purpose and evidential conventions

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
|---:|---:|---:|---|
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
|---:|---:|---:|---:|
| 1 | 0 | 4 | 4 |
| 2 | 2 | 6 | 4 |
| 3 | 4 | 8 | 4 |
| 4 | 6 | 10 | 4 |

Nonstationary table:

| $n$ | Emission $a_n$ | Return $a'_n$ | Delay $a'_n-a_n$ |
|---:|---:|---:|---:|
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

**Admitted assumptions.** A stated simultaneity/comparison protocol for $q$, common fixed calibration, and linear response only as an explicitly assumed model class: finite sums and scalings can test compatibility with linearity on the tested preparations, but no finite set of such passes proves universal linearity. Within the assumed linear class, three preparations determine a linear vector response only if their direction vectors have rank $3$ (are linearly independent); within the assumed symmetric-quadratic class, six scalar evaluations determine a general symmetric quadratic response (a $6$-dimensional space) only if their evaluation functionals have rank $6$. These rank conditions determine a member of the assumed model class only; mere counts of preparations do not suffice, and neither rank condition certifies that the underlying response is linear or quadratic outside the tested record.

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

**Participants and operations.** Ships undergo ordered noncollinear
preparations while camera and internal directional records are retained.

**Stipulated observations and local records [M].** Two $90^\circ$ rotations
about $x$ and $y$ act on $n_0=e_z$. Convention: active rotations,
right-hand rule, column vectors, composition right-to-left ($P_yP_x$
applies $P_x$ first):

$$
P_x=\begin{pmatrix}1&0&0\\0&0&-1\\0&1&0\end{pmatrix},\qquad
P_y=\begin{pmatrix}0&0&1\\0&1&0\\-1&0&0\end{pmatrix},
$$

both orthogonal with determinant $+1$. Then $P_xe_z=-e_y$, $P_ye_z=e_x$, and

$$
P_yP_xn_0=-e_y,\qquad P_xP_yn_0=e_x,
$$

with $P_yP_x\ne P_xP_y$ as matrices. With camera reference $c=e_z$, both
scalar projections $c\cdot n$ vanish: the scalar record collides on two
different directions. (Under the opposite, passive sign convention the
two outcomes are $+e_y$ and $-e_x$; the collision $c\cdot n=0$ is
convention-independent, the signed outcomes are not.)

**Shared or exchanged records.** Ordered preparation labels, the
directional or attitude records below, camera pose, and resulting
internal directions.

**Experimental demand.** Determine which record level retains the
order-dependent distinction. The levels are different demands, and no
minimality over record types, encodings, or instruments is claimed:

- **Scalar record:** one projection such as $c\cdot n$. It collides on
  the two outcomes above ($0$ versus $0$). One further scalar, e.g.
  $e_x\cdot n$ ($0$ versus $1$), separates these two named outcomes;
  separating a named pair is not representing an arbitrary direction.
- **Directional record:** a unit direction $n$ (a point of $S^2$).
  Locally, two angular coordinates suffice, in a chart that excludes
  its coordinate singularities (e.g. spherical angles away from the
  poles); no single global angular chart and no minimality claim over
  all encodings is asserted. A direction forgets roll about $n$.
- **Oriented-frame record:** an attitude frame (ordered orthonormal
  triad, equivalently a rotation matrix). Transporting a laboratory
  needs this level, because the roll about any one direction is part
  of the transported state.

**Information deliberately forgotten.** At the scalar level: direction
and preparation order beyond the retained projection. At the
directional level: roll about the retained direction. At every level
here: any boost/Wigner content not supplied by the preparations.

**Information unavailable.** A physical Wigner rotation or Thomas
precession from matrix noncommutation alone, without boost
compositions and an attitude observation. These are rotations, not
boosts.

**Admitted assumptions.** The stipulated rotation model and the
convention above, for arithmetic; a declared angular chart wherever
two angular coordinates are used for a direction.

**Alternative explanations.** Camera movement, hull rotation,
coordinate-map noncommutation, or an actual measured attitude
transport.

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
|---|---|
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

> **Finite-test rule.** A finite test is a triple (finite record $r$,
> model class $\mathcal M$, protocol/calibration assumptions $\mathcal P$).
> *Pass* means: some $m\in\mathcal M$ extends $r$ under $\mathcal P$
> (realizability). *Fail* means: no such $m$ exists. Three different
> conclusions must not be conflated:
>
> 1. **Universal certification.** A pass licenses a universal
>    conclusion only when a stated reduction theorem turns the
>    universal into a finite certificate: an exhaustive finite domain
>    (e.g. the 16 Bell assignments; fundamental cycles of a finite
>    graph) or a degree/rank bound whose hypotheses are themselves
>    assumed or certified (3 points determine a quadratic; rank-4
>    conic; 3 independent directions for a linear response **after**
>    linearity is assumed; 6 rank-$6$ functionals for a symmetric
>    quadratic **after** that class is assumed). Finite compatibility
>    with linearity is never universal linearity: the rank conditions
>    determine a member of the assumed model class only. The certificate then
>    covers exactly the domain and hypotheses of that reduction, no
>    more.
> 2. **Model-class exclusion.** A fail falsifies the conjunction
>    $\mathcal M\wedge\mathcal P$ as applied to $r$ — not any one
>    conjunct in isolation (hidden forces, drift, pairing, channel,
>    and calibration alternatives remain, cf. T-GR-02). CHSH is the
>    standing example: an exact $S>2$ excludes the positive-global-
>    joint / local-assignment class under the stated protocol
>    assumptions; it does not by itself certify a universal quantum
>    law, identify which conjunct failed, or exclude classes outside
>    $\mathcal M$.
> 3. **Individual obstruction certificates.** A computed invariant of
>    this record — a nonzero determinant or a rank deficiency of this
>    finite matrix, a nonidentity cycle holonomy, a Farkas residual —
>    certifies the stated property of this instance (full rank /
>    degeneracy of this presentation; non-extendability of this
>    record in $\mathcal M$). Its scope is the instance and the model
>    class named in the certificate.
>
> An exact obstruction **margin** (CHSH excess, $|\det|$, second
> difference, holonomy deviation, Farkas residual) is an obstruction
> value at this record, not by itself a robustness certificate. A
> nonzero determinant or margin does not establish robustness without
> a certified bound on how much that value can vary under the
> admissible perturbations, compared with the record's error budget:
> robustness is the comparison of the margin against that certified
> variation bound, not the margin's size alone. Exact counterexample:
> for every positive integer $N$, $\operatorname{diag}(N,1/N)$ has
> determinant $1$, yet subtracting $1/N$ from the bottom-right entry
> gives the singular $\operatorname{diag}(N,0)$; the perturbation has
> size $1/N\to0$, so the distance to singularity tends to $0$ while
> the determinant margin stays $1$. Margin size is also not a
> universal license: however large, it does not upgrade a model-class
> exclusion or an individual obstruction into universal certification.
> Checker correspondence: the exact checker verifies the
> $\operatorname{diag}(N,1/N)$ instances $N\in\{2,10,100,1000\}$
> (determinant $1$, singularizing perturbation) and the PSD-boundary
> instances; the general robustness claim for all $N$ and all
> admissible perturbations rests on the displayed exact argument,
> not on checker verification.
> All displayed equalities are noiseless/stipulated [S] or
> model-generated [M]; at finite resolution every "$=$" becomes
> interval feasibility. Continuum universals (Hölder, Alexandrov, EPS,
> Minkowski reconstruction, Lovelock, GNS) quantify over rich infinite
> families and are imported or conditional; finite records neither
> prove nor refute them, they only test specified instances.
> "Complete", "minimal", "unique", and "iff" are always relative to
> the named model class, record types, and admissible operations
> (T-P-07).

This document combines and audits the mathematical content of the four historical records. It is organized by dependency, not by the order of discovery.

Classifications:

- **PROVED:** a complete argument is given here.
- **CHECKED:** a finite calculation or explicit example is verified here.
- **CONDITIONAL:** the conclusion holds under stated assumptions.
- **ASSUMED:** an admitted operational or mathematical premise.
- **CONJECTURE:** a precise unresolved proposition.
- **REFUTED:** a counterexample defeats the stated claim.
- **NOT DERIVED:** the desired conclusion has not been obtained.

Machine-checked scope is limited to the Lean declarations named in R12, supplied in `fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean` and compiled against its import closure with the pinned Lean v4.33.0 core-only toolchain per receipts (aggregate Aleph build not claimed); they formalize the scalar joint-Schur obstruction, the CM-P-03 entries, and the PSD companion, not the general Schur/Sylvester/signature theory. Elsewhere `CHECKED` refers only to arithmetic or finite enumeration displayed here.

**Paper/checker correspondence** (`code/check_track_d_exact.py`, Fraction-only,
346 exact checks + 245 mutation/negative controls, executed normally and with `python3 -O`, both exit 0). The
checker verifies displayed rational instances, never the general or continuum
theorem named beside them:

| Checker section | Paper IDs | Scope actually checked |
|---|---|---|
| hidden null cross-residual; Schur signs | CM-P-03; T-P-05/T-P-06 (instance) | $B_A=\operatorname{diag}(9,16)$, residuals $0,0$, joint block $[[0,1],[1,0]]$, dets; $\rho=1,0,-1$ signs |
| Gram reference congruence | T-P-05 (instances) | two squared tables, $M^TB^{(0)}M=B^{(1)}$, recovered squares, Heron sign cases $(3,4,5),(1,2,3),(1,1,3),(0,4,4)$ |
| EXP-11 rotations | EXP-11 | $P_x,P_y$ orthogonal, det $+1$, both compositions, scalar collision/separation |
| reciprocal vs inverse signal maps | T-SR-03; II.2/EXP-10 (partial) | $v=3/5,b=3$: paired identity $36/25$, $F_{BA}(0)\ne F_{AB}^{-1}(0)$, relay vs inverse; $k=2,4$, $\beta_{AC}=15/17$ |
| Bell negativity | T-Q-02; T-Q-01/EXP-12 (partial) | 16 assignments, $S=\pm2$; $\eta=1,3/4,3/5$ signed tables, marginals, $N=1/2,1/4,1/10$ |
| affine/Farkas certificates | OP-01 Examples A--D only | displayed frames, widths, holonomies, Farkas vector; not OP-01's general theorem or algorithm |
| margin/PSD boundary | finite-test rule; CM-P-03 PSD companion (instances) | $\operatorname{diag}(N,1/N)$ det $1$ + singularizing perturbation, $N\in\{2,10,100,1000\}$; $[[0,1],[1,0]]$ indefinite witnesses; $[[0,c],[c,1]]$ non-PSD witnesses |
| mutation controls; source scan | no paper ID | mutated claims detected; no floats/`assert`/stray imports in checker |

**Uncovered by the checker:** the general (all-$N$, all-perturbations) robustness claim above — only the displayed instances are checked; EXP-01--09, EXP-13--16 (EXP-10/EXP-12 only as
above); T-P-01--04, T-P-07, CM-P-01, CM-P-02; T-SR-01, T-SR-02, T-SR-04,
T-SR-05, CM-SR-01; T-GR-01--06 (incl. EPS/Weyl); T-Q-03--05, CM-Q-01;
T-C-01; T-J-01; OP-02--OP-05 and the open OP-06--OP-10 targets. Their status
rests on the proofs, imports, or fences in the text, not on exact checking.

### Unified notation

- $T_i$: ordered local mark set on ship $i$.
- $\sigma_{i,X}$: repetition map for process $X$ on ship $i$.
- $F_{ij}:T_i\to T_j$: directed physical signal map, with $i$ the emitter and $j$ the receiver. $F_{ji}$ is a different physical experiment, not generally $F_{ij}^{-1}$.
- $K_{ij}=F'_{ij}$ where differentiable; $\bar K_{ij}$ is a finite interval ratio; $\rho_{ij}=1/K_{ij}$ is the received-to-emitted frequency ratio.
- $\mathcal E_i=F_{ji}\circ F_{ij}$: immediate-relay round-trip map.
- $L(m)$: scalar round-trip delay at radar midpoint $m$, where that convention is admitted.
- $R_{ij},S_{ij},W_{ij}$: multiplicative, symmetric, and antisymmetric stationary comparison readouts, pair-indexed only. They are not affine-frame coefficients or tube widths.
- $A_v(t)=\alpha_vt+\beta_v$, $\omega_e\ge0$: affine frame and edge tube width in OP-01, disjoint from $(R_{ij},S_{ij},W_{ij})$. Invertible affine means $\alpha_v\ne0$; the positive-slope (orientation-preserving clock) class is $\alpha_v>0$.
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

1. **Uniform displacement / no crossing:** every $g\in G$ is either the
   identity, or $g(x)>x$ for **every** $x$, or $g(x)<x$ for **every** $x$.
   In particular, if $h(x)=x$ for one $x$, then $h=\mathrm{id}$ (free action).
   Free action alone does not imply uniform displacement: on
   $\{0,1\}\times\mathbb Z$ ordered lexicographically,
   $g(0,n)=(0,n+1)$, $g(1,n)=(1,n-1)$ is a fixed-point-free
   order-automorphism that is neither $\ge\mathrm{id}$ nor
   $\le\mathrm{id}$ pointwise. Uniform displacement is therefore an
   admitted demand, not a consequence of no-crossing.
2. **Archimedean bound:** for all $g,h>e$ (see below) there is an integer
   $n\ge1$ with $g^n>h$.

Order $g\ge h$ when $g(x)\ge h(x)$ for every $x$, and write $g>e$ when
$g(x)>x$ for every $x$. By (1) this order is total: for $g\ne e$, either
$g>e$ or $g^{-1}>e$. It is a bi-order: the positive cone
$\{g:g>e\}$ is closed under multiplication, since $g,h>e$ gives
$gh(x)=g(h(x))>h(x)>x$; and it is normal, since for any $f\in G$ and
$y=f(x)$, $fgf^{-1}(y)=f(g(x))>f(x)=y$ when $g>e$. Hence left and right
multiplication preserve the order. These demands make $G$ an Archimedean
bi-ordered group. Hölder's theorem (admitted here, not reproved) then gives
an order-preserving group embedding

$$
c:G\hookrightarrow(\mathbb R,+),
$$

unique up to multiplication by a positive constant; fixing a positive unit
$u>e$ and requiring $c(u)=1$ makes it unique. (If $G$ is trivial there is no
positive unit and $c=0$.) Commutation of $G$ follows from the embedding; it
need not be postulated separately, and it is not available before the
Archimedean and uniform-displacement demands are imposed.

On an orbit, coordinates may be defined by $h(x_0)\mapsto c(h)$; this is
well-defined because $h_1(x_0)=h_2(x_0)$ forces $h_2^{-1}h_1$ to fix $x_0$,
hence to be the identity by (1). For $g,h>e$ the ratio is recovered by the
iteration cut

$$
\frac{c(g)}{c(h)}
=
\sup\left\{\frac pq : p\in\mathbb Z,\ q\ge1,\ h^p(x)\le g^q(x)\right\},
$$

for any (equivalently every) $x$: by uniform displacement,
$h^p(x)\le g^q(x)$ at one $x$ iff $h^p\le g^q$ in the group order, iff
$p\,c(h)\le q\,c(g)$.

**CM-P-01 — Non-Archimedean comparison group. [CHECKED]**

On $\mathbb Z^2$ ordered lexicographically, take

$$
\sigma(m,n)=(m,n+1),\qquad P(m,n)=(m+1,n).
$$

Both maps satisfy uniform displacement ($\sigma(m,n)>(m,n)$ and
$P(m,n)>(m,n)$ for every $(m,n)$), they commute, and
$\sigma^aP^b(m,n)=(m+b,n+a)$ fixes a point only if $a=b=0$, so the action is
free and the group is bi-ordered by the lexicographic order. But for every
finite $k\ge0$ and every $(m,n)$,

$$
\sigma^k(m,n)=(m,n+k)<(m+1,n)=P(m,n),
$$

because the first coordinate decides the lexicographic comparison regardless
of $k$; equivalently $P\sigma^{-k}$ has displacement $(1,-k)>_{\mathrm{lex}}0$.
So no iterate of $\sigma$ exceeds $P$: the Archimedean demand fails, and it
is the only demand that fails. Consequently there is no order-preserving
group embedding $c:G\hookrightarrow(\mathbb R,+)$ at all: such a $c$ would
need $c(\sigma)>0$ and $k\,c(\sigma)=c(\sigma^k)<c(P)$ for every $k$,
contradicting the Archimedean property of $\mathbb R$ (normalizing
$c(\sigma)=1$ is only the special case $k<c(P)$ for all $k$). A
two-component lexicographic representation is exact; forgetting a component
destroys witnessed order.

**Boundary.** Finite observations give only rational brackets and bounded
no-crossing tests; uniform displacement and the Archimedean bound are
demands on all of $G$ and all of $T$, not finite observations. Dense-orbit
and completeness conditions are separate: the image $c(G)$ may be
$\mathbb Z$, $\mathbb Q$, or a dense proper subgroup of $\mathbb R$, so no
continuum of marks is derived. Scalar arithmetic up to one unit choice is
therefore a lift, not an observation of the continuum.

**Hypothesis audit (T-P-02).** Hölder is invoked only after (i) $G$ is a
*group* of order-preserving bijections (a mere repetition semigroup has no
inverses, positive cone, or bi-order to embed), (ii) uniform displacement,
which is what makes the pointwise order total and conjugation-invariant
(a compatible bi-order; free action alone does not, per the countermodel
above), and (iii) the Archimedean bound quantified over *all* positive
pairs $g,h>e$ (CM-P-01 shows it is independent of (i)--(ii)). Dropping any
one voids the embedding conclusion; finite brackets certify none of them.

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

**Calibration boundary.** Under independent affine rescalings $\phi_i(x)=\alpha_i x+\beta_i$ (invertible: $\alpha_i\ne0$; orientation-preserving clock rescaling: $\alpha_i>0$), $S,\Omega$ and quadratic readouts survive up to scale, but $R_{ij}$ can be erased. Common calibration is therefore an independent experimental ingredient, not a consequence of composition.

## I.6 Quadratic reconstruction from symmetric records

**T-P-05 — Exact bilinear lift. [PROVED as algebra, under the stated
assumptions]**

**Assumptions.** A finite index set $I$ of ships; comparisons $D_{ij}$ in
**common calibrated units** (a common unit is an experimental input, cf.
I.3 — independent per-ship rescalings are not covered), exact (noiseless),
with

$$
D_{ij}=D_{ji}\ge0,\qquad D_{ii}=0.
$$

No triangle inequality is assumed; $D_{ij}$ are comparisons, not yet
distances. Choose a reference $o\in I$ and define $B^{(o)}$, indexed by
$I\setminus\{o\}$, by

$$
B^{(o)}_{ij}
=
\frac{D_{oi}^2+D_{oj}^2-D_{ij}^2}{2}.
$$

Since $D_{ii}=0$, $B^{(o)}_{ii}=D_{oi}^2$, and the exact inverse is

$$
D_{ij}^2=B_{ii}+B_{jj}-2B_{ij}\qquad(i,j\ne o),
$$

with $D_{ij}$ recovered as the nonnegative square root. Changing
reference changes $B$ by an explicit congruence and leaves every recovered
$D_{ij}$ unchanged: the difference vectors relative to $o'$ are
$x_o-x_{o'}=-(x_{o'}-x_o)$ and $x_i-x_{o'}=(x_i-x_o)-(x_{o'}-x_o)$ for
$i\ne o,o'$, i.e. $B^{(o')}=M^{T}B^{(o)}M$ where, after ordering $o'$
first among the old indices and $o$ first among the new, $M$ has first
column $-e_{o'}$ and remaining columns $e_i-e_{o'}$, so $\det M=\pm1$.
Hence determinant and signature (Sylvester) are reference-invariant;
$B$ itself is not. Under a common rescaling $D\mapsto\lambda D$,
$\lambda>0$, $B\mapsto\lambda^2B$; the sign of $\det B$ is common-unit
invariant, its magnitude is not.

A **sum-of-squares (Euclidean) realization** is points $x_i$ in some
$\mathbb R^p$ with $D_{ij}=\lVert x_i-x_j\rVert$; this exists iff
$B^{(o)}$ is positive semidefinite (Gram matrix of the $x_i-x_o$;
conversely factor $B=V^TV$ and set $x_o=0$, $x_i$ the columns of $V$).
Signature $(p,q)$ of $B$ likewise gives a realization in
$\mathbb R^{p,q}$ with the difference-of-squares form, where the
recovered quantities are squared indefinite norms, not a metric.

**Minimal dimension.** If $B$ is positive semidefinite, the minimal
Euclidean dimension of a sum-of-squares realization is exactly
$\operatorname{rank}B$: factoring $B=V^{T}V$ with $V$ of size
$\operatorname{rank}B\times(|I|-1)$ (columns the $x_i-x_o$, $x_o=0$)
realizes $B$ in $\mathbb R^{\operatorname{rank}B}$, and any Euclidean
realization has Gram matrix $B$ of rank at most its ambient dimension,
so no smaller dimension suffices. Indefinitely, if symmetric $B$ has
inertia $(p,q,r)$ ($p$ positive, $q$ negative, $r$ zero eigenvalues),
Sylvester's law gives a realization in $\mathbb R^{p,q}$ of dimension
$p+q$, and this signature is componentwise minimal: any realization
$B=V^{T}J_{p',q'}V$ in a nondegenerate signature $(p',q')$ forces
$p\le p'$ and $q\le q'$ (a $p$-dimensional $B$-positive subspace maps
injectively into a $J_{p',q'}$-positive subspace, and likewise for
$q$), hence $p'+q'\ge p+q$. The nullity $r$ contributes no ambient
component.

For three ships, with $a=D_{12}$, $b=D_{13}$, $c=D_{23}$ (no distinctness
or positivity needed beyond $a,b,c\ge0$),

$$
4\det B^{(1)}
=
(a+b+c)(a+b-c)(a+c-b)(b+c-a).
$$

At most one of the last three factors can be negative when $a,b,c\ge0$
(two would add to a contradiction), so exactly one case holds:

- $\det B>0$ iff all three strict triangle inequalities hold. Then the
  diagonal entries $a^2,b^2$ are positive (a zero diagonal would give
  $\det B\le0$), so $B$ is positive definite of rank 2: a Euclidean
  realization exists and needs two components; one component would force
  $\det B=0$.
- $\det B=0$ iff an additive degeneracy holds: one comparison equals the
  sum of the other two (including coincident cases such as
  $(0,4,4)$). Then $B$ is positive semidefinite of rank $\le1$:
  collinear Euclidean realization.
- $\det B<0$ iff the largest comparison exceeds the sum of the other
  two. Then $B$ has signature $(1,1)$: no Euclidean realization in any
  dimension, and a difference-of-squares realization in
  $\mathbb R^{1,1}$ exists.

**Hypothesis audit (T-P-05).** Symmetry $D_{ij}=D_{ji}$ and zero diagonal
$D_{ii}=0$ are load-bearing, not cosmetic: the formula reads only the
squares $D_{ij}^2$, so any sign or antisymmetric part of a raw comparison
table is discarded before $B$ is formed, and $D_{ii}\ne0$ would break both
$B_{ii}=D_{oi}^2$ and the inverse display. If the record is already squared
comparisons $Q_{ij}=D_{ij}^2\ge0$, they must be substituted as $Q$, not
squared again. Inertia $(p,q,r)$ is over $\mathbb R$ and is a congruence
invariant (Sylvester), not a similarity invariant: reference change and
common rescaling preserve $(p,q,r)$ and $\operatorname{sgn}\det B$, not
eigenvalues or $|\det B|$.

The determinant alone is lossy: it does not recover scale or
configuration. The signature is a property of this flat quadratic
representation, not a physical spacetime signature or curvature
certificate.

### Incremental admission and degeneracy

**Joint Schur residual (classical).** Let $B_A$ be a nonsingular symmetric
retained table, $C$ a symmetric $k\times k$ deferred block, and $U$ the
cross-block, so the extended table and its joint Schur residual are

$$
M=\begin{pmatrix}B_A&U\\U^T&C\end{pmatrix},
\qquad
S=C-U^TB_A^{-1}U\quad(S^T=S).
$$

Block congruence with
$P=\begin{pmatrix}I&-B_A^{-1}U\\0&I\end{pmatrix}$ ($\det P=1$) gives
$P^TMP=\operatorname{diag}(B_A,S)$. Hence, writing
$\operatorname{In}(\cdot)=(p,q,r)$ for inertia (positive, negative, zero
eigenvalue counts), Sylvester's law gives inertia additivity

$$
\operatorname{In}(M)=\operatorname{In}(B_A)+\operatorname{In}(S)
\ \text{componentwise},\qquad
\det M=\det B_A\cdot\det S,\qquad
\operatorname{rank}M=\operatorname{rank}B_A+\operatorname{rank}S.
$$

This is the classical Schur-complement/Sylvester theory; no novelty is
claimed for the algebra, only for its use as an admission test on these
records. Nonsingularity of $B_A$ is essential as stated: for singular
$B_A$ a pseudoinverse residual needs separate range/compatibility
conditions and is not asserted here. The one-ship case $k=1$ is
$\rho_k=B_{kk}-u_k^TB_A^{-1}u_k$, whose sign is the signature gain
(positive component if $\rho_k>0$, singular extension if $\rho_k=0$,
negative component if $\rho_k<0$); e.g. $B_A=\operatorname{diag}(9,16)$,
$u=(9,16)^T$ gives $u^TB_A^{-1}u=25$, so $B_{kk}=25,26,24$ give
$\rho_k=0,1,-1$.

For two deferred ships the residual can be purely off-diagonal,
$S=\begin{pmatrix}0&r\\r&0\end{pmatrix}$ with cross-residual $r$. Then
$\det S=-r^2$; if $r\ne0$ the spectrum is $\{r,-r\}$ and
$\operatorname{In}(S)=(1,1,0)$ (quadratic form $2rxy$ takes both signs),
while $r=0$ gives $S=0$, $\operatorname{In}(S)=(0,0,2)$. In particular
zero individual residuals $\rho_4=\rho_5=0$ do **not** imply $S=0$, positive
semidefiniteness, or joint redundancy: the cross-residual, invisible to
either diagonal test, decides the joint gain (CM-P-03, the case $r=1$).

**CM-P-03 — Hidden null obstruction. [CHECKED]**

Use the base $(D_{12},D_{13},D_{23})=(3,4,5)$ with reference $o=1$, so
the retained table on ships $2,3$ is
$B_A=\operatorname{diag}(9,16)$, of signature $(2,0)$. Ships $4$ and $5$
have

$$
(D_{14}^2,D_{24}^2,D_{34}^2)=(25,16,9),\qquad
(D_{15}^2,D_{25}^2,D_{35}^2)=(25,16,73).
$$

Hence $B_{44}=B_{55}=25$ and the cross-vectors against $B_A$ are
$u_4=(9,16)^T$ and $u_5=(9,-16)^T$ (e.g.
$B_{34}=(D_{13}^2+D_{14}^2-D_{34}^2)/2=(16+25-9)/2=16$ and
$B_{35}=(16+25-73)/2=-16$). Each ship separately has zero diagonal
Schur residual:

$$
\rho_4=25-u_4^TB_A^{-1}u_4=25-\left(\frac{81}{9}+\frac{256}{16}\right)=0,
\qquad
\rho_5=25-u_5^TB_A^{-1}u_5=25-\left(\frac{81}{9}+\frac{256}{16}\right)=0.
$$

Jointly they are not redundant. The recorded $D_{45}^2=62$ gives
$B_{45}=(D_{14}^2+D_{15}^2-D_{45}^2)/2=(25+25-62)/2=-6$, whereas joint
redundancy against $B_A$ would predict
$u_4^TB_A^{-1}u_5=81/9-256/16=-7$ (equivalently $D_{45}^2=64$). The
cross-residual is therefore $\delta_{45}=B_{45}-u_4^TB_A^{-1}u_5=1$,
and the joint Schur residual block for ships $\{4,5\}$ against $B_A$ is

$$
S=\begin{pmatrix}\rho_4&\delta_{45}\\\delta_{45}&\rho_5\end{pmatrix}
=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\qquad \det S=-1,\qquad \operatorname{spec}S=\{-1,1\}.
$$

By Schur-complement congruence the full table is congruent to
$\operatorname{diag}(B_A,S)$, so signature gains over the retained
$(2,0)$ add exactly as follows:

| Admission | Schur residual block | det / spectrum | Signature gain | Total signature |
|---|---|---|---|---|
| ship $4$ alone | $[0]$ | $0$ / $\{0\}$ | $(0,0)$ | $(2,0)$ |
| ship $5$ alone | $[0]$ | $0$ / $\{0\}$ | $(0,0)$ | $(2,0)$ |
| ships $4,5$ jointly | $\begin{pmatrix}0&1\\1&0\end{pmatrix}$ | $-1$ / $\{-1,1\}$ | $(1,1)$ | $(3,1)$ |

Separate admissibility does not imply joint admissibility: each deferred
ship is separately admissible against the retained table (zero residual,
singular extension, no new component), yet the pair jointly requires
two further components, one positive and one negative in the indefinite
presentation. The obstruction is hidden in the cross-residual
$\delta_{45}$, which no diagonal residual sees.

**PSD companion / qualification.** For a positive semidefinite residual
$R$, $R_{ii}=0$ forces $R_{ij}=0$ for every $j$, since the $2\times2$
principal minor gives $|R_{ij}|^2\le R_{ii}R_{jj}=0$ (Lean companion:
`psd_zero_diag_forces_zero_cross` in
`fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean`). CM-P-03 therefore does
**not** exhibit two individually redundant vectors inside an already
valid Euclidean Gram realization: its joint residual
$[[0,1],[1,0]]$ is indefinite, not positive semidefinite. What it
exhibits is two individually admissible extensions that are not jointly
realizable in the stipulated Euclidean model. In general, zero
individual residuals with a nonzero cross-residual $\delta$ give joint
determinant $-\delta^2<0$, so the joint residual is indefinite and
there is no joint Euclidean (PSD Gram) realization, however admissible
each extension is separately.

**T-P-06 — Signature boundary. [CONDITIONAL]**

Degeneracy-safe elimination must retain deferred configurations and
cross-residuals. A zero diagonal residual alone does not certify
permanent redundancy (CM-P-03: gains $(0,0)$ and $(0,0)$ separately,
$(1,1)$ jointly). The final quadratic signature $(p,q)$ is independent
of reference and admission order by Sylvester's law; the deferred set
itself can be order-dependent. By the minimal-dimension statement in
T-P-05, $(p,q)$ is also the minimal indefinite signature and $p+q$ the
minimal ambient dimension (in the PSD case $q=0$ and $p=\operatorname{rank}B$).
$(p,q)$ is a property of the flat quadratic representation, not a
physical spacetime signature or curvature certificate.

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

Three noiseless samples **at distinct abscissae** determine $A,B,C$:
a polynomial of degree $\le2$ is fixed by its values at $3$ distinct points
(in general degree $\le d$ needs $d+1$ distinct nodes; repeated nodes add
no rank). The degree bound itself comes from the flat inertial model, not
from the samples---any three points fit some quadratic, so three samples
cannot certify quadraticity. Additional samples at distinct nodes must have
zero third divided differences; finitely many such passes test the model
but do not prove $Q$ is quadratic between or beyond the nodes. Realizability by this $L$-record requires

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

For a centered transverse trajectory, write the two directed maps with
their centers explicit. Let $t_*$ be the closest-approach time on $A$'s
clock, $c_2$ the corresponding center reading on $B$'s clock,
$\gamma=(1-v^2)^{-1/2}$, $c=1$. Then

$$
F_{AB}(e)=c_2+\gamma(e-t_*)+\sqrt{(\gamma^2-1)(e-t_*)^2+b^2},
$$

$$
F_{BA}(\tau)=t_*+\gamma(\tau-c_2)+\sqrt{(\gamma^2-1)(\tau-c_2)^2+b^2},
$$

where $e$ is an $A$-clock emission reading, $F_{AB}(e)$ the $B$-clock
reception reading, and conversely for $F_{BA}$. The unshifted formula
$F(e)=\gamma e+\sqrt{\gamma^2v^2e^2+b^2}$ is the special case
$t_*=c_2=0$ only; it must not be combined with a nonzero $t_*$.
$F_{BA}\ne F_{AB}^{-1}$ in general: in centered gauge
$F_{AB}^{-1}(y)=\gamma y-\sqrt{(\gamma^2-1)y^2+b^2}$ while
$F_{BA}(y)=\gamma y+\sqrt{(\gamma^2-1)y^2+b^2}$, so at $y=0$ they give
$-b$ and $+b$ respectively. The immediate-relay round trip is
$F_{BA}\circ F_{AB}$, not $F_{AB}^{-1}\circ F_{AB}$.

**Domain/inverse/exchange audit.** $F_{AB}$ maps $A$-clock emission readings
$e$ to $B$-clock reception readings; $F_{BA}$ maps $B$-clock emissions
$\tau$ to $A$-clock receptions. In centered coordinates the two formulas
have the same functional form, but their arguments live on different clocks
and their centers $(t_*,c_2)$ are exchanged; identifying the formulas as one
function of one variable is exactly the error above. $F_{AB}^{-1}$ is a
third map, $B$-readings $\to$ the $A$-emission that produced them (the
minus branch), not a reciprocal experiment. Exchanging the ship labels
$A\leftrightarrow B$ swaps $F_{AB}\leftrightarrow F_{BA}$,
$t_*\leftrightarrow c_2$, and the $A$-initiated/$B$-initiated round trips;
it does not turn either directed map into the other's inverse. Both maps
are defined on all of $\mathbb R$ in this model ($b>0$); $b=0$ is the
excluded kink case below.

**T-SR-03 — Correctly paired identity. [PROVED within the centered model]**

Assume $b>0$ and $0\le v<1$, $c=1$. Let $L(m)$ be the $A$-initiated
round-trip delay at radar midpoint $m$ on $A$'s clock (not the
simultaneous separation also denoted $L$ in OP-02, which is half this
quantity):

$$
L(m)=2\sqrt{b^2+v^2(m-t_*)^2}.
$$

Then $L(t_*)=2b$ and

$$
L'(m)=\frac{2v^2(m-t_*)}{\sqrt{b^2+v^2(m-t_*)^2}},\qquad
L''(t_*)=\frac{2v^2}{b},\qquad\text{so}\qquad L(t_*)L''(t_*)=4v^2.
$$

The emission paired with the midpoint $m=t_*$ is $e_*=t_*-b$ on $A$'s
clock, received at $F_{AB}(e_*)=c_2$ on $B$'s clock. Differentiating,

$$
F_{AB}'(e)=\gamma+
\frac{(\gamma^2-1)(e-t_*)}{\sqrt{(\gamma^2-1)(e-t_*)^2+b^2}},
$$

and at $e=e_*$, using
$\sqrt{(\gamma^2-1)b^2+b^2}=\gamma b$ (here $b>0$ is used),

$$
F_{AB}'(e_*)=\gamma-\frac{\gamma^2-1}{\gamma}=\frac1\gamma.
$$

Therefore

$$
L(t_*)\,L''(t_*)=4v^2=4\left(1-\frac1{\gamma^2}\right)
=4\left(1-F_{AB}'(e_*)^2\right).
$$

The reciprocal statement holds with the clocks exchanged: for the
$B$-initiated round trip with midpoint $c_2$ on $B$'s clock, the paired
emission is $\tau_*=c_2-b$, received at $F_{BA}(\tau_*)=t_*$, and
$F_{BA}'(\tau_*)=1/\gamma$ by the same calculation, giving the same
identity. Each derivative must be evaluated at the paired emission **on
the emitter's own clock**; the two paired emissions $e_*$ and $\tau_*$
are different events in different experiments.

Evaluating at the midpoint instead is incorrect: in centered gauge
$F_{AB}'(t_*)=\gamma$, which would give $4(1-\gamma^2)<0$ for $v>0$,
while $LL''=4v^2>0$. The collinear case $b=0$ is excluded:
$L(m)=2|v(m-t_*)|$ has a cusp at $t_*$ and $F_{AB}$ has a kink at $e_*$,
so neither derivative in the identity exists. The case $v=0$ is included
and trivial: $L\equiv2b$, $F_{AB}'(e_*)=1$, both sides are $0$; it
certifies no motion. Exact check: $v=3/5$, $\gamma=5/4$, $b=3$ gives
$L(t_*)=6$, $L''(t_*)=6/25$, $LL''=36/25=4(1-(4/5)^2)$.

Finite difference quotients for this identity are generally biased. The
stronger algebraic quadratic/hyperbolic laws have exact finite
counterparts and should replace, rather than discretize, the derivative
identity.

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

Noncollinear preparations can be order-dependent. Scalar projections can collide: the two EXP-11 outcomes both have $c\cdot n=0$. A direction is a directional (unit-vector) record, locally two angular coordinates in a chart away from its singularities; transporting a laboratory needs an oriented attitude frame, which also retains roll. No minimality over record types is claimed. Coordinate noncommutation alone does not measure a physical Wigner rotation.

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

The table supports additivity and scaling only on tested preparations;
finite compatibility of this kind never proves universal linearity.
**Rank audit:** after linearity is assumed (finite passes test
compatibility only), a linear map
$\mathbb R^3\to\mathbb R^3$ (9 parameters, no symmetry assumed) is
determined by three vector responses iff the three preparation directions
form a rank-$3$ (invertible) direction matrix; three collinear or coplanar
preparations leave a nontrivial kernel undetermined. A symmetric scalar
quadratic form has $6$ parameters and is determined by six evaluations iff
the evaluation functionals have rank $6$ (e.g. three axes plus three mixed
diagonals); the three axes alone have rank $3$ and leave all cross terms
free. Both rank conditions determine a member of the assumed model class only. A nonlinear term $(\varepsilon xy,0,0)$ is likewise invisible on the
axes but visible on mixed preparations.

**T-GR-02 — One-sided finite flat-inertial obstruction. [PROVED]**

In a flat inertial model,

$$
\mathbf r(t)=\mathbf a+\mathbf vt,\qquad q(t)=|\mathbf a+\mathbf vt|^2.
$$

For three equally spaced readings with spacing $h\ne0$ (distinct nodes;
$h=0$ is one reading repeated),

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

**[CONDITIONAL, imported.]** Let a conformal structure $[g]$ (from light
propagation) and a projective structure $[\nabla]$ (from unparametrized
free-fall paths) be given on a smooth spacetime of dimension $\ge3$,
with rich families of both null and timelike curves. They are
EPS-compatible when the null geodesics of the projective structure are
the null curves of $[g]$ and timelike geodesics lie inside the cones.
Under the standard Ehlers–Pirani–Schild compatibility demands—light
rays are null geodesics of the free-fall projective structure and
massive free fall remains inside the cones—the conformal and projective
structures select a compatible Weyl connection. Relative to $g\in[g]$,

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

Under the gauge action

$$
g\mapsto e^{2\phi}g,\qquad A\mapsto A-d\phi,
$$

the Weyl connection is unchanged: the pair $(g,A)$ is a representative,
and only its gauge class is geometric.

**Hypothesis audit (EPS).** (i) *Dimension:* $\ge3$; the dimension-$2$
conformal/projective degeneracy is outside the imported theorem and no
uniqueness is claimed there. (ii) *Regularity:* smooth $M$, $[g]$,
$[\nabla]$, and $A$; finite-differentiability variants are not asserted,
and no finite record supplies this regularity. (iii) *Torsion:* the
projective class is that of a torsion-free connection---unparametrized
geodesics see only symmetric coefficients (III.6), so torsion, if present,
is extra data the EPS conclusion does not determine. (iv) *Compatibility:*
both clauses are needed---null geodesics coincide with null curves *and*
timelike free fall stays inside the cones with rich non-null directions;
null compatibility alone leaves $A$ free (below). (v) *Gauge:* only the
class of $(g,A)$ under $g\mapsto e^{2\phi}g$, $A\mapsto A-d\phi$
($\phi$ smooth) is geometric; $A$ and $g$ separately, and any period
$\oint A$ quoted without its loop, are representative-dependent, while
$dA$ is gauge-invariant.

**Compatibility on the null sector alone does not determine the Weyl
1-form $A$.** For
$\Gamma=\{\,\}_g+\delta A+\delta A-gA^\sharp$, every $A$ gives the same
unparametrized null geodesics, since the $A$-dependent term
$2A(u)u-g(u,u)A^\sharp$ is tangential when $g(u,u)=0$; and timelike
geodesics remain inside the cones for every $A$. The Weyl 1-form is
pinned by the **non-null** projective data: two compatible Weyl
connections with the same timelike unparametrized geodesics in rich
directions differ by $a$ with $2a(u)u-g(u,u)a^\sharp\parallel u$ for all
timelike $u$ in the family, forcing $a=0$. Existence of the compatible
Weyl connection is the Ehlers–Pirani–Schild theorem, imported here as a
continuum result; no finite set of rays or free-fall paths establishes
EPS compatibility, it can only falsify a specified candidate
$([g],[\nabla],A)$ or bound residuals at stated resolution. These are
conditional geometric reconstruction results, not finite operational
theorems and not yet metric GR.

## III.8 Clock integrability, closedness, and exactness

For a parallel-transported **non-null** vector $V$ along $\gamma$,
$\frac{d}{d\lambda}g(V,V)=(\nabla_{\dot\gamma}g)(V,V)=-2A(\dot\gamma)g(V,V)$,
so

$$
\frac{d}{d\lambda}\log\sqrt{|g(V,V)|}=-A(\dot\gamma),
$$

and a loop rescales its length by

$$
\exp\!\left(-\oint_\gamma A\right).
$$

A null vector has no intrinsic length to rescale: $g(V,V)=0$
identically, so the logarithmic display has no null analogue and no
length-rescaling factor is defined for it. What a choice of
representative tangent fixes is an affine parametrization of the null
geodesic, and that choice is not intrinsic to the null direction:
rescaling the representative tangent rescales the affine parameter.
An affine parameter (equivalently a frequency or scale read-off along
the ray) therefore needs an explicit normalization or reference—for
example $g(k,u)=-1$ against a specified observer field $u$, or a
reference clock or non-null vector—before any rescaling factor is a
number. The connection alone supplies only the affine class
$\lambda\mapsto a\lambda+b$, $a\ne0$.

The local scale curvature is $F_A=dA$. Consequently:

- $dA=0$ gives local integrability: on a contractible (e.g.
  star-shaped) domain $A=d\phi$ for some $\phi$, and the gauge
  $g\mapsto e^{2\phi}g$, $A\mapsto A-d\phi$ reaches $A'=0$ there;
- a global metric gauge requires $A$ exact on the whole domain, not
  merely closed;
- given $dA=0$, exactness is equivalent to the vanishing of all
  periods $\oint_\gamma A$ over closed loops $\gamma$; a single
  nonzero period is a global obstruction that no local gauge choice
  removes;
- on a domain with $H^1_{\mathrm{dR}}=0$ (in particular a simply
  connected domain), $dA=0$ suffices for exactness.

If $A=d\phi$ globally, choose $g'=e^{2\phi}g$. Then $A'=0$ and
$\nabla g'=0$. With torsion-freeness, $\nabla$ is the Levi-Civita
connection of $g'$.

The global obstruction is the de Rham class
$[A]\in H^1_{\mathrm{dR}}(M)$. A closed but nonexact $A$ has zero local
scale curvature ($dA=0$) but nontrivial global scale holonomy
$\exp(-\oint_\gamma A)\ne1$ around some loop: clocks transported around
that loop return rescaled although every local integrability test
passes. Likewise, a flat connection can have $R=0$ and nontrivial
global holonomy on a nonsimply connected manifold. Local closedness
and global exactness are distinct demands, and only the second yields
a global metric gauge.

**T-GR-05 — Conditional geometric endpoint. [CONDITIONAL]**

With rich causal data, free fall, EPS compatibility, torsion-freeness,
and global clock integrability,

$$
(\ll,\mathcal N,\mathcal F,\tau)
\Longrightarrow
(M,g,\nabla^g)/\mathrm{Diff}(M),
$$

up to units. Without clock integrability the endpoint is Weyl
geometry; without clocks or volume the conformal factor is unresolved;
without parameterized free fall the connection remains projective.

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

> **Namespace rule (binding).** $(R_{ij},S_{ij},W_{ij})$ denote only
> the stationary signal readouts of I.5: pair-indexed,
> $R_{ij}=a_j/a_i$, $S_{ij}=S_{ji}$, $W_{ij}=-W_{ji}$ signed. The
> affine-frame/tube model of OP-01 uses disjoint symbols throughout
> its mathematics: frame $A_v(t)=\alpha_vt+\beta_v$ and edge width
> $\omega_e\in\mathbb Q_{\ge0}$, with $f_e=A_v\circ A_u^{-1}$, tube
> $y\in a_ex+b_e+[-\omega_e,\omega_e]$, composition
> $(a_2,b_2,\omega_2)\circ(a_1,b_1,\omega_1)=(a_2a_1,a_2b_1+b_2,\lvert a_2\rvert\omega_1+\omega_2)$,
> inverse width $\omega_{\bar e}=\omega_e/\lvert a_e\rvert$, and gauge
> $\alpha_v\mapsto\alpha_v\gamma_c$,
> $\beta_v\mapsto\beta_v+\alpha_v\delta_c$,
> $\omega_e\mapsto\omega_e$ per unanchored component. Two slope
> classes are distinguished: *invertible affine*,
> $\alpha_v\in\mathbb Q^\times$ (equivalently $a_e\ne0$), which
> permits orientation-reversing frames; and the *positive-slope
> clock* class, $\alpha_v>0$ for every frame (hence $a_e>0$ for
> every edge between such frames), which is the class a
> future-running clock frame belongs to. OP-01 is stated for the
> invertible class, with the positive-slope class as the restricted
> subcase wherever orientation is demanded. Its theorem is a theorem
> about $(\alpha,\beta,\omega)$-realizations and asserts nothing
> about $(R_{ij},S_{ij},W_{ij})$. The bridge between the namespaces
> is only this: stationary signal maps $F_{ij}$ are affine center
> maps, so **if** their holonomy is trivial they admit frame
> potentials $A_v$ with $F_{ij}=A_j\circ A_i^{-1}$; widths
> $\omega_e$ and the antisymmetric offsets $W_{ij}$ remain
> independent additional data on either side. Round-trip maps are
> $\mathcal E_i=F_{ji}\circ F_{ij}$; the tidal response is
> $\mathcal T$; $R$ alone is reserved for curvature.
>
> OP-01 below is therefore the affine-tube theorem, not a closure of
> the original stationary problem. **OP-06 remains open** as the
> original stationary $(R_{ij},S_{ij},W_{ij})$ closure.

### OP-01 — Affine-tube realization

This section does not close the stationary problem of T-P-03–T-P-06:
an interval radius, a variance, and an additive cost have different
relay laws, and none of them is the signed antisymmetric offset
$W_{ij}$. What follows is a complete theorem under an explicit
scalar affine-tube model, in which the width is $\omega_e$ as
defined below; if a different width-like quantity is intended, only
the width/relay part must be replaced, and the result still asserts
nothing about $(R_{ij},S_{ij},W_{ij})$.

## 1. Explicit assumptions and model

Let \(G=(V,E)\) be a finite directed multigraph. All maps act on the whole real line and have rational coefficients. An edge \(e:u\to v\) is labelled

\[
f_e(x)=a_ex+b_e,\qquad a_e\in\mathbb Q^\times,\quad b_e\in\mathbb Q.
\]

A rational \((\alpha,\beta,\omega)\)-realization consists of

\[
A_v(t)=\alpha_vt+\beta_v,\qquad \alpha_v\in\mathbb Q^\times,\ \beta_v\in\mathbb Q,
\]

and edge widths \(\omega_e\in\mathbb Q_{\ge0}\), such that

\[
f_e=A_v\circ A_u^{-1}. \tag{1}
\]

Equivalently,

\[
\alpha_v=a_e\alpha_u,\qquad \beta_v=a_e\beta_u+b_e. \tag{2}
\]

Thus

\[
a_e=\frac{\alpha_v}{\alpha_u},\qquad
b_e=\beta_v-\frac{\alpha_v}{\alpha_u}\beta_u. \tag{3}
\]

Here \(\omega_e\) is a symmetric worst-case error measured in the target coordinate:

\[
y\in a_ex+b_e+[-\omega_e,\omega_e]. \tag{4}
\]

For two successive channels,

\[
(a_2,b_2,\omega_2)\circ(a_1,b_1,\omega_1)
=
\bigl(a_2a_1,\ a_2b_1+b_2,\ |a_2|\omega_1+\omega_2\bigr). \tag{5}
\]

Consequently, for a directed relay path \(P=e_1\cdots e_k\),

\[
L_P(\omega)=
\sum_{i=1}^{k}
\left(\prod_{j=i+1}^{k}|a_{e_j}|\right)\omega_{e_i}. \tag{6}
\]

A direct tube contains the relay tube precisely when

\[
\omega_d\ge L_P(\omega). \tag{7}
\]

If “dominance” means instead that the direct channel is more precise or cheaper, use \(\omega_d\le L_P(\omega)\). The theorem permits either inequality, equality, and finite rational bounds.

Only directed physical paths are relays. Traversing an edge backwards below is an algebraic operation used for consistency checking; it does not assert that a physical reverse channel exists.

### Calibration encoding

A full calibration \(A_v=C_v\), with \(C_v\) in the same declared slope class (nonzero slope, or positive slope \(\alpha_v>0\) in the clock class), is encoded by adding a fixed virtual vertex \(0\), setting \(A_0=\mathrm{id}\), and adding a virtual edge \(0\to v\) labelled \(C_v\).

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
h_i(x)=a_ix+b_i,\qquad i=1,\dots,k,
\]

then the holonomy \(h_k\circ\cdots\circ h_1\) is

\[
a_C=\prod_{i=1}^ka_i,
\qquad
b_C=
\sum_{i=1}^k
\left(\prod_{j=i+1}^ka_j\right)b_i. \tag{9}
\]

The exact cycle condition is

\[
(a_C,b_C)=(1,0). \tag{10}
\]

Thus checking only \(\prod a_i=1\), or using an unweighted sum \(\sum b_i\), is insufficient.

## 3. Necessary-and-sufficient theorem

### Affine-relay realization theorem

Under the model above, with a finite list of non-strict rational width and relay demands, a rational \((\alpha,\beta,\omega)\)-realization exists if and only if all three conditions hold:

1. **Affine validity, in the declared slope class.** Invertible-affine class: every frame slope satisfies \(\alpha_v\ne0\) and every physical, calibration, and comparison map has nonzero slope; orientation-reversing frames are admitted and are not clock frames. Positive-slope clock class: if orientation is demanded, every frame slope satisfies \(\alpha_v>0\), and every physical, calibration, and comparison map has positive slope. The two classes are not interchangeable: nonzero slope alone does not give a future-running clock.

2. **Affine flatness.** Every closed walk in the augmented underlying graph has holonomy \((1,0)\). It is sufficient to check the fundamental cycles of any spanning forest.

3. **Width feasibility.** The rational linear system containing
   - \(\omega_e\ge0\);
   - prescribed width values and bounds;
   - relay rows \(\omega_d\mathrel{\bowtie}L_P(\omega)\), where \(\bowtie\in\{\le,=,\ge\}\);
   - any cycle-width rows \(L_C(\omega)\mathrel{\bowtie}c_C\);
   - and, when two physical channels are required to be exact tube inverses,
     \[
     \omega_{\bar e}=\frac{\omega_e}{|a_e|},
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

for every edge. Choosing \(A_v=P_v\) and any feasible width vector \(\omega=(\omega_e)\) yields a realization; in the positive-slope clock class every propagated slope is a product of positive edge/calibration slopes and their inverses, so \(\alpha_v>0\) as required, whereas in the invertible class only \(\alpha_v\ne0\) is obtained. A nonempty rational polyhedron always contains a rational point, so real and rational width feasibility coincide here.

For a complete directed graph, flatness can equivalently be checked from one root \(r\):

\[
f_{ij}=f_{rj}\circ f_{ri}^{-1},
\]

or by all inverse two-cycle and triangle identities. For an incomplete graph, underlying undirected fundamental cycles must be checked; directed cycles alone are not enough.

## 4. Explicit inverse and gauge group

The inverses are

\[
A_v^{-1}(x)=\frac{x-\beta_v}{\alpha_v},
\qquad
f_e^{-1}(x)=\frac{x-b_e}{a_e}. \tag{11}
\]

As an error relation, the inverse tube is

\[
f_e^{-1}(y)+
\left[-\frac{\omega_e}{|a_e|},\frac{\omega_e}{|a_e|}\right]. \tag{12}
\]

Write a normalized potential as

\[
P_v(t)=p_vt+q_v.
\]

In an unanchored component \(c\), every realization is

\[
A_v=P_v\circ B_c,\qquad
B_c(t)=\gamma_ct+\delta_c,\quad \gamma_c\ne0,
\]

so

\[
\alpha_v=p_v\gamma_c,\qquad
\beta_v=p_v\delta_c+q_v. \tag{13}
\]

Equivalently, the right gauge action \(A_v\mapsto A_v\circ C_c\), with
\(C_c(t)=\gamma_ct+\delta_c\), is

\[
\alpha_v\mapsto\alpha_v\gamma_c,\qquad
\beta_v\mapsto\beta_v+\alpha_v\delta_c,\qquad
\omega_e\mapsto\omega_e. \tag{14}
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

An anchored component has trivial gauge. In the positive-slope clock class (\(\alpha_v>0\)), the gauge slope satisfies \(\gamma_c>0\), so \(\operatorname{Aff}_1(\mathbb Q)\) is replaced by \(\operatorname{Aff}_1^+(\mathbb Q)=\mathbb Q_{>0}\ltimes\mathbb Q\). Partial calibrations require substituting (13) into their constraints and computing the resulting stabilizer; the simple anchored/unanchored statement assumes full \(A_v=C_v\) calibrations.

## 5. Finite exact algorithm and certificates

1. Validate all slopes against the declared class: a zero slope is a local invalid-map certificate in the invertible-affine class, and a nonpositive slope is one in the positive-slope clock class (\(\alpha_v>0\)).
2. Add virtual calibration and path-comparison edges.
3. Traverse a spanning forest and compute exact rational potentials \(P_v\).
4. For each non-tree edge \(e:u\to v\), compare its label with
   \[
   P_v\circ P_u^{-1}.
   \]
   A mismatch returns the corresponding simple fundamental cycle together with its exact nonidentity holonomy \((a_C,b_C)\).
5. Form the rational width LP and solve it exactly.
6. If feasible, return \(P_v\), a rational feasible width vector \(\omega\), the inverse formulas (11)–(12), and the gauge group (15).
7. If infeasible, convert all rows to
   \[
   C\omega\le d.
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
(\omega_{12},\omega_{21},\omega_{13},\omega_{31},\omega_{23},\omega_{32})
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
\le\frac34=\omega_{13}.
\]

Without an absolute calibration, all frame realizations are

\[
\begin{aligned}
A_1(t)&=\gamma t+\delta,\\
A_2(t)&=2\gamma t+2\delta+1,\\
A_3(t)&=3\gamma t+3\delta-1,
\end{aligned}
\qquad \gamma\in\mathbb Q^\times,\ \delta\in\mathbb Q.
\]

Here \(\gamma\ne0\) is the invertible-affine gauge freedom; the positive-slope clock subfamily is \(\gamma>0\) (the three frame slopes \(\gamma,2\gamma,3\gamma\) are then all positive). Anchoring \(A_1=\mathrm{id}\) fixes \((\gamma,\delta)=(1,0)\). The explicit inverse frames are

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
\omega_{12}=\frac14,\qquad
\omega_{23}=\frac13,\qquad
\omega_{34}=\frac15,\qquad
\omega_{14}=\frac13.
\]

Then

\[
\begin{aligned}
L_{1\to2\to3\to4}
&=
\frac16\left(\frac32\cdot\frac14+\frac13\right)+\frac15\\
&=\frac{229}{720}
\le\frac{240}{720}
=\frac13=\omega_{14}.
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
x=\omega_{12}=\frac14,\qquad
y=\omega_{23}=\frac13,\qquad
z=\omega_{13}=\frac23.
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

If “dominance” instead means \(\omega_{13}\le L_{1\to2\to3}\), choose \(\omega_{13}=3/4\); the violation is then

\[
\frac34-\frac{17}{24}=\frac1{24}.
\]

## 7. Why the input contract is necessary

Without the assumptions above, the requested realization-or-cycle/relay dichotomy is false:

- A zero-slope edge on a tree cannot come from invertible frames, but produces no cycle or relay certificate.
- An isolated vertex with contradictory calibrations \(A_v=x\) and \(A_v=x+1\) has no physical cycle. It becomes a two-edge inconsistency only when calibration-anchor edges are allowed in certificates.
- A variance \(\nu_e\) would compose as \(a_2^2\nu_1+\nu_2\), while an additive cost composes additively; neither is the width \(\omega_e\) and neither obeys (5).
- The relay list must be finite, or restricted to finitely enumerable simple paths. If all walks are included, a positive-width cycle may be repeated indefinitely.

Thus, under the stated scalar rational tube model, the exact criterion is:

\[
\boxed{\text{invertible affine data (positive-slope if clock orientation is demanded)}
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
=\frac{v^2}{b}\sqrt{\cos^2\theta+\sin^{-2}\theta}>0,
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
| **OP-01 — Affine-tube realization** | **Correct as an affine-tube theorem, but not as closure of the original stationary problem.** As supplied it reused the stationary letters for affine frame coefficients and channel width; the mathematics now uses $(\alpha_v,\beta_v,\omega_e)$ throughout, with $(R_{ij},S_{ij},W_{ij})$ reserved for the pair-indexed stationary readouts ($R_{ij}$ rate ratios, $S_{ij}$ symmetric comparisons, $W_{ij}$ antisymmetric offsets). The holonomy, linear-program, gauge, and Farkas-certificate arguments are otherwise sound. The original stationary closure remains open as OP-06. |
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

# 4. Next five research targets

## OP-3.5 — Close OP-05

- **General joint gravitational–quantum obstruction:** **NOT DERIVED.**
- **Bounded compatibility theorem:** proved for $\mathcal J_Q$ and $\mathcal J_{\rm NS}$ under their exact membership conditions.
- **Smallest general counterexample when only no-signaling is demanded:** the PR table, which is compatible with $\mathcal J_{\rm NS}$ but not $\mathcal J_Q$.
- **Tidal-label residuals:** can obstruct $\mathcal J_0$ or a specified $\mathcal J_\delta$, but do not by themselves establish backreaction or quantized geometry.

**Status & Integration (2026-12-18):** **CLOSED ON BOUNDED / FINITE MODELS; GENERAL JOINT OBSTRUCTION NOT DERIVED.**
- Audited findings integrated from `docs/nemotron_ultra_op35_op10_receipt.md` (response `chatcmpl-dc6c9312-bd0c-4f1c-ba09-62044b574a87`).
- Rust checks (`code/tests/paper_claims.rs`): `op35_pr_box_no_signaling_and_signed_weights`, `op35_and_op09_tidal_phase_j0_and_j_delta_obstructions`.
- Lean checks (`lean/Paper012Claims.lean`): `prBox_norm`, `prBox_no_signaling_alice`, `prBox_no_signaling_bob`, `prSignedWeight16_values`, `prSignedWeight16_sum_and_neg_mass`, `op35_j0_witness_nonzero`, `op35_j_delta_k2_contradiction`.
- Open: general dynamical joint gravitational–quantum obstruction (`A-30`).

## OP-06 — Restore and close the original stationary $(R,S,W)$ problem

- **Exact question:** For finite directed graphs of maps $F_{ij}(x)=R_{ij}x+b_{ij}$ with $R_{ij}=a_j/a_i$, what are necessary and sufficient conditions for an original $(R,S,W)$ realization, including origin gauge, slope holonomy, relay order, and quadratic-signature demands?
- **Existing prerequisites:** Core Part I; the affine-cycle algorithm from OP-01, used only as an algorithmic analogy — its widths $\omega_e$ are not the offsets $W_{ij}$.
- **Desired theorem or counterexample:** A finite realization algorithm returning $(a_i,S_{ij},W_{ij})$, the complete gauge group, quadratic signature, or a minimal failure certificate.
- **Acceptance criterion:** Exact examples covering a complete graph, an incomplete four-cycle, $R_{ij}R_{jk}R_{ki}\ne1$, a hidden-null quadratic obstruction, and a relay-order violation. The width-based substitution (using $\omega_e$ in place of $W_{ij}$) is not accepted.

**Status & Integration (2026-12-18):** **FINITE WITNESSES CHECKED; GENERAL GRAPH REALIZATION ALGORITHM NOT YET IMPLEMENTED IN CODE — OP-06 REMAINS OPEN IN GENERAL.**
- **Audit correction (`S6-04`):** The raw Nemotron output wrote the origin-gauge shift as $b_{ij}\mapsto b_{ij}+a_j h_j-a_i h_i$, which breaks invariance of $S_{ij}$ when $a_i\ne a_j$. Under normalized shifts $u_i=h_i/a_i$, the gauge action is $b_{ij}'=b_{ij}+a_j(u_j-u_i)$ and $b_{ji}'=b_{ji}+a_i(u_i-u_j)$, leaving $R_{ij}$, $S_{ij}$, and cycle sums $\Omega(\gamma)$ invariant.
- Rust checks (`code/tests/paper_claims.rs`): `op06_origin_gauge_preserves_r_s_and_cycle_holonomy`, `op06_incomplete_four_cycle_gauge_invariance`, `op06_slope_holonomy_and_relay_dominance_obstructions`, `op06_exp04_relay_bound_and_cm_p03_full_derivation`, `op06_hidden_null_residual_block_determinant`.
- Lean checks (`lean/Paper012Claims.lean`): `cycleSum3_gauge_invariant`, `cycleSum4_gauge_invariant`, `exp04_relay_bound_witness`, `op06_relay_dominance_gap`, `cm_p03_five_ship_prediction`, `cm_p03_cross_residual_det_neg_one`.
- Open: general automated graph-realization solver returning a full Farkas certificate for arbitrary graphs.

## OP-07 — Minimal directional record separating inertial and twirled trajectories

- **Exact question:** What smallest camera/bearing record distinguishes the inertial realization of OP-02 from its twirled noninertial interpolation with identical $r(t)$ and $\tau(t)$?
- **Existing prerequisites:** OP-02 and the corrected acceleration formula above.
- **Desired theorem or counterexample:** A finite directional certificate or a proof that only a particular class of continuous bearing data suffices.
- **Acceptance criterion:** An explicit bearing sequence $\widehat{\mathbf n}_\theta(s(t))$ contrasted with the inertial bearing, including the exact sampling points and a proof that all four scalar channels remain unchanged. Any acceleration computation must use the corrected formula.

**Status & Integration (2026-12-18):** **CLOSED ON FINITE CLOSEST-APPROACH WITNESS (SINGLE BEARING SEPARATION).**
- At $t=t_*$ ($s=0$), the inertial bearing $(0,1,0)$ and twirled bearing $(\sin\theta,0,\cos\theta)$ share unit norm and identical scalar range $r=b$, while differing in elevation ($\cos\theta\ne 0$ for $\theta\ne\pi/2$). The corrected acceleration formula gives $|\ddot{\mathbf x}_{\rm tw}(t_*)|^2=\frac{v^4}{b^2}(\cos^2\theta+\sin^{-2}\theta)>0$ (evaluated on rational triple $\sin\theta=3/5,\cos\theta=4/5$ giving $769/15625$).
- **Audit correction (`S6-02`):** Stage 6 Countermodel #4 wrote round-trip delay $L(s)=\frac98 s+\frac{15}8\sqrt{s^2+16}$, which is asymmetric and conflates directed $F(e)$ with the symmetric centered round-trip delay $L(m)=2\sqrt{v^2m^2+b^2}$.
- Rust checks (`code/tests/paper_claims.rs`): `op07_twirled_acceleration_nonzero_at_closest_approach`, `op07_bearing_separation_and_stage6_cm4_symmetry_check`.
- Lean checks (`lean/Paper012Claims.lean`): `op07_bearing_distinction_scaled`, `stage6_cm4_asymmetry_witness`.
- Open: continuous-time/noisy-camera finite-resolution tolerance bounds.

## OP-08 — Minimum-cardinality real/complex/GPT discrimination experiment

- **Exact question:** What is the smallest total number of preparation, measurement, and composition procedures needed to distinguish rebit, complex-qubit, and general no-signaling realizations?
- **Existing prerequisites:** OP-04, the three-MUB table, and the states $\rho_0,\rho_1$ witnessing failure of real-quantum local tomography.
- **Desired theorem or counterexample:** Minimum procedure counts for each separation, with explicit finite tables and realizations or impossibility proofs.
- **Acceptance criterion:** Separate certificates for local two-level geometry and for composition. The solution must state explicitly that local tomography alone does not force complex quantum mechanics.

**Status & Integration (2026-12-18):** **PARTIALLY CLOSED (SEPARATION CERTIFICATES CHECKED; MINIMALITY LOWER BOUNDS OPEN).**
- Local two-level geometry (3-MUB table) and bipartite composition ($\rho_0=I/4$, $\rho_1=(I+Y\otimes Y)/4$ indistinguishable on all $9$ real product Pauli observables $\{I,X,Z\}^{\otimes 2}$ but separated by $Y\otimes Y$) are explicitly separated. Local tomography alone does not force complex quantum mechanics because no-signaling GPTs also satisfy product-statistic reconstruction.
- **Audit caveat:** Procedure counts cited by Nemotron (`6` local, `11` bipartite) are protocol upper bounds from the displayed constructions, not proved lower bounds over arbitrary POVMs/preparations.
- Rust checks (`code/tests/paper_claims.rs`): `op08_chsh_deterministic_bound_and_isotropic_signed_mass`, `op08_real_local_tomography_failure_witness`.
- Lean checks (`lean/Paper012Claims.lean`): `chsh_det_bound`, `op08_real_local_tomography_indistinguishable`, `op08_nonlocal_yy_distinguishes`.
- Open: lower-bound proof over arbitrary smaller preparation/POVM families.

## OP-09 — Calibration-invariant residual for tidal-tagged coherent trials

- **Exact question:** Which residual computed from at least three tidal preparations is invariant under the admitted phase and tidal-label reparametrizations and identifies cross-dependence within a stated bounded-drift class?
- **Existing prerequisites:** OP-05, calibrated $\phi_\pi^{\rm corr}$, and the exact $\mathcal J_0/\mathcal J_\delta$ obstructions.
- **Desired theorem or counterexample:** A gauge-invariant residual with an identifiability theorem, or a proof that no such residual exists without further calibration.
- **Acceptance criterion:** An explicit formula, its transformation law, and exact models showing when drift can and cannot be excluded. Unbounded drift must remain a countermodel to mechanism identification.

**Status & Integration (2026-12-18):** **PARTIALLY CLOSED (ALGEBRAIC `J_0`/`J_delta` & LINEAR-PHASE SECOND DIFFERENCE CHECKED; `arccos` BRANCH CAVEAT).**
- The algebraic residual $\Delta_{\kappa\kappa'}=(2P_+(\kappa)-1)^2-(2P_+(\kappa')-1)^2$ avoids branch ambiguity for $\mathcal J_0$. For equally spaced linear-phase trials, the three-point second difference $p_1+p_3-2p_2$ is shift-invariant and vanishes on $p_0+\delta k$; bounded drift with step bound $\varepsilon$ is rejected when $|R|>2\varepsilon$, while unrestricted drift reproduces any observation from any baseline.
- **Audit caveat:** Nemotron's $\arccos$ three-point difference formula is only phase-shift invariant on the principal branch $[0,\pi]$ with visibility $V=1$ (no wrapping).
- Rust checks (`code/tests/paper_claims.rs`): `op35_and_op09_tidal_phase_j0_and_j_delta_obstructions`, `op09_shift_invariance_and_drift_bounds`.
- Lean checks (`lean/Paper012Claims.lean`): `op35_j0_witness_nonzero`, `op35_j_delta_k2_contradiction`, `phaseSecondDiff_shift_invariant`, `phaseSecondDiff_linear_zero`, `op09_unbounded_drift_reproduces`.
- Open: general wrapped-phase and visibility-$V<1$ dimensionless identifiability theorem under arbitrary monotonic $\kappa$ reparametrization.

## OP-10 — One-loop transport/phase joint discriminator

- **Exact question:** On one closed two-path loop, what is the smallest joint record consisting of a transported-direction mismatch and a coherent-phase table that distinguishes metric transport from fixed flat transport and from arbitrary channel drift?
- **Existing prerequisites:** OP-03’s holonomy criterion and OP-05’s calibrated phase records.
- **Desired theorem or counterexample:** A joint prediction linking the transport commutator to a phase residual, or a record-equivalence model reproducing both records with a flat background and adjustable transport/channel laws.
- **Acceptance criterion:** One explicit loop with $K_{\alpha\beta}\ne I$, fixed quantum channel, and exact phase predictions, together with the flat fixed-transport and adjustable-transport alternatives. The result must state whether anything beyond kinematic compatibility—and in particular backreaction—has actually been identified.

**Status & Integration (2026-12-18):** **CLOSED ON DISCRETE KINEMATIC RECORD MODEL; NO BACKREACTION IDENTIFIED.**
- On the discrete joint record $(K_{\alpha\beta},\Delta\phi)$, the metric model $(\mathrm{Rot}_{90},\pi/4)$ is distinct from fixed flat transport $(I,0)$ and from fixed flat transport plus arbitrary channel drift $(I,\pi/4)$, because phase drift does not alter $K_{\alpha\beta}$. It is record-equivalent to adjustable flat transport choosing $Q=\nabla^g-\nabla^\eta$. Nothing beyond kinematic compatibility (and in particular no backreaction or quantized geometry) is identified.
- Rust checks (`code/tests/paper_claims.rs`): `op10_one_loop_joint_discriminator`.
- Lean checks (`lean/Paper012Claims.lean`): `op10_metric_ne_fixed_flat`, `op10_metric_ne_flat_drift`, `op10_metric_eq_adjustable_flat`.
- Open: differential-geometric mechanization of the spherical-triangle $\Delta\phi=\pi/4$ geometric phase integral.

---

# 5. Cross-Document Reconciliation, Audit Corrections, and Machine-Check Index (2026-12-18)

**AuthorityEffect:** None.

## 5.1 Integration Provenance

- `docs/nemotron_ultra_op35_op10_receipt.md` — audited NVIDIA Integrate run (`nvidia/nemotron-3-ultra-550b-a55b`, response `chatcmpl-dc6c9312-bd0c-4f1c-ba09-62044b574a87`, `Finish reason: stop`, `179.1s`).
- `docs/stage6_audit_20261218.md` — audited OpenRouter Stage 6 cross-document reconciliation (`OR-NEMOTRON-ULTRA`, response `gen-1797645086-PQKJB9EDCRyLuGLrghjn`, `Finish reason: stop`, `336.4s`, `64,009` in / `15,068` out, `cost: 0`).
- Full free Stages `1–6` transcript archived in `experiments/nvidia/toe_stages_1_6_live.md` (all `6/6` stages `Finish reason: stop`, `cost: 0`). Historical source documents were moved to `docs/historical_archive_KEEP/`.

## 5.2 Stage 6 Audit Dispositions (`S6-01`–`S6-05`)

| ID | Disposition | Summary | Machine Check |
|---|---|---|---|
| `S6-01` | **CONFIRMED** | Agreement across `A-20`/`A-21`/`CM-P-03`/`A-28`–`A-30`, including exact PR-box signed weights $3/16$ ($8\times$) and $-1/16$ ($8\times$), sum $1$, $N^*=1/2$, and exact correlators $(1,1,1,-1)$. | Rust `op35_pr_box_no_signaling_and_signed_weights`; Lean `prSignedWeight16_values`, `prSignedWeight16_sum_and_neg_mass` |
| `S6-02` | **REJECTED (formula)** | Stage 6 Countermodel #4 wrote round-trip delay $L(s)=\frac98 s+\frac{15}8\sqrt{s^2+16}$, which gives $102/8\ne 48/8$ at $s=\pm 3$ and conflates asymmetric directed $F(e)$ with the symmetric centered round-trip delay $L(m)=2\sqrt{v^2m^2+b^2}$. The qualitative projection-obstruction point ($\Delta^2\|\mathbf d\|\ne\|\Delta^2\mathbf d\|$) is retained. | Rust `op07_bearing_separation_and_stage6_cm4_symmetry_check`; Lean `stage6_cm4_asymmetry_witness` |
| `S6-03` | **HELD (unverified extension)** | Stage 6 assertions that Rindler $S_{ij}$ equals hyperbolic distance in $\mathbb H^2$ with signature $(2,1)$ and that Schwarzschild spatial slices give $B^{(1)}$ signature $(2,1)$ locally go beyond `paper.md` `EXP-06`/`A-15` (1D optical-delay expansion only). | — (prose hold) |
| `S6-04` | **CORRECTED** | Origin-gauge shift on stationary $(R,S,W)$ graphs uses normalized shifts $u_i=h_i/a_i$: $b_{ij}'=b_{ij}+a_j(u_j-u_i)$, $b_{ji}'=b_{ji}+a_i(u_i-u_j)$, preserving $R_{ij}$, $S_{ij}$, and cycle sums of $W_{ij}$. | Rust `op06_origin_gauge_preserves_r_s_and_cycle_holonomy`, `op06_incomplete_four_cycle_gauge_invariance`; Lean `cycleSum3_gauge_invariant`, `cycleSum4_gauge_invariant` |
| `S6-05` | **DOWNGRADED** | Stage 6 grouped obstructions into $\{O_1\text{ (cycle/holonomy)}, O_2\text{ (cone/positivity)}, O_3\text{ (gauge/forget)}\}$ and labeled them "smallest" and "independent" without proof; retained as an organizing taxonomy, not a minimality theorem. | — (prose downgrade) |

## 5.3 Machine-Check Scope Boundary

- **Rust crate (`code/`):** `std` only, offline (`cargo test --offline`: `14` passed, `0` failed).
- **Lean 4 module (`lean/Paper012Claims.lean`):** `import Init` only, Lean `4.33.0`, `26` theorems, exit `0`, zero `sorry`/`admit`/custom axioms.
- These checks cover finite rational/integer witnesses and discrete algebraic models only. They do not verify continuum differential geometry, empirical physical laws, quantum-gravity backreaction, or Stage 6/7 prose outside the explicitly mapped ledger items in `paper_claim_ledger.md`.

---
---

# 6. Research-Nugget Integrations RN-025–RN-029 (2026-12-25)

**AuthorityEffect:** None. This section registers five research nuggets
(RN-025–RN-029) at the evidence level each actually earns. The Lean and
Python owners predate this section; what is new here is the registration in
this paper's ledger and the re-verification receipts of 2026-12-25, not the
mathematics. Status labels follow §0.

## 6.1 RN-025 — Proper-time and spin-transport records are incomparable

**Atom A (abstract witness, PROVED).** On the three-element abstract history
carrier `Hist3 = {Gc, Gs, Gr}`, take the proper-time record
`T = (2, 2, 3)` and the spin record `Q = (false, true, true)`
(`Aleph.Counterexamples.T_hist`, `Q_hist`). The kernel of `T` does not refine
the kernel of `Q` (`Gc` and `Gs` share a proper time and differ in spin), and
the kernel of `Q` does not refine the kernel of `T` (`Gs` and `Gr` share a
spin record and differ in proper time). Neither equivalence relation
determines the other. The same theorem proves minimality: no two-element
carrier exhibits both failures at once.
Owner: `Aleph.Counterexamples.p4_three_history_clock_spin_underdetermination`
(`fm/lean/Aleph/Counterexamples.lean`). Re-verified 2026-12-25: built under
Lean 4.35.0, axioms `[propext, Quot.sound]`, no `sorryAx`.

**Atom B (physical reading, ASSUMED context — not finite-checked).** That
physical proper-time records (clock/twin records) and restricted
spin-transport records (transport/Wigner records) vary independently in this
way is established physics context for the Two Ships programme, registered
here as context with its source in the programme's record taxonomy (§1,
shared or exchanged records). Atom A does **not** establish that any
particular physical protocol realizes all record combinations; it establishes
only that incomparability is already forced at the level of a three-history
abstract carrier, so no record-keeping convention can make one of the two
records a function of the other in general.

## 6.2 RN-026 — Conditional reunion-phase factorization (CONDITIONAL)

**Statement.** Let `P` be the dimensionless total reunion phase (the argument
of the interference term, modulo `2π`), `m` the rest mass of the transported
particle, `ΔT` the proper-time difference between the two reunion histories
(with the arm ordering fixed by the ordering of `W1, W2` below; swapping the
arms conjugates both sides), and `Ξ(W1, W2)` the unit-modulus spin-transport
factor determined by the two histories' transport data `W1, W2` (the
boost/Wigner data along each arm). Then

$$e^{iP} = e^{-i m c^2 \Delta T / \hbar}\; \Xi(W_1, W_2).$$

**Priced Term (the entire content of the conditional).** The semiclassical
propagator factorization: the reunion amplitude factors as a proper-time
(rest-action) phase times a spin-transport factor, with no cross term coupling
the two. The identity above is exactly the phase-level restatement of that
factorization.

**Does not establish.** The factorization itself; any dynamical equation or
continuum limit; backreaction; the value of `Ξ` for any specific transport
law. No Lean or finite check is claimed for this item: it is registered as a
CONDITIONAL result whose sole hypothesis is the priced Term.

## 6.3 RN-027 — The Q8 sign quotient erases an interference distinction (PROVED / CHECKED)

**Statement, scoped.** The quotient `Q8 → Q8/{±1}` — realized in the owner as
`Aleph.TwoShipMemory.Q8.rotation : Fin 8 → Fin 4` (axis labels) — is the
double-cover quotient: the conjugation channel `ρ ↦ aρa†` (the ordinary
rotation information, i.e. the SO(3) action) depends only on the class. The
quotient nevertheless erases a distinction that coherent interference reads:
histories `1` and `-1` have the same rotation class and give opposite reunion
contrasts (`sign_loss`: `rotation 0 = rotation 4 ∧ contrast 0 0 0 = 1 ∧
contrast 4 0 0 = -1`). The erasure is not repairable by a homomorphic choice
of representatives (`no_homomorphic_section`; the sign cocycle
`sign_composition` is the correction any chosen section must carry). Native
Aleph certificate: `Aleph.IndependentComparison.rotationToContrastCollision`.

**Scope fence.** "Preserves ordinary rotation information" means exactly the
conjugation/rotation action above. It is not a claim about arbitrary
readouts: the contrast is a readout the quotient does not preserve, which is
the point of the witness.

**Receipts (re-run 2026-12-25).** Lean 4.35.0 builds of
`Aleph.TwoShipMemory` and `Aleph.«0.2.3.1.9.IndependentComparison»` exit 0;
axioms: `sign_loss`, `sign_composition`, `no_homomorphic_section`,
`rotationToContrastCollision` each `[propext]` only. Python replay
(`atlas/ANA-300-TFQM/docs/ir/check_two_ship_memory.py`, exit 0): "sign
collision: rotation(+1) = rotation(-1), P0(+1,+1) = 1, P0(-1,+1) = 0".
Same owners as ANA-000 TS-04 and the ANA-300 IR review TS-04; this is a
cross-registration, not a duplicate claim.

## 6.4 RN-028 — Quaternion comparison: 3/5/8 joint classes, 8 independent messages (PROVED / CHECKED)

The reported Lean and Python verification was located in this pass — it is
`Aleph.TwoShipMemory.Q8` plus the replay checker — and re-run, so this item
is registered as verified, not as reported.

**Atom A (joint classes).** For the Q8 contrast model, the number of joint
classes depends on the future control menus, and is exactly:
`jointClassCount [0] [0] = 3`, `jointClassCount cyclicI [0] = 5`,
`jointClassCount cyclicI cyclicJ = 8`, `jointClassCount allHistories
allHistories = 8` (`Q8.joint_counts`, by `decide`). Python replay reproduces
the same four rows (joint `3, 5, 8, 8`; effective control counts `1, 4, 8, 8`).

**Atom B (independent participants).** Against unrestricted partner
histories, with an identity control present, any exact independent encoding
is injective on the eight histories (`Q8.local_encoders_injective`, from
`diagonal_left` / `diagonal_right` via `diagonal_forces_injective`), so each
participant requires at least 8 messages; sending the history attains 8
(`histories_exact`). Finite-alphabet form:
`Aleph.IndependentComparison.q8_minimum_messages`. Python replay: per-ship
counts `A = B = 8` in all four menu rows.

**Receipts (re-run 2026-12-25).** Lean 4.35.0 builds exit 0. Axioms measured
this pass: `joint_counts` `[propext, Classical.choice, Quot.sound]`;
`local_encoders_injective` `[propext, Quot.sound]`; `q8_minimum_messages`
`[propext, Quot.sound]`; `diagonal_left`, `diagonal_right` `[propext]`. No
`sorryAx` anywhere. Python checker exit 0.

**Scope fence.** The counts are for the Q8 contrast model on the stated
control menus. The general formula for an arbitrary effective control set `T`
is a paper proof (ANA-300 IR review, TS-03); it is not re-derived here, and
the four finite counts do not by themselves establish it.

## 6.5 RN-029 — Sufficient retention without a supplied demand list (OPEN)

Registered as an open obligation in the ANA-300 claim ledger (Part 4 register,
entry RN-029), where the retention side of this programme is ledgered.
Precise statement: determine, for the comparison/retention setting of
§6.3–6.4, what a participant must retain so that all *future* comparison
demands from a class not completely described in advance can still be met —
without assuming a complete externally supplied description of those demands.
Trivial non-solutions, excluded by the statement: retain everything (no
compression, and "everything" is itself undefined without a carrier
decision); assume the complete demand list (that is the supplied-description
case the problem explicitly removes). No result is claimed for this item.

# 7. Video comparison of comparisons TS-V-01–TS-V-12 (2026-12-31)

**AuthorityEffect:** None. This section runs the EXP-08 + EXP-12 story as one
finite exact experiment. Two ships part and reunite, each films the other, each
runs its half of a Bell trial, and the two films are then compared with each
other. The test asked whether comparing the two comparisons forces anything
gravitational or quantum-gravitational beyond special-relativistic kinematics.
Status labels follow §0. Revised the same day after review (P1: frame closure,
trial-ID join, film sampling; P2: checked arithmetic, hour calibration).

**Terms (`holds_on`).** Integer or rational own ticks. Reciprocal collinear
Doppler legs `(k, τ)` move `(Δu, Δv) = (kτ, τ/k)` in null coordinates
`u = t + x`, `v = t − x` (the convention of II.4). Light rays are straight: light
from the traveller to home keeps `u`, and light from home to the traveller keeps
`v`. Bell records are joined by a trial ID carried with each carrier (EXP-12).
The outcome statistics are supplied (EXP-12, `η = 3/5`), with the quantum
realization of TS-V-11. These are the II.2/II.4 terms. No curvature, lapse or
tidal record is among them.

**Owners.** Lean `fm/lean/Aleph/TwoShipsVideos.lean` (library
`TwoShipsVideosSource`): Lean 4.35.0, core only, 29 theorems, axioms at most
`[propext, Quot.sound]`. Rust `src/physics/relativity/two_ships_videos`: std only,
exact checked `i128` rationals, no floats; `cargo test --offline` gives 12
passed, 0 failed. The tick-cochain result reuses
`Aleph.CyclePeriod.exact_iff_period_zero`.

## 7.1 The scene

Ship `A` stays home. Ship `B` goes out at Doppler factor `k` for `kj` of its own
ticks and comes back at `1/k` for `kj` more. The legs are `(k²j, j)` and
`(j, k²j)`. Home's leg is `((k²+1)j, (k²+1)j)`.

| Quantity | Value | Owner |
|---|---|---|
| Traveller ticks | `2kj` | `travTicks` |
| Home ticks | `(k²+1)j` | `homeTicks` |
| Reunion mismatch | `(k−1)²j` | `home_minus_traveller`, `mismatch_pos` |
| One hour against a year | `k = 17532`, `j = 1`: `35064` against `307371025` ticks | `hour_and_year`, Rust `hour_and_year_with_exact_calibration` |

At `3600/35064` s per tick the traveller's elapsed time is exactly one hour. Home's
is `307371025/35064` hours, between `8766` and `8766.0001` hours, which is one
Julian year to five digits. The traveller's film of home shows `1` home tick on
the way out and `307371024` on the way back. At `k = 2`, `j = 2` the counts are
`10` against `8`, the twin totals of the Chalmers review's GR-02
(`atlas/ANA-669-CHALMERS/paper_claim_ledger.md`, `twin_supplied_rate`). There, as
here, the counts are fixed only once the Lorentzian product `u·v` is among the
terms.

## 7.2 TS-V-01..TS-V-04: what the two films agree on

**TS-V-01 (PROVED).** Each film holds exactly the other ship's own tick count:
`j + k²j = (k²+1)j` home frames on the traveller's film, and `kj + kj` traveller
frames on home's film, all arriving by reunion (`videos_count_the_other_clock`;
Rust checks every frame and its arrival order). The two comparisons agree on who
aged and by how much.

**TS-V-02 (PROVED).** Both films show the same two rates, `1/k` on the way out
and `k` on the way back (`same_doppler_pair`; Rust measures the rates from the
frames). Each film, taken alone, is a slow stretch followed by a fast stretch.

**TS-V-03 (PROVED for the trajectory; CHECKED for the films under a sampling
condition).** In the continuous two-leg model the traveller sees the rate switch
at `1/2` of its own time on the symmetric trip and home sees it at `k²/(k²+1)`
(`turner_sees_switch_first`, `switch_fractions_equal_without_motion`). For every
two-leg reunion with outbound `k > 1` and return `k < 1`, the traveller's
fraction is smaller than home's (`turner_first_two_leg`, general, Lean). The ship
whose switch comes earlier in its own record is the one that turned.

Reading this from the films alone needs more, because the films sample integer
sender ticks. `decode_switch` reads the switch from a film's frame list as the
arrival of the frame where the interval between arrivals changes.
`sampling_condition` requires that the turn fall on an integer tick of the
traveller and on an integer emission tick of home (`v` at the turn), with at least
one full frame interval on each side. Under that condition both films contain a
frame emitted exactly at the switch, and the film-only fractions equal the
trajectory fractions. This holds on every symmetric trip `k = 2..5`, `j = 1..3`,
and on every trip in the asymmetric census that meets the condition (at least 20
of more than 100; Rust
`films_alone_decode_the_switch_under_the_sampling_condition`). Without the
condition the films can fix nothing. The accepted trip with factors `2` and `1/2`
and `1/4` tick per leg has trajectory fractions `1/2` and `4/5`, while both films
hold only the tick-zero frame, and the decoder returns no switch. Where the
condition fails, an explicit switch marker in the film would be a further term.

The film-only fractions divide by an explicit reunion timestamp on each ship's own
clock, not by the last received frame, and `switch_fractions_from_films` refuses
any trip that fails the condition. The second revision of this section did
neither. On the trip `(3/2, 3), (1/2, 5/3)` both switches are visible in the
films, but reunion falls after the last sampled frames, and that version returned
`(2/3, 9/10)` against the trajectory's `(9/14, 27/32)`. The condition also fails
when the two legs share one Doppler factor, the stationary `k = 1` trip among
them, since there is no switch to decode. Both cases are regression tests in the
same Rust test.

**TS-V-04 (PROVED).** Reverse triangle: a corner path `(a,b)`, `(b,a)` with
`t² = ab` per leg is shorter than the straight path by `(a−b)²` in squared ticks
(`reverse_triangle_sq`). The straight ship ages more.

## 7.3 TS-V-05..TS-V-07: the mismatch is a holonomy, and it is flat

**TS-V-05 (PROVED).** On the triangle parting → turn → reunion → parting, the
elapsed-tick cochain `(kj, kj, −(k²+1)j)` has period `−(k−1)²j`. So for `k > 1` it
is not exact, and no single tick potential on the events gives both ships' counts
(`tick_period`, `tick_cochain_not_exact`). The mismatch is a holonomy in the
cochain sense of `Aleph.CyclePeriod` and III.8: a nonzero loop period. Keep it
apart from the clock-origin cycle sums of I.4 and the main paper's Two Ships
summary. Those change by a coboundary under recalibration. This cochain records
elapsed ticks along two histories.

**TS-V-06 (PROVED; corrected).** Two closures are distinct, and both hold.

- *Displacement closure (reunion).* The legs' null displacements sum to home's
  (`loop_closes`).
- *Frame closure (flatness).* At each corner the frame changes by
  `k_next / k_prev`. Composing these changes from home's frame, through every leg
  and back into home's frame, gives `1` for every list of legs
  (`frame_changes_telescope`, `frame_loop_closes`; Rust `Trip::frame_loop` on the
  whole census).

The product of the leg Doppler factors is not a frame test, and the first version
of this section used it wrongly. The trip `(k, τ) = (2, 16), (1/3, 9)` moves
`(32, 8)` then `(3, 27)`, reunites at `(35, 35)`, has leg product `2/3`, and has
frame loop `1` (`frame_loop_not_leg_product`; Rust
`frame_closure_is_not_the_leg_doppler_product`, which also runs a three-leg trip
with leg product `2/3`). The implication runs one way. The supplied Minkowski
construction of II.2/II.4 places the whole record in one flat inertial frame, and
the product of frame ratios then telescopes to `1` because every leg frame is
expressed against that same reference. Frame closure is a consequence of the
flat terms, not evidence that selects them. ANA-200's metric-induced loop test
(`metric_induced_loop_sep`) differs: there the transports are supplied by the
metric and the gluing data, not by one common reference, and their composition
around a loop can fail to close. The holonomy of TS-V-05 is present in the flat
construction with no frame defect. It is the kinematic path dependence of II.5, not a curvature
witness. III.2 likewise separates clock-rate differences and acceleration from
curvature.

**TS-V-07 (PROVED).** No area law. Scaling the trip by `l` scales the mismatch by
`l` and the enclosed null-coordinate area by `l²`
(`mismatch_linear_area_quadratic`). So `mismatch = c·area` fails
(`no_area_law_witness`: mismatch `1, 2` against twice-area `15, 60`). A stronger
witness: two reunions with Doppler legs `(4/3, 10), (2/3, 7)` and
`(3/2, 9), (1/4, 2)` enclose the same area (twice-area `105`, or `3780` after
scaling the coordinates by `6`) and differ by `1` and `3` ticks
(`equal_area_unequal_mismatch`, Rust `no_area_law`). The mismatch is not any
function of the enclosed area.

## 7.4 TS-V-08..TS-V-11: Bell statistics through the comparison

**Schedule and join.** A source on the home ship prepares pair `i` at home tick
`t_i = i·T_home/n`, inside the trip. Home measures its half at once. The partner
half travels on the light ray that keeps `v`, and the traveller measures it on
arrival, at the tick its film of home assigns to `t_i`. Each carrier brings its
trial ID. Each ship keeps a local log of rows `(id, own tick, setting, outcome)`.
The table is computed after reunion by joining the logs on the ID (Rust
`schedule`, `join`; duplicate or unmatched IDs are refused).

**Scope of the schedule.** Home's measurement of pair `i` and the traveller's
measurement of its partner lie on one light ray, so the two events are
null-separated by construction. What §7.4 establishes is therefore a flat quantum
realization of the joined table under a supplied channel (the light-ray carrier).
It is not a Bell-locality test. A locality reading needs an independently
established spacelike-separation record, which EXP-12 lists among the shared
records and which this schedule does not supply.

**TS-V-08 (PROVED; restated).** With the trial-ID join fixed, the table survives
any reordering of either local log and any change of timestamps
(`chsh_table_perm_invariant`, `chsh_table_retimestamp`; Rust reorders both logs
independently and retimestamps one, 50 times). With the `η = 3/5` sample of EXP-12,
ten trials `(4,1,1,4)` per setting pair, `S = 12/5 > 2` (`eta_table_chsh`).

The join is part of the record. Swapping Bob's outcomes between one `(0,0,0,0)`
trial and one `(0,0,1,1)` trial leaves Alice's log unchanged row by row and every
count in Bob's log unchanged, and drops `S` from `12/5` to `2` (`join_matters`;
Rust in `bell_tables_with_a_fixed_trial_id_join`). The first version of this
claim said "any re-pairing", which was wrong. Re-pairing the two logs is not a
reordering of the joined rows.

**TS-V-09 (PROVED; corrected witness).** The table cannot see who aged. On the
trip `k = 2`, `j = 40` home counts `200` ticks and the traveller `160`. Home runs
trial `i` at tick `5i` and the traveller at tick `4i`, all inside the trip. The
joined trials and `10S = 24` agree, and the clock records differ
(`chsh_blind_to_aging`). Two verification scopes are distinct here. The Lean
`5i`/`4i` tags are an in-bounds retagging witness: they show the joined table is
blind to which in-trip ticks are written, and they are not the light-ray
schedule. Rust schedules the same table on an aging trip
(`k = 2`, mismatch `8`) and a non-aging one (`k = 1`), using the light-ray
schedule above, and gets equal tables with unequal tick logs
(`bell_table_cannot_see_who_aged`). Time dilation changes when each half is
measured and how many trials fit into a history. It does not change what the
joined table says. This sharpens VI.1 on a finite witness.

**TS-V-11 (PROVED). A rational quantum realization of the table.** The table is a
quantum table with rational entries and no `√2`. Take
`ρ = 7/8 |Φ⁺⟩⟨Φ⁺| + 1/8 |Φ⁻⟩⟨Φ⁻|`. Alice measures `Z` or `X`; Bob measures
`(3Z + 4X)/5` or `(3Z − 4X)/5`. Then `E₀₀ = E₀₁ = E₁₀ = 3/5`, `E₁₁ = −3/5`, every
marginal is `1/2`, and `p(a,b|x,y)` is `2/5` or `1/10` in exactly the cells of the
`(4,1,1,4)` table (`eta_table_is_quantum`, with `rho_is_mixture_of_projectors`
and `measurements_are_projective`; Rust
`eta_table_has_a_rational_quantum_realization`). The Werner realization of
§2.4, "Exact CHSH classification", reaches the same table with `v = 3√2/5`. The
rational one keeps the whole joint record inside `ℚ`. ANA-300 TFQM-23 gives the
rational `S = 14/5` point, and TFQM-24 the flat-triangulation scope fence. The
contribution here is the reunion record, the trial-ID join and the effect of
forgetting clock tags.

## 7.5 TS-V-10, TS-V-12: verdict and what would be needed

**TS-V-10 (decisive negative within these terms).** Every record of this
experiment is realized by one flat model: the supplied Minkowski construction,
in which every leg frame is expressed against one inertial reference and frame
closure follows (TS-V-06), the two films, the reunion counts, the switch
fractions, the tick holonomy, and the joined Bell table produced by a rational
quantum state (TS-V-11). So the comparison of comparisons cannot force curvature,
a gravitational constant, or any coupling between the Bell table and the clock
records. It does force kinematic results: a nonzero loop period of elapsed ticks
(TS-V-05) that scales with trip length and follows no area law (TS-V-07), an
ordering of the switch fractions that identifies the turner and is readable from
films under the sampling condition (TS-V-03), and a joined table that passes
through unchanged and blind to aging (TS-V-08, TS-V-09).

**TS-V-12 (owed, each a term of its own).** These are the experiments that could
discriminate, in the atlas's own sharper forms.

1. *A contractible loop with metric-induced transport.* The closest finite
   statement is `metric_induced_loop_sep`
   (`atlas/ANA-200-SR-GR/lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean`).
   A flat loop and a curved loop agree after the metric hinges are erased. Their
   induced holonomies are the identity and a non-identity element, stable under
   vertex-frame regauging, and no function of the coarse view recovers either.
   No arrangement of ships in the present terms produces the curved side.
   Alternatively, use the controlled initially comoving tidal test of EXP-09 and
   A-16: second difference `−3` on `(4,4,1)`, which rejects the flat inertial
   model but not every flat force or clock model.
2. *A joint transport-and-phase record.* OP-10 already shows its limit. The
   metric record `(Rot90, π/4)` differs from fixed flat `(I, 0)` and from flat
   with drift `(I, π/4)`, but a flat model with adjustable transport reproduces
   it. A joint record must therefore fix the transport class before it can rule
   out flat models.
3. *A quantum–clock cross record.* RN-026 (§6.2, CONDITIONAL on the semiclassical
   propagator factorization) puts the mismatch into a reunion phase
   `e^{−imc²ΔT/ħ}`, times a spin-transport factor `Ξ(W₁, W₂)`, when one quantum
   system is split across the two histories. That record carries `ħ` and `m` but
   no `G`. A per-ship Bell table does not carry it (TS-V-09).
4. *The VI.5 residual `M₁`.* Repeat coherent paired trials under at least two
   independently changed tidal preparations, holding channels, relative-motion
   calibration and phase corrections fixed. Look for a residual after motion,
   frame and channel controls. The present terms contain no tidal preparation.

**Does not establish.** Anything about curved backgrounds. That no other
experiment forces quantum gravity. Film-only switch reading without the sampling
condition or a switch marker. A continuum limit.

---

# 8. Two gravitating clocks TS-C-01–TS-C-12 (2026-12-31)

The experiment owed as TS-V-12 item 3 now has a model with `G` in it. Two clocks
each carry one energy bit with gap `ε`. One ship makes a detour that costs half a
tick. The ships then dwell at separation `R`, separate, measure, and compare signs
by trial ID. The idea that two clocks entangle through their mass–energy is due to
Castro Ruiz, Giacomini and Brukner ([arXiv:1507.01955](https://arxiv.org/abs/1507.01955)).
The benchmark here adds the aging sign, the bolted analyzers, the rivals and a
Regge action.

**Terms.** Fine hands start in `|+⟩|+⟩` with shared classical calibration and no
shared entanglement. The detour gives the traveller's hand a net `π`. The analyzers
stay with the named ships: `A₀ = −X`, `A₁ = Z`, `B₀ = (Z+X)/√2`, `B₁ = (Z−X)/√2`,
and `S = E₀₀ + E₀₁ + E₁₀ − E₁₁`. The joint phase `χ` acts on `|11⟩`. **Supplied, not
derived:** each branch of a superposed source acquires the phase of its own
gravitational action. That term is what makes the gravity quantum here.

**Owners.** Rust `src/physics/relativity/two_ships` (exact over `ℚ(√2, i)`, no
floats). Lean `fm/lean/Aleph/TwoShipsClocks.lean` (core only, 32 theorems).

## 8.1 The circuit

**TS-C-01 (PROVED).** The mixed difference `χ = φ₁₁ − φ₁₀ − φ₀₁ + φ₀₀` is unchanged by
any reset on either ship, and it vanishes exactly when the four phases split into a
part for Alice plus a part for Bob (`mixed_reset`, `mixed_zero_iff`,
`mixed_reset_mod`). The retained logs and the energy photograph (`1/4` each) are
identical at `χ = 0` and `χ = π` (Rust
`retained_records_do_not_see_the_joint_phase`).

**TS-C-02 (PROVED).** `√2·S = 2(−XZ + ZX)` as an operator (`score_operator`). With
`u = (1 − cos χ)/2`:

| Protocol | `S` | at `χ = π` |
|---|---|---|
| Alice travels | `2√2 u` | `2√2` |
| Bob travels | `−2√2 u` | `−2√2` |
| Nobody travels, any `χ` | `0` | `0` |
| No interaction | `0` | — |
| Alice travels, then a quarter turn on her analyzer | — | `√2` |
| Alice travels, half the dwell (`χ = π/2`) | `√2` | — |

The last two rows share a score and differ in their correlators: `(XZ, ZX) = (0, 1)`
against `(−1/2, 1/2)` (`half_scores_differ`).

**TS-C-03 (PROVED; corrects the design note).** The score cannot see the sign of `χ`. One
extra setting can: `⟨YZ⟩ = +sin χ/2` when Alice travels. The design note had `−sin χ/2`,
which is the value when nobody travels (`yz_alice`, `yz_no_aging`; convention
`Y|0⟩ = i|1⟩`). The half turn of aging flips it.

**TS-C-04 (PROVED). A link with no coupling in it.** On the Alice itinerary, either
ship's own fringe visibility and the reunion score satisfy
`V² + S/(2√2) = 1` at every `χ` (`visibility_score_link`; Rust
`visibility_and_score_are_linked_without_a_coupling`). It is the known pure-state
relation `V² + C² = 1` at zero predictability
([Jakob–Bergou](https://arxiv.org/abs/quant-ph/0302075)) with `C² = u`. Local phase
repairs change neither `V` nor `C`. The score itself needs the calibrated analyzers.

## 8.2 The rivals

**TS-C-05 (PROVED).** With these analyzers trusted, every separable state obeys
`S ≤ √2`, not only `S ≤ 2` (`product_bound`, `mixture_bound`). This is the known
stronger bound for locally orthogonal settings
([Uffink–Seevinck](https://arxiv.org/abs/quant-ph/0604145)). Measure-and-feedback
reaches it (`feedback_attains`).

| Rival | Alice, Bob, quarter turn | `V² + S/(2√2)` on the Alice run |
|---|---|---|
| Independent clocks | `0, 0, 0` | `1` (nothing happened) |
| Measure Alice's energy, flip Bob | `√2, −√2, √2` | `1/2` |
| Hidden entangling bus | `2√2, −2√2, √2` | `1` |

Consequences for the design. The aging sign is reproduced by a classical rival. The
quarter-turn score `√2` is also reproduced by it, so the third number in the
inscription separates nothing. The same holds for the half dwell. The evidence is in
the magnitude of the first two numbers. A score above `√2` certifies entanglement if
the analyzers are trusted. A score above `2` is needed if they are not.

**TS-C-06 (CHECKED).** If a pointer leaks which branch the hand took, the coherences
`v_A, v_B` give `S = √2(v_A + v_B)` at `χ = π`. Equal coherences must exceed `1/2` for the
trusted test and `1/√2` for the Bell test. Failed trials stay in the record with
preassigned outcomes `+1, +1`.

**TS-C-07 (CHECKED, algebraic identity).** The hidden-bus circuit produces the same state on
every protocol and phase, so nothing done at the two clock ports separates it from the
gravitational account (Rust `rivals`).

## 8.3 The Regge backend

**TS-C-08 (CHECKED as a polynomial identity).** Take the 4D Regge action on the
Freudenthal lattice (24 four-simplices per cube) to second order about flat space.
Areas and angles are irrational, but every product `∂A·∂ε` is rational, so the
15×15 kernel `H` is exact. Three identities hold for all wave vectors: `H` is
Hermitian, moving a vertex costs nothing, and the static weak-field metric
`δs_b = (2|b|_space − 2 b_time) φ` satisfies

$$H\,\delta s = (-\Delta_{\rm lattice}\,\phi)\; e_{\rm time}.$$

So the static response to rest masses is the lattice Laplacian exactly, at every
spacing. With the standard `−(1/8πG) Σ Aε + Σ mℓ` the energy of two masses is
`−4πG m m' G_lattice(R)`. No coefficient is fitted. The step to `−G m m'/R` uses the
standard large-distance limit `G_lattice → 1/(4πR)` and is imported. For one wave the
lattice-to-continuum ratio is bracketed exactly and closes quadratically in the
spacing. Weak-field Regge calculus on this lattice is established
([Hamber–Williams](https://arxiv.org/abs/hep-th/9406163)). We did not find this exact
static form stated, and novelty is not established.

**TS-C-09 (CHECKED, with a PROVED core).** The backend computes four total branch
energies including supports, on a periodic box with the uniform mode removed. Their
mixed difference is `−4πG ε_A ε_B G_lattice(R)`: rest masses, self-energies and
balanced supports change every total and cancel
(`mixed_of_quadratic_energy`; Rust
`four_branch_actions_reduce_to_the_lattice_newton_energy`). Both source–probe shifts
equal the same number (`source_probe_reciprocal`). Sign: `χ = −(mixed energy)·T/ħ`,
positive for attraction. A strut with nothing to push against is refused as an
unbalanced source. A rate frozen from a source–probe run then predicts the held-out
scores for other dwells and gaps.

**TS-C-10 (PROVED; the battery objection is decisive).** If one ship's battery sits
beside its clock, that ship's total source is the same in both branches and `χ = 0`
exactly (`battery_beside_clock`; Rust `a_battery_beside_the_clock_removes_the_effect`).
One local battery is enough to kill the effect. With both batteries moved away, the
rate is the four-point combination of clock–clock, clock–battery and
battery–battery terms.

**TS-C-11 (CHECKED in SI).** `T_π = hRc⁴/(2Gε²)`. Two strontium optical clocks one
millimetre apart need about `5.0×10⁴⁴ s`, some `10²⁷` ages of the universe. To reach
`χ = π` in one year at one millimetre, each clock needs a coherent gap of about
`1.13 J`, the mass-energy of `1.3×10⁻¹⁷ kg`. For one second it is about `6.3 kJ`. The
experiment is a consistency test of the terms. It is not a proposal for present
clocks.

## 8.4 TS-C-12: is the archived triangle the same operation?

The archived script (`code/python/42_alpha_from_topology.py`) sets `a = 3/π`, takes
`D = 1 − a²` and spreads it over `4π`.

**One operation: yes, in form.** Both cases average a unit phase over what the record
leaves out, square the modulus and subtract from one: `D[μ] = 1 − |∫e^{iθ}dμ|²`. For
the clocks `μ` is the partner's unread energy bit, `D = (1 − cos χ)/2`, and
`S = 2√2 D`. For a uniform arc of angle `2π/n` the amplitude is `sin(π/n)/(π/n)`.

**The amplitude is not forced.** `3/π` is the `n = 6` arc. The script speaks of a
stable 3-cycle, whose arc gives `3√3/(2π)`. The spreading is not forced either: the
text names a four-dimensional hypersphere, whose surface is `2π²`, and uses `4π`.

| Choice | `spread / D` |
|---|---|
| sixth of a turn, `4π` (the script) | `142.622…` |
| third of a turn, `4π` | `39.757…` |
| sixth of a turn, `2π²` | `224.030…` |

The operation takes `μ` as an input in both places. In Two Ships the input is measured
by the source–probe run. In the archive nothing supplies it. The nearby value
`4π³ + π² + π` comes from a separate expression and is not reached by this operation.

**One intervention, two linked readings.** Give each clock a charge gap as well, and
reverse one of them. The half-sum of the two phases is gravitational and the
half-difference is `α` times known charges, times `cT/R`. This is an honest
electromagnetic readout of `α` beside a gravitational phase shift. It measures `α`; it
does not predict it. Two freely chosen couplings fit every pair of readings
(`couplings_fit_any_pair`), so the pair cannot tie one constant to the other. The
further operation that separates a shared coupling from pair-by-pair fitting is a
change of partners among four clocks at equal separations: one shared coupling
requires `χ_AB χ_CD = χ_AC χ_BD` (`shared_coupling_factorizes`).

**Verdict.** The result that survives every local phase repair is TS-C-04. It relates a
one-ship reading to a reunion reading and certifies coherence. It does not name the
carrier of the interaction, and it contains neither `G` nor `α`.

**Does not establish.** That gravity acts coherently on superposed sources. Any value
of `α`. Anything beyond the static linear order: no retardation, recoil or support
dynamics. A physical design whose reservoirs meet TS-C-10.
