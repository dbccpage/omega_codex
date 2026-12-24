# Which phase distinctions survive a path record?

**Statement** Four preparations give the same local density matrix on each of two qubits. After the qubits interact again, two calibrated readouts distinguish all four preparations by their expectation values. An apparatus that preserves each joint preparation exactly cannot keep a record distinguishing its phase.

**Holds On (Terms)** The inputs are pure states, the apparatus starts in a common pure state, and the interaction preserves inner products. The readouts are Pauli expectations measured on separately prepared copies with fixed phase and axis conventions. A phase label describes a preparation. Interpreting it as a felt quality requires additional terms. [Chalmers manuscript, §5](../paper.md#5-stage-iv-pointwise-pullback-strict-mirroring-dark-copy-invariance-and-qualia-verdict)

**Discharges / Extends** Gemini Carbon’s proposal adds a concrete disturbance test to the project’s dark-copy argument. Erasing coherence in a reduced state, reading an orthogonal path, and recovering a phase are three distinct operations.

**Counterexamples / Excluded Scope**

countermodel: On the two preparations with opposite real phases, the joint states are orthogonal. An isometry controlled in that basis can copy the two labels to orthogonal pointer states while preserving both inputs.

obstructs: A non-invasive phase record is excluded here by the overlaps among the *four* preparations. Restricting the input alphabet to that orthogonal pair permits such a record.

**Lean / Rust / Receipt Pointers** The review module checks the four-phase Gram argument in every finite Gaussian-integer apparatus dimension, the local density entries, the path-marking circuit, its reversal, and separation by the two axes. The following complex-state calculation explains the physical normalization. [Lean source](../lean4/review/PhaseRecords.lean) · [Single-module replay](../evidence/phase_records_lean.json)

## One preparation, two kinds of record

For $z\in\{1,i,-1,-i\}$, prepare the participant qubit $Q$ and its partner $W$ in $w_z=(|00\rangle+z|11\rangle)/\sqrt2$. Each local density is $I/2$. Recombine the paths by applying a CNOT from $Q$ to $W$. The output is $(|0\rangle+z|1\rangle)|0\rangle/\sqrt2$. On $Q$ the expectation of $X$ is $\Re z$ and that of $Y$ is $\Im z$. Measuring $X$ alone gives the same statistics for $i$ and $-i$. With both axes fixed, a map preserving both expectations fixes each of the four phases. Adjacent preparations have nonzero inner product, so no single-copy projective measurement distinguishes all four phases with zero error.

To record a path before recombination, start a marker $B$ in $|0\rangle$ and apply a CNOT from $W$ to $B$. The two paths now carry orthogonal marker states. The marker alone has density $I/2$ for every $z$. The recombined participant has zero $X$ and $Y$ expectations. Applying the marking CNOT a second time **before recombination** restores both expectations. The phase survived in the joint state. More generally, if the branches carry normalized marker states $b_0,b_1$, tracing out the marker after recombination gives $\langle X\rangle+i\langle Y\rangle=z\langle b_0,b_1\rangle$, with the inner product conjugate-linear in its first argument.

Why can an apparatus register a path but fail to read a phase without disturbance? Suppose the same isometry sends each $w_z\otimes a$ to $w_z\otimes a_z$, with unit pointers and the phase convention above. Its preservation law gives

$$
\langle w_z,w_t\rangle\bigl(1-\langle a_z,a_t\rangle\bigr)=0,
\qquad \langle w_z,w_t\rangle=(1+\bar z t)/2.
$$

Along $1,i,-1,-i$ every consecutive overlap is $(1+i)/2$. Hence on each edge $\langle a_z,a_t\rangle=1$ and $\|a_z-a_t\|^2=0$. The three equalities give one common pointer for all four phases. A state-dependent global phase in the unchanged system vector can be absorbed into its pointer without changing the pointer density. This is the usual no-information-without-disturbance argument applied to this experiment.

## What the model says about presence, cognition and clocks

**Presence.** Identifying states that agree on every allowed internal probe defines an operational quotient. In $S\times\{0,1\}$ it identifies $(s,0)$ and $(s,1)$ whenever every probe ignores the bit. In the phase experiment, keeping the calibrated $X,Y$ continuation distinguishes four operational classes. Both observations concern the choice of probes. Carbon’s proposed constitutive candidate reads the extra bit in `isEnactedReflectivePi ub.1 && ub.2` and sets `bridgePremiseSupplied := true`. This supplies the very distinction that would need an independent justification. The project’s constitutive-presence question stays open. [Dark-copy boundary](prop2_dark_copy_resolution.md) · [Three-way verdict](qualia_three_way_verdict.md)

**Embodied, embedded, enacted and extended cognition (4E).** Carbon’s 24-case comparison asks a repair rule to match the supplied target polarity across three fault modes, both polarities and all four input-bit pairs. Repair scores 24/24 and the unrepaired comparison scores 12/24. The existing correction study already tests that difference. In the new proposal the enacted switch returns one of two preset word/count pairs, and the extended switch selects the path-marking circuit. Those switches can serve as controls. Their outputs alone do not establish that each of the four features is necessary for cognition. Ignoring a subsystem in a description takes a partial trace. Marking a path physically changes the joint state and can be reversed. [Continuing-correction study](continuing_correction_and_junction.md)

**Clocks.** One useful counterexample concerns a change of metric data. In units with $c=1$, assign each segment a positive lapse $L$ and impose $\Delta\tau^2+\Delta\ell^2=L^2\Delta t^2$. The moving arm has coordinate increments $(20,12),(20,-12)$ at unit lapse, giving proper times $16+16$. The resting arm has increments $(20,0),(20,0)$. At unit lapse it accumulates $20+20$, and with lapses $1/2,3/4$ it accumulates $10+15$. Both records close in the listed coordinates and satisfy the segment law. Their moving-minus-resting differences are $-8$ and $+7$. Coordinate spans alone lose information when the reporter discards a varying lapse. Within the original unit-lapse model, positive proper time still factors through each coordinate span.

Carbon’s transport code supplies two boost rates and selects one of two stored $S_3$ connections according to whether their difference vanishes. The arithmetic $9/32-49/512=95/512$ agrees with the existing static benchmark. The selector does not construct parallel transport from a metric along the four segments. Geometry-derived spinor transport and its detector response require the compatibility tests in the capstone contract. [Static benchmark](closed_interferometer_and_multi_hinge_regge.md) · [Capstone terms](capstone_contract.md)

## Replay

The source is Gemini Carbon’s supplied *Containerless 4E Enaction and Quantum Bystander Complementarity* (upload SHA-256 `38c90189ac18f0f699b3ba3b1e0c1c63927dc2ea876207a808760427e1c8d057`). Its submitted Lean proof failed at nonnegativity of the zero-dimensional distance. The review module gives the base case explicitly, uses the package’s existing phase type, and computes the gate actions on amplitudes. Run from the repository root with Lean 4.33.0 on the path.

```sh
python experiments/ana_000_to_chalmers/code/python/check_unified_package.py --lean-module experiments/ana_000_to_chalmers/lean4/review/PhaseRecords.lean
```

Five public theorems are checked in `Chalmers.PhaseRecords`: `undisturbed_pointer` (axioms: `propext`, `Quot.sound`), together with `mid_marginals`, `phase_and_path_records`, `fixed_axes_separate`, and `x_alone_collides` (each with empty axiom list). The receipt also records the `ChalmersCore.lean` digest, the negative control replacing the marking CNOT with the identity (rejected by Lean on `phase_and_path_records`), and the exact rational checks of the eight clock segments ($-8$ vs. $+7$) and static boost difference ($9/32 - 49/512 = 95/512$). The results describe the circuit model. No human or hardware measurements enter the result.
