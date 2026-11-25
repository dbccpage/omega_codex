# prose bundle for loose/experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Synthesis_Reassessment.md

Part 1. Unique sources: 1.

## `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Synthesis_Reassessment.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Synthesis_Reassessment.md`
- sha256: `cbdf811b126e0ec792a3069a3422dbed1978e65be5d97181a5ec68dc5140d505`
- words: 3068
- also_byte_identical:
  - `experiments/chalmers_gr_sr_qm_qualia_review/Omega_Codex_DAG_Review_Receipts/Omega_Codex_DAG_Synthesis_Reassessment.md`

```markdown
# Omega Codex: reassessment from the full derivation DAG

**Review date:** 25 November 2026  
**Purpose:** Reassess whether the full project supports a stronger route toward QM, SR, GR and presence than the earlier recommendation to pursue SD-08D with an admissible carrier.

## Judgment

The full DAG supports a materially stronger assessment than the Chalmers packet alone. It contains substantial reconstruction mathematics, actual transport/interference identities, constraints on reversible mixing, and a local metric-to-holonomy-to-interference construction. Recommending another admissibility wrapper as the main next advance would overlook existing work.

The strongest warranted claim is:

> Omega Codex has a substantial mathematical reconstruction program with several exact connections between operational sufficiency, quantum readout, phase transport and finite geometry. It has not yet shown that one common set of physical dynamics determines the quantum, Lorentzian, gravitational and phenomenal sectors together.

I would continue a focused integration effort. I would stop treating extra obstruction examples, conjunction theorems or larger records of independently supplied fields as progress toward physical unification. The next result should remove independent choices or classify the freedom that genuinely remains.

This reassessment does not retract the earlier local correctness findings in the original twelve Lean files. New modules can repair or supersede a witness; they do not change what the earlier theorem proved about its original report map.

## Evidence and verification scope

The supplied derivation_dag.json contains 4,796 nodes and 11,216 edges. I independently checked uniqueness of node IDs, existence of edge endpoints, and acyclicity. Those structural checks pass.

Actual node counts are 2,095 DERIVED, 2,691 OWED, and 10 IMAGINED. The OWED bucket includes 1,279 records marked DISCHARGED_PROOF_OBLIGATION; bucket membership is therefore not the number of unsolved problems. The narrative claim_hygiene_scope still gives an older total of 4,790 nodes and 2,089 derived results. Counts are bookkeeping, not a measure of scientific proximity.

I read selected actual source files from dbccpage/omega_codex at commit **835c7d2c4e58903c33e70ae1f4286d9631b033dc**, including the metric, timelike, Čech, dyadic and refinement modules, their documentation, and the quantum selection/path modules. The fetched-source manifest binds the inspected copies to Git blob hashes. This is a targeted audit, not an independent replay of the entire repository.

For the strongest quantum reconstruction link, I independently compiled:

1. AdditiveTensorCompletion.
2. DaggerObserverPairing.
3. FiniteHermitianization.
4. GaussianQuadraticSelector.

All four compiled with Lean 4.33.0 and no diagnostics. All 86 receipt-listed selector theorems were audited with #print axioms. Only propext and Quot.sound occur; neither sorryAx nor Classical.choice occurs. Seven private declarations were audited inside a copy of the source. All four original sources match their upstream receipt hashes.

The selector SHA-256 is **41f826dd0689839078b694b84c470d0dee56b830af63afaca05129c722246da3**. The attached DAG inventory already lists its 86-theorem receipt, although the DER-12310 node prose understates some of its content.

The receipt bundle accompanying this report contains the supplied DAG and subject TSV, selected source copies, integrity results, source hashes, and the independent selector replay evidence.

## 1. The strongest reconstruction result deserves to lead the assessment

DER-12310 points to GaussianQuadraticSelector.lean. Its theorem **cyclic_c4_forces_isotropic** is stronger than merely checking that the usual Born expression works.

Let four arbitrary rational-valued functions on Gaussian integers define a separable total readout,

\[
R(z_0,z_1,z_2,z_3)=\sum_{j=0}^{3}u_j(z_j).
\]

Suppose each function is zero at zero and nonnegative, the total is nontrivial, and one common scale preserves the total under the specified four-sector cyclic Fourier transform for every input:

\[
R(F_4z)=cR(z).
\]

The theorem proves precisely

\[
c=4,\qquad
u_j(m+in)=A(m^2+n^2)
\]

for every sector and one common rational \(A>0\).

Quadraticity, equal sector weights and a separate quarter-turn invariance condition are conclusions rather than prior assumptions. The quarter-turn operation is part of the supplied transform. The normalized transform is \(F_4/2\), whose entries lie in \(\mathbb Q(i)\).

This is meaningful reconstruction: a broad family of candidate readouts is reduced to a specific form. It is substantially stronger than storing a quantum score in a record.

The remaining terms matter. The Gaussian-integer carrier, the mixing operation, universal weight preservation and additivity across separate sectors are supplied. The theorem does not independently establish that physical alternatives implement those operations, or that the readout is an observed frequency. DER-14601 supplies an additional dephasing/calibration characterization, with explicit countermodels for omitted conditions.

These terms do not make the result worthless. Scientific reconstructions normally state principles and derive their consequences. For comparison, Chiribella, D’Ariano and Perinotti reconstruct quantum theory from explicit informational postulates, including purification. The important question is whether a principle independently restricts alternatives and whether the intended system satisfies it—not whether the word “assumption” appears. [External source: Informational derivation of Quantum Theory](https://arxiv.org/abs/1011.6451).

The DAG also identifies meaningful failures. OWE-10300 and DER-12302 say that simple reversible recoding, finite carriers, normalization and disjoint additivity do not by themselves force universal mixing invariance. DER-12308 separates inner independence from several other tempting substitutes.

**Source:** [GaussianQuadraticSelector.lean](https://github.com/dbccpage/omega_codex/blob/835c7d2c4e58903c33e70ae1f4286d9631b033dc/lean4/WitnessedDifference/GaussianQuadraticSelector.lean), DER-12310, DER-12308 and DER-14601 in the supplied DAG.

## 2. There is already a substantive connection between phase, transport and continuation

Several existing results jointly explain why a coarse report can fail to be a sufficient state for future operations.

| Existing nodes | Earned mathematical result | Significance for synthesis |
|---|---|---|
| DER-35 / DER-36 | Greatest report-respecting bisimulation and all-word forward-compatible relations; refinement reaches the appropriate relation under the stated conditions. | A principled way to define what must be retained to support future behavior. |
| DER-263 | A phase-blind norm report descends through a linear map exactly under the stated row-sparsity condition; mixing gives explicit failures of descent and population-kernel composition. | Coherence becomes information demanded by future interventions, not an ornamental hidden label. |
| DER-14500 / DER-14602 | Relative phases of paths equal closed-loop phase tallies; cohomologous changes preserve loop phase; quadratic middle sums instantiate the path construction. | An actual algebraic connection between interference and transport. |
| DER-14702 | A scalar nearest-neighbor unitary walk on the stated periodic carrier reduces to a single branch and has zero step-graph cycle rank; a two-component Pythagorean unitary walk mixes and supports an interference cycle. | A restriction on candidate dynamics, with a constructive alternative. |
| DER-14701 / DER-15009 | Nonabelian commutator curvature can vanish under every relevant abelian shadow; some proposed translations lose observable distinctions. | A simple scalar obstruction cannot automatically unify all sectors faithfully. |
| DER-44992 | Finite aggregation composes over Boolean, natural, signed and Gaussian weights; cancellation breaks support preservation; aggregation differs from fibre-constant descent. | A useful shared algebra whose coefficient choices still have to be justified. |

DER-263 gives a particularly transparent example. The inputs \((1,1)\) and \((1,-1)\) have identical componentwise squared reports. Under Hadamard mixing they become \((2,0)\) and \((0,2)\), with different squared outputs. Thus the initial population report is not sufficient for the allowed continuation.

A related failure occurs when nonabelian transport is compressed to an abelian number: later compositions can reveal information the compressed report discarded.

This shared mechanism is stronger than a verbal resemblance. It does not establish that quantum phase, gravitational holonomy and retained experiential history are the same object. The next construction has to specify their relationship and preserve the distinctions these counterexamples require.

**Sources:** supplied DAG entries; [QuadraticPathHolonomy.lean](https://github.com/dbccpage/omega_codex/blob/835c7d2c4e58903c33e70ae1f4286d9631b033dc/lean4/WitnessedDifference/QuadraticPathHolonomy.lean); [ScalarWalkStepCohomology.lean](https://github.com/dbccpage/omega_codex/blob/835c7d2c4e58903c33e70ae1f4286d9631b033dc/lean4/WitnessedDifference/ScalarWalkStepCohomology.lean).

## 3. SD-08D has already advanced beyond the packet I first reviewed

### Valid timelike junctions

DER-16573, ValidTimelikeJunction.lean, replaces the earlier invalid SR witness with valid timelike legs and exhibits proper-time differences of \(-16\) and \(0\) after different junction pairings.

The report is an unordered leg bag. That change is essential: the earlier result that positive proper time is determined by each ordered valid leg’s displacement remains true. The new result shows that forgetting incidence/pairing can lose an observable even when every individual leg is valid.

### Metric-induced transport and a quantum readout

DER-16574, MetricInducedReggeHolonomy.lean, makes a more substantial advance.

Its sectors carry actual squared edge lengths, Gram/Schur normal data and certified rational sine/cosine values. Its hinge stars require cyclic compatibility of the six squared edges on every shared tetrahedral face. A five-sector asymmetric impostor fails those checks; a compatible alternating four-sector construction passes.

The resulting rotations are constrained by metric data. The module constructs a flat case with

\[
p_+=1
\]

and a curved case with

\[
R_{22}=\frac{277729}{390625},\qquad
p_+=\frac{334177}{390625}\approx0.85549.
\]

They share the declared coarse report but differ in metric-induced holonomy and the defined interference readout.

This earns a real local chain:

\[
\text{metric data}\longrightarrow
\text{constrained transport}\longrightarrow
\text{interference readout}.
\]

It is substantially more than an unconstrained connection field. The previous recommendation should acknowledge that this work already exists.

However, several exact joins are still absent.

**The timelike arms and hinge metrics are separate inputs.** MetricSimplexArmLoop stores four LorentzArm records and a separate list of MetricHingeStar values. Its validity predicate checks the arm equations and the star conditions independently. It does not derive the arm intervals from the geometry defining the stars. The stars use Euclidean \(SO(4,\mathbb Q)\); the arm records satisfy a separate \(1+1\)-dimensional Lorentzian equation.

**Local star compatibility is not yet global multi-hinge compatibility.** Different stars are multiplied in a shared matrix frame, but the carrier contains no single simplicial complex with a shared global edge map locating all stars and arms. This is a direct application of the project’s own warning that locally valid pieces need not form one globally valid object.

**The readout is still defined at this interface.** The module sets

\[
4p_+=2+2\,\operatorname{Re}(\mathrm{phase})\,R_{22}.
\]

It does not instantiate the upstream reconstruction theorem to derive this readout from one common prepared state, transport and measurement construction.

**Clock calibration is explicit.** Phase is the proper-time difference times clockRate, reduced to quarter turns. Changing the rate from 2 to 1 leaves the flat loop valid but changes its readout from \(p_+=1\) to \(p_+=0\). A calibratable frequency is a legitimate physical parameter; the important question is whether remaining freedom is controlled by a common law or consists of arbitrary independent choices.

**The present gauge implementation leaves the admissible subtype.** validPyth requires assignedOverride = none, while regauge always sets assignedOverride to some conjugated matrix. Therefore no regauged record satisfies that predicate. The conjugation identities remain correct on the ambient type, but they do not establish an action preserving admissible geometry. Full frame covariance should also transform the preparation and detector rather than keep \(e_2\) fixed and restrict all gauges to its stabilizer.

These are concrete integration problems. They are a more informative next focus than another coarse-report collision.

Quantum-clock proposals already relate proper time to interference visibility. Consequently, even a successful finite reconstruction of such a relation would need careful positioning: it could be a valuable derivation or formal realization without constituting a completed quantum theory of gravity. [External source: Zych et al., Quantum interferometric visibility as a witness of general relativistic proper time](https://arxiv.org/abs/1105.4531).

**Sources:** [ValidTimelikeJunction.lean](https://github.com/dbccpage/omega_codex/blob/835c7d2c4e58903c33e70ae1f4286d9631b033dc/lean4/WitnessedDifference/ValidTimelikeJunction.lean); [MetricInducedReggeHolonomy.lean](https://github.com/dbccpage/omega_codex/blob/835c7d2c4e58903c33e70ae1f4286d9631b033dc/lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean).

## 4. Some advertised bridges still bundle independent results

The headline cech_to_holonomy_bridge in DER-16576 proves a conjunction of separate facts:

- A C5 marginal collision and stabilizer separation.
- A separately constructed nonzero Z2 parity class.
- A numerical CH-07 inequality.
- Nontrivial S3 loop holonomy under regauging.
- The inability of specified abelian shadows to detect a commutator.

The proof assembles existing lemmas. It does not construct a map taking the C5 quantum state or CH-07 amplitudes to the geometric connection. Its C5 parity target is separately hardcoded.

This is a valid joint theorem and a useful obstruction comparison. It does not yet provide the shared operator, coefficient object or physical dependence the synthesis needs.

The abelian-detector obstruction is especially useful: it excludes a tempting oversimplification. A common Boolean verdict or scalar class will not faithfully preserve every distinction.

**Source:** [CechToHolonomyBridge.lean](https://github.com/dbccpage/omega_codex/blob/835c7d2c4e58903c33e70ae1f4286d9631b033dc/lean4/WitnessedDifference/CechToHolonomyBridge.lean), theorem cech_to_holonomy_bridge.

## 5. Presence has a stronger operational theory here, but its constitutive question remains

The most solid presence-adjacent results concern occurrence records, continuing correction, memory, accessible distinctions and testimony.

DER-15022 proves exact continuation-recovery and supplementary-channel bounds. DER-16577 proves a two-observer coordination result on stipulated histories: the relevant missing information has four possibilities, requiring an extra alphabet of at least four values, and the sealed packet supplies it.

That is a concrete information theorem. It is not evidence that an unobservable dark label is phenomenal presence.

In DyadicEncounterHandover.lean, the stalk target contains independently stored darkA and darkB fields. The public and sealed reports ignore them. Changing those fields therefore gives equal reports and different stalk outputs by construction.

The exact conclusion is conditional:

> If such independent labels are admissible and no allowed physical operation observes them, those labels are not determined by the physical reports.

This does not prove that actual zombies are metaphysically possible. An identity theory could reject the independent extension. But the restriction would need independent justification; defining admissibility to enforce the desired presence assignment would not explain it.

The larger operational research program remains useful. It can characterize what a system must retain to sustain correction, agency or coordination. It cannot silently equate that characterization with phenomenal experience.

The documentation’s “0/16” public score is also too easy to misread. The source proves that every proposed decoder fails somewhere, not that each decoder makes zero correct predictions on all sixteen histories.

**Sources:** DER-35, DER-36, DER-15022, DER-16571; [DyadicEncounterHandover.lean](https://github.com/dbccpage/omega_codex/blob/835c7d2c4e58903c33e70ae1f4286d9631b033dc/lean4/WitnessedDifference/DyadicEncounterHandover.lean).

## 6. Correctness issues in the DAG affect what can be inferred from it

These issues concern source-to-claim fidelity, not failures of Lean’s kernel.

### Some derivation edges point to the wrong content

The edge from DER-16565 into DER-16575 claims to supply S3, mRefl and enacted-carrier primitives. The actual DER-16565 node is rational multiplicative inverse. An edge from DER-16569 claims a Prop. 2 dark-copy bridge; the actual node is an absolute-value recursion on integer lists. Similar stale references occur around DER-16573 and DER-16574.

Acyclicity does not detect this. Graph reachability cannot be taken as proof of a claimed derivation until the endpoint’s module and theorem match the edge annotation.

### “Discharged” conflates differently sized claims

OWE-10705 is marked discharged after adding a declared source to a fixed-angle box action. That is narrower than deriving matter backreaction from the same quantum/metric dynamics.

OWE-10706 is marked discharged via dyadic parent/octant and volume conservation. That is narrower than convergence to a smooth metric and gravitational dynamics.

OWE-11004 is marked discharged by testimony criteria, while later modules explicitly preserve the constitutive phenomenal gap.

Each narrow result may be correct. Separate obligations or explicit residual obligations are needed to prevent a status label from suggesting the larger problem is solved.

### One selector summary overstates its finite-probe theorem

DER-12310 describes no_finite_pair_list_forces_square as if it supplied a single anisotropic quadratic form preserving mixing globally while passing arbitrary finite probes. The actual theorem supplies a piecewise readout equal to the square inside a sufficiently large inspected window and twice the square outside it. It preserves the required equations on the listed probes.

The theorem is sound. The TSV describes it more accurately than the DAG prose. It cannot support a blanket claim that finitely many probes never identify the readout within a justified finite-dimensional quadratic family.

### Terms and document versions are not fully synchronized

DER-16574’s source names metric, interval, rotation, orientation/gluing and clock-calibration terms; its DAG holds_on only lists the Lean host. Some of these are represented as typed data and proof fields rather than custom logical axioms. That distinction is legitimate, but it must be visible in a physical-reconstruction account.

The design document also describes a common complex and shared edge assignment that are not in the implemented carrier, and still contains a statement that target modules are unimplemented even though they exist.

## 7. The stronger next milestone

A useful next milestone is:

> Construct and classify one admissible family in which the same finite geometric and operational data determine clock accumulation, transport and the selected quantum readout; prove that the relevant composition, gluing and frame changes stay inside that family.

This is an integration theorem with a physical consequence, not another universal obstruction interface.

The existing pieces are substantial:

- DER-12310 supplies the reconstructed quadratic readout.
- DER-14602 supplies path composition and relative-loop phase.
- DER-14702 supplies a mixing reversible update.
- DER-14700 supplies an exact account of what cone structure does and does not determine about a Lorentz interval.
- DER-16574 supplies metric-constrained local transport.
- DER-35/36 and DER-263 identify what state information allowed continuations must retain.
- DER-15011 and DER-348 provide potential metric-variation and conservation ingredients, with their scope explicitly limited.

The central test should ask whether the joint observable data can vary independently. For a stated family, define the joint record of clock differences, transport, interference and continuation behavior. Prove that it lies in a constrained subset of the Cartesian product of the independently allowed sector records. A calibration is acceptable; an arbitrary new field for each desired output is not explanatory progress.

There are two valuable outcomes:

1. **A successful constrained family:** after an explicit finite list of calibration parameters is fixed, changing geometry forces a specified joint change in clock/transport/interference behavior. The readout comes from the same state/operator construction.
2. **A scoped independence theorem:** the currently admitted terms still permit inequivalent joint behaviors, identifying precisely the missing coupling law. This should add information beyond DER-343 and DER-11504, which already expose phase-character and unit freedom.

For dynamical GR, a subsequent essential requirement is to derive the matter source from that same matter/quantum construction. Schematically, a model of

\[
S_{\mathrm{tot}}(\ell,\psi)
=S_{\mathrm{geom}}(\ell)+S_{\mathrm{matter}}(\ell,\psi)
\]

should obtain its finite metric-variation equation from both terms. Naming an independently supplied \(J\) a stress-energy source does not establish this coupling.

Do not require a fixed finite set of coordinate points to be invariant under every nontrivial boost. DER-15030 already excludes that kind of closure in its stated rational setting. Covariance should be expressed between presentations or appropriate carriers.

Presence should remain connected through the operational continuation results. A constitutive phenomenal claim needs its own independently justified identification principle; it is not automatically delivered by successful physical coupling.

## Decision

The full DAG gives a reason to continue a focused synthesis attempt. It does not give a basis for claiming that a complete QM–SR–GR–qualia synthesis is close, or for assigning a percentage of completion.

The project has already earned more than a collection of metaphors. Its most promising work selects readouts, excludes candidate dynamics, preserves distinctions under composition, and derives transport from local metric data.

The progress criterion should now be **fewer independent physical choices and a new joint constraint**. If the next integration attempt only adds another record of independent fields, a renamed obstruction, or a theorem that conjoins existing results, freeze the stronger unification claim. Preserve the mathematical results for what they establish. If it instead produces a shared admissible model with a cross-domain relation and explicit remaining parameters, it has crossed a meaningful next threshold.


```
