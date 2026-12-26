# Finite clock comparison

The clock graph proves when local comparison records admit a common assignment
of origins. DER-53 contains the first checked Lorentzian kinematics located in
the current DAG and a checked finite geometric precursor to gravity.

## From Unpointed to a clock

| Capability | Supplied presentation or witness |
|---|---|
| Distinction | C2's Unpointed supplies one orbit of a free involution. Choosing an end is an extra admission. Reusing a mark across occurrences is a further identity claim. |
| Succession | A local event carrier and directed succession relation. A `Tick` witnesses a specific registered edge. A path of these edges is one history. Recurrent updates and a nontrivial run have to be supplied. |
| Readout | An `ObserverPacket` gives rational readings. The clock presentation requires readings to increase on registered edges. An agreed unit, calibration and stable rate are further assumptions. |
| Retention | The observer's memory law recovers the stored reading. A witness can preserve the endpoint reports of a tick. Performed and accepted observations carry the packet's separate receipt and evaluator evidence. |
| Matching | A declared record pairs two local events. Coincidence, exchanged signals or another protocol could supply its justification. The model takes these records as data without assuming a global event identity. |

The incidence-identity result separates local noncollapse from occupant
recurrence. Its three-link example shows a different failure of local-to-global
composition. Constrained observer descent builds a pointwise union when
sections already agree, then checks target admissibility. Clock comparison
instead allows a separate additive correction for each local reading scale.
Pairwise solvability by independently chosen corrections supplies no agreement
at the shared clock. Sources are [Unpointed](../../../../fm/lean/Aleph/0.0.2.5.0.UnnamedStructure.lean),
[Unpointed registration](../../08_spine/unnamed_structure/record/registration.md),
[incidence identity](../../09_information/incidence_identity.md),
[retention](../../../../lean4/WitnessedDifference/Observer.lean),
[observer descent](../../../../fm/lean/Math/WitnessedDifference/ObserverDescent.lean)
and [finite contextual gluing](../../08_spine/unnamed_structure/record/C4/report.md).

## The finite result

Admit a nonempty finite connected graph with a root. Each comparison has a
reverse and a rational offset of opposite sign. The model stores one offset
per ordered pair. Repeated records for a pair can be aggregated when they
give the same offset. The readings share a unit and the offsets are treated
as constant. A comparison edge relates reports and can be reversed.
Succession within one clock remains directed.

For a match from `a` to `b` with readings `r_a` and `r_b`, let
`d(a,b) = r_a - r_b`. Corrected readings agree exactly when
`d(a,b) = p(b) - p(a)`. The Lean module proves this equivalence for a full
family of declared matches. A potential `p` exists exactly when all closed
walks have sum zero. Necessity reuses the typed path telescope. For
sufficiency, sum each root path, then close the walk formed by a root path
to `a`, the edge `a → b`, and the reverse root path from `b`. This
forces the edge equation. Any two potentials differ by a constant and
adding a common constant gives another potential. The finite proof takes
each root path's existence in `Prop` and uses finite selection into `Prop`.
Sources are [Succession](../../../../lean4/WitnessedDifference/Succession.lean),
[root gauge normalization](../../../../lean4/WitnessedDifference/RootGaugeNormalization.lean)
and [chapter 7](../../../../code/rust/wdp/chapters/ch07_duration_clocks.rs).
The existing observer holonomy criterion likewise glues root choices fixed by
closed transports. For offset comparisons, transport is addition by the stored
offset, and a rational translation fixes a reading exactly when it adds zero.
The clock proof reuses the typed path duration laws directly.
[Observer holonomy](../../../../fm/lean/Math/WitnessedDifference/NaturalSectionHolonomy.lean#L257)

An independent shift `k(v)` in the raw reading of each clock changes its
offset to `d(a,b)+k(a)-k(b)` and the correction to `p(v)-k(v)`. Only the
endpoint shifts survive on a walk. Closed sums and existence of a correction
are invariant. A nonzero closed sum certifies inconsistency.

| Match | Left reading | Right reading | Offset |
|---|---:|---:|---:|
| A → B | 1/2 | 0 | 1/2 |
| B → C | 4/3 | 1 | 1/3 |
| C → A | 5/4 | 1 | 1/4 |

Take the comparison events in the order AB, BC, CA. Each clock's readings
advance in this order, so the local succession data admit a common event
order. Each pair can set its left correction to zero and its right correction
to the offset. The first two records together allow corrections
`(0, 1/2, 5/6)`. The third record then has residual `13/12`, which is also the
closed sum. Both Lean and Rust compute that value exactly.

## Where relativity enters

**Special relativity.** TFQ-0550 and TFQ-0551 supply typed succession and
additive paths. The first checked Lorentzian kinematics located in the
current DAG is DER-53's cleared-denominator Minkowski interval and light-cone
calibration. With the same raw tick and spatial counts, the checked causal
class changes when the admitted spacing ratio changes. IMG-02 still lists
the observer-window and local-clock construction as planned. A physical
claim also needs a common invariant signal speed, a physically justified
calibration and a Lorentzian interval law. Sources are
[DER-53](../../../../dag/derivations/06_wdp/der_53_wdp_discrete_gauss_bonnet_and_regge_curvature_split.md),
[its Lean statements](../../../../fm/lean/Math/WitnessedDifference/DiscreteGaussBonnet.lean)
and [IMG-02](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#img-02).

A **reference frame** would be a calibrated finite family of reference
histories with a rule for assigning time and spatial coordinates to events.
An inertial frame needs a criterion for inertial histories, common clock
and ruler units, and a protocol for coordinating remote readings. To compare
inertial frames, supply coordinate maps that preserve the calibrated interval
and time orientation. Assigning origins using the theorem above solves only
the declared offset equations.

**Proper time** would be the elapsed reading of an ideal calibrated clock
carried along a stated history. With a declared finite Minkowski clock law
and `c = 1`, take the positive interval root of each future timelike leg
and add those leg durations. Between `(t,x) = (0,0)` and `(10,0)`, the
direct leg has elapsed time `10`. Via `(5,3)`, each leg has squared
interval `25-9=16`, giving `4+4=8`. The paths have the same coordinate-time
endpoint difference. The rational boost
`(t',x')=((5t-3x)/4,(5x-3t)/4)` preserves `t²-x²` and sends a
simultaneous separation `(0,4)` to `(-3,5)`. The Rust control checks that
instance and the elapsed sums. These data are rational. For arbitrary
rational timelike displacements, interval roots can require a larger exact
scalar representation or a restriction on admissible legs.

**General relativity.** DER-53 also separates additive cochain curvature
from metric Regge deficits and checks combinatorial Gauss–Bonnet for
declared triangulated surfaces. TFQ-0682 checks an algebraic Bianchi identity
for a finite restriction system under a linearity premise. IMG-08 plans the
physical step to dynamical 3D/4D simplicial geometry and a discrete Regge
action. A finite gravitational theory still needs local Lorentzian metric
data, metric-compatible frame transport, geometric curvature, dynamics
with boundary and matter assumptions, and a clock and free-fall law tied to
the resulting geometry. Those premises can be stated before any continuum
reconstruction. Sources are
[TFQ-0682](../../../../dag/derivations/03_finite_obstruction/tfq_0682_discrete_regge_bianchi_identity_and_flat_system.md),
[chapter 16](../../../../code/rust/wdp/chapters/ch16_spatial_curvature.rs)
and [IMG-08](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#img-08).

## Verification

```powershell
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.ClockComparison --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test port_wdp clock_comparison::
```

The [Lean receipt](evidence/lean_receipts/clock_comparison.json) binds the
[module](../../../../lean4/WitnessedDifference/ClockComparison.lean), its project
imports and theorem axioms. The [Rust receipt](evidence/rust_verification.json) binds
the [exact witness](../../../../code/rust/tests/port/wdp/clock_comparison.rs) and its inputs.
The clock uses Omega Codex's existing rational quotient of integer fractions
with positive denominators. The Lean axiom census records dependencies within
`propext` and `Quot.sound`. The root-path argument uses finite selection into a
proposition. The Rust witness uses exact `BigRational` arithmetic.
