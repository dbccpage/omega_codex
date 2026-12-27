# What would calibrate a clock?

Put three clocks at A, B and C. At each meeting you record how far to shift the next clock's origin relative to yours. Choose an origin correction at A and carry the adjustments around the loop. What correction do you get when you return to A?

| A → B | B → C | C → A | Change on returning to A |
|---:|---:|---:|---:|
| +1/2 | +1/3 | +1/4 | +13/12 |
| +1/2 | +1/3 | −5/6 | 0 |

Start A at a correction of zero. The first row brings you back to A with a correction of 13/12. Each pair can be satisfied separately, but a single origin correction at A cannot take both values. In the second row, the origin corrections A=0, B=1/2 and C=5/6 satisfy all three pairs. Add 10 to all three and every difference still agrees.

**What Lean proved.** On a supplied finite connected graph with rational offsets that reverse sign on reversed edges, a consistent choice of clock offsets exists exactly when every closed walk sums to zero. Any two solutions differ by a common constant. A match between two observers’ readings totals an edge offset only under the stated event-matching rule. All four clock results used here depend on `propext` and `Quot.sound`. Clock proof (`../../../../lean4/WitnessedDifference/ClockComparison.lean`, historical path, not in current tree) · [Compiler receipt](../../../../dag/derivations/06_wdp/clock_comparison/evidence/lean_receipts/clock_comparison.json)

### Which part of a ruler can a cone recover?

On graph paper draw the two lines x=t and x=−t. Mark the point (t,x)=(1,0). Double both coordinates everywhere. Predict what happens to the two lines and to the number t²−x² at the marked point.

| Test | Original | Doubled |
|---|---:|---:|
| Null lines | x=±t | x=±t |
| Marked point | (1,0) | (2,0) |
| Squared interval | 1 | 4 |

There is a positive reconstruction result. **Supply** the rule that the interval has quadratic form At²+Btx+Cx² over the rationals. Vanishing on both null lines forces B=0 and C=−A. Calibrating the reading at (1,0) to one fixes A=1. Only then is the entire rule fixed to t²−x².

Try allowing another kind of rule. The quartic t⁴−x⁴ vanishes on the same lines, has the same sign regions, and reads one at (1,0). Under the supplied normalized rational boost with parameters 5/3 and 4/3, the quadratic value stays one. The quartic becomes 369/81. Agreement on the cone and at the reference point leaves a distinction that this boost detects. All four cited cone results depend on `propext` and `Quot.sound`. Cone proof (`../../../../lean4/WitnessedDifference/ConeIntervalCalibration.lean`, historical path, not in current tree) · [Compiler receipt](../../../../dag/derivations/08_spine/evidence/lean_receipts/wdp_cone_interval_calibration_verification.json)

### Where the clock came from

| Archived experiment | Terms and result |
|---|---|
| `p200_operational_protocols` | Specified readouts on disjoint registers commute. A disturbing readout and causal update provide controls. This supplies a protocol for comparing events. |
| `p201_relational_spacetime` | The fast register gains 2k and the slow register k after k steps. The update law supplies the rates. Seeing their ratio does not determine a unit of physical time. |
| `target_b_dynamics` | A finite tape, fuel and update specify which prefixes can run. Exhaustion can change a continuation and distinct dyadic threads can already disagree at a finite stage. Clock labels need such a history of events to label. |

The per-file register links the experiments and their formal anchors at the pinned revision. Research register (`primitives__omega_codex_eschaton__research_readings__s6_4.json`, historical path, not in current tree)

```mermaid
flowchart LR
    M["Matched events and rational offsets"] --> L["Closed-loop sums"]
    L -->|"all zero on the connected graph"| C["Consistent clocks up to one origin"]
    N["Two rational null lines"] --> F["Family of candidate readings"]
    Q["Quadratic form and unit reference"] --> I["Calibrated interval"]
    F --> I
```

**For cosmology:** this gives a precise reason a cone alone cannot carry a particular clock normalization. The competing readings are defined on an already supplied rational plane. Which measurements two parties could perform and which geometric structure survives a cosmological crossover remain separate physical questions.
