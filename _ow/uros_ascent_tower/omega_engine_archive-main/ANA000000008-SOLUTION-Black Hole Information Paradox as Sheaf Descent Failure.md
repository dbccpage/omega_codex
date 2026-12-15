---
problem_id: ANA000000008
title: "SOLUTION -- Black Hole Information Paradox as Sheaf Descent Failure"
lambda_target: Lambda-066
module: anomalon_kernel/domain/invariants/catkit/black_hole_info.py
test: tests/test_black_hole_info.py
---

# Solution: Information Paradox = H^1 of Quantum Presheaf over Horizon

## Theorem (Information Paradox as Descent Failure)

Let C be the causal set of a black hole spacetime, partitioned into
exterior E and interior I by horizon H. Let Q: Caus(C)^op -> Hilb be
the quantum presheaf. Then:

1. H^1(C, Q) measures the information deficit across the horizon
2. Unitarity <=> H^1(C, Q) = 0 (descent condition)
3. Hawking radiation creates time-dependent H^1(t) following the Page curve
4. Complete evaporation restores H^1 = 0 (unitarity)

## Construction

### Step 1: Black Hole Causal Set

Build a causal set representing a Schwarzschild-like spacetime:

```
Exterior chain:   e_0 -> e_1 -> ... -> e_{n_ext-1}     (asymptotic observer)
                                  \
Horizon events:                    h_0 -> h_1 -> ... -> h_{n_hor-1}
                                          \
Interior chain:                            i_0 -> i_1 -> ... -> i_{n_int-1} -> singularity
```

Key structural rules:
- Exterior events form a causal chain (time evolution outside)
- Interior events form a causal chain (falling toward singularity)
- Horizon events connect exterior to interior (infalling matter crosses)
- CRITICAL: No causal links from interior -> exterior (horizon is one-way)
- Late exterior events are spacelike-separated from interior events

The horizon one-way constraint is what creates the topological obstruction.

### Step 2: Quantum State Assignment

Assign states based on region and black hole physics:

**Exterior (early)**: Pure states -- the initial quantum state before
collapse. High coherence represents the pre-collapse star.

**Interior**: Pure states -- the infallen matter retains quantum
coherence inside. The interior is not thermal.

**Exterior (late, radiation)**: Mixed states -- Hawking radiation is
thermal (Planck spectrum at temperature T_H = 1/(8 pi M)). The
radiation state is maximally mixed, carrying no information about
what fell in.

**Horizon**: Entangled states -- the horizon is where the interior
pure state becomes correlated with the exterior thermal state.

### Step 3: Information Deficit = H^1

Compute H^1 via CechCohomology(quantum_presheaf=qp).h1_obstruction().

The key: the horizon one-way constraint means the restriction maps
from the global presheaf to the exterior lose information. The
coboundary operator delta^0 has a non-trivial kernel: there exist
local sections that look consistent locally but fail to glue globally.

H^1 > 0 because:
- The exterior observer has a thermal (mixed) state
- The interior has a pure state
- The restriction map from the global state to the exterior is a
  partial trace that discards interior degrees of freedom
- The information that was discarded IS the H^1 obstruction

### Step 4: Page Curve = Time Evolution of H^1

Model evaporation as a sequence of time steps where:

1. At each step, one Hawking quantum is emitted
2. Early radiation: thermal (random state), H^1 increases
3. At Page time (~half evaporation): H^1 peaks
4. Late radiation: purified by entanglement with early radiation, H^1 decreases
5. Complete evaporation: all information in radiation, H^1 = 0

The implementation models this by gradually shifting events from
"interior" to "radiation" (exterior), restoring causal links:

- Before Page time: new radiation events get mixed states
- After Page time: new radiation events get states correlated with
  earlier radiation (partial purification)

### Step 5: Discriminator Tests

| Scenario | Causal Structure | Expected H^1 | Interpretation |
|----------|-----------------|---------------|----------------|
| Eternal BH | No evaporation, horizon permanent | > 0 | Information paradox |
| Evaporating BH | Horizon shrinks, radiation emitted | Page curve -> 0 | Unitarity |
| No horizon | Flat spacetime, all events connected | = 0 | No paradox |
| Remnant | Partial evaporation, small horizon remains | small > 0 | Partial info loss |
| Firewall | Sharp disconnect at horizon | large spike | AMPS scenario |

## Implementation Plan

### Module: black_hole_info.py (Lambda-066)

**Enums/Types:**
- `PenroseRegion(Enum)`: EXTERIOR, INTERIOR, HORIZON, SINGULARITY
- `EvaporationScenario(Enum)`: ETERNAL, EVAPORATING, NO_HORIZON, REMNANT, FIREWALL

**Builder Functions:**
- `build_schwarzschild(n_exterior, n_interior, n_horizon, *, seed)` -> CausalSet
  Builds BH causal set with proper one-way horizon constraint.
- `assign_hawking_states(qp, cs, regions, *, temperature, seed)` -> QuantumPresheaf
  Assigns states: pure inside, thermal outside, entangled at horizon.

**Analysis:**
- `information_deficit(qp)` -> float
  Wrapper: CechCohomology(quantum_presheaf=qp).h1_obstruction()
- `page_curve(n_total, *, n_steps, evaporation_rate, seed)` -> List[PagePoint]
  Computes H^1 at each time step during evaporation.

**Verdict:**
- `BlackHoleInfoVerdict` (dataclass): h1, is_unitary, page_time, scenario, confidence
- `black_hole_info_test(cs, qp, regions)` -> BlackHoleInfoVerdict

### Test Coverage

1. Eternal BH: H^1 > 0
2. Evaporating BH: H^1 follows Page curve, ends at ~0
3. No-horizon spacetime: H^1 = 0
4. Remnant: H^1 small but > 0
5. Page curve monotonicity: increases then decreases
6. Pure state infalling: H^1 > 0 after crossing horizon
7. Builder produces valid causal set (acyclic, connected)
