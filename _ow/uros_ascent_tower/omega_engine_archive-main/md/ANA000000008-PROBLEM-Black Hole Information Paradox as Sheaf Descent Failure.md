---
problem_id: ANA000000008
title: "Black Hole Information Paradox as Sheaf Descent Failure"
status: OPEN
lambda_target: Lambda-066
depends_on:
  - Lambda-060 (causal_set.py -- Causal Set Theory)
  - Lambda-058 (quantum_presheaf.py -- Quantum Presheaf)
  - Lambda-063 (consciousness.py -- Cech Cohomology)
  - Lambda-056 (homology.py -- Homological Tear Detector)
substrate: Python 3.11+
references:
  - Hawking, "Particle Creation by Black Holes" (1975)
  - Page, "Information in Black Hole Radiation" (1993)
  - Penrose, "Gravitational Collapse and Space-Time Singularities" (1965)
  - Almheiri, Marolf, Polchinski, Sully, "Black Holes: Complementarity vs. Firewalls" (AMPS 2013)
  - Ryu, Takayanagi, "Holographic Derivation of Entanglement Entropy" (2006)
  - Sorkin, "Causal Sets: Discrete Gravity" (2003)
  - Bombelli, Lee, Meyer, Sorkin, "Spacetime as a Causal Set" (1987)
---

# The Problem: Black Hole Information Paradox as Sheaf Descent Failure

## Prime Directive for Anomalon

> Model a black hole spacetime as a causal set C with a horizon partition
> into exterior E and interior I. Assign a quantum presheaf Q over C.
> The information paradox is the failure of Q to satisfy the descent
> (gluing) condition across the horizon. H^1(C, Q) is the information
> deficit. Unitarity is equivalent to H^1 = 0.

### The Core Question

Given a causal set C partitioned by a horizon into exterior E and
interior I, with quantum presheaf Q: Caus(C)^op -> Hilb:

1. **When does H^1(C, Q) > 0?** (= information paradox = descent failure)
2. **How does H^1 evolve during evaporation?** (= Page curve)
3. **Under what conditions is H^1 = 0 restored?** (= unitarity = resolution)

## Layers

### Layer 1: Black Hole as Causal Set

A black hole spacetime is a causal set (C, <=) with distinguished regions:

- **Exterior E**: Events outside the horizon, causally connected to
  future infinity (i+). An observer at infinity can receive signals from E.
- **Interior I**: Events inside the horizon. No future-directed causal
  curve reaches i+. Once inside, all futures hit the singularity.
- **Horizon H**: The boundary. Events on H are the last surface from
  which outgoing light rays barely escape.
- **Singularity S**: The future boundary of I. All interior causal
  chains terminate here.

Key structural constraint: causal links go E -> I (infalling matter)
but NEVER I -> E (nothing escapes). The horizon is a one-way membrane.

### Layer 2: Quantum Presheaf over Black Hole

Q: Caus(C)^op -> Hilb assigns a finite-dimensional Hilbert space Q(x)
to each event x, with restriction maps (partial traces) for causal links.

- Exterior events: states accessible to distant observer
- Interior events: states behind the horizon
- Horizon events: entangled across the boundary

The information content at event x is the von Neumann entropy:
S(rho_x) = -Tr(rho_x log rho_x)

### Layer 3: Descent Failure = Information Paradox

A sheaf satisfies **descent**: local sections that agree on overlaps
glue uniquely to a global section. For the quantum presheaf:

- Local sections on E describe the exterior quantum state
- Local sections on I describe the interior quantum state
- Descent requires: knowing the state on E and I separately, plus
  the restriction maps, uniquely determines the global state on C

**Hawking's result (1975)**: The radiation emitted by the black hole
is thermal. A thermal state on E is maximally mixed -- it carries
no information about what fell in. The restriction map from C to E
loses information. H^1(C, Q) != 0.

**The paradox**: If a pure state |psi> falls into the BH, the exterior
radiation is mixed (entropy > 0), violating unitarity (pure -> mixed).
This is a **descent failure**: the global pure state cannot be recovered
from the local sections on E and I because the horizon severs the
gluing conditions.

### Layer 4: Page Curve as Cohomological Evolution

Don Page (1993) showed that if black hole evaporation IS unitary,
the entanglement entropy of the radiation must follow a specific curve:

- **Before Page time t_P**: S_rad increases (radiation is thermal,
  H^1 grows, information trapped behind horizon)
- **At Page time**: S_rad = S_BH / 2 (half Bekenstein-Hawking entropy,
  H^1 peaks, maximum information deficit)
- **After Page time**: S_rad decreases (radiation begins encoding
  interior information, H^1 decreases, descent partially restored)
- **At complete evaporation**: S_rad = 0 (all information in radiation,
  H^1 = 0, unitarity restored)

In our formalism: I(t) = H^1(C_t, Q_t) IS the Page curve.

### Layer 5: Discriminator Tests

1. **Eternal BH** (no evaporation): H^1 > 0 forever. Information
   paradox is permanent. Descent never restored.
2. **Evaporating BH** (Hawking radiation): H^1 follows Page curve.
   Descent restored at complete evaporation. Unitarity preserved.
3. **No-horizon spacetime** (flat/deSitter): H^1 = 0 trivially.
   No paradox because no horizon.
4. **Remnant scenario**: H^1 -> small constant > 0. Some information
   permanently trapped in a Planck-scale remnant.
5. **Firewall scenario** (AMPS): H^1 has a discontinuity at horizon.
   The smooth descent failure is replaced by a sharp tear.
