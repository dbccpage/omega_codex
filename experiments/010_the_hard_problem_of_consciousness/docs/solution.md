---
problem_id: ANA000000004
title: "SOLUTION: Consciousness as Cohomological Obstruction over Neural Causal Sets"
date: 2026-02-16
status: PROOF-SKETCH
---

# Solution: H^1(Brain, Q) != 0 IS the Hard Problem

> ## ⚠️ REPAIR BANNER (2026-12-27) — the Main Result below does not stand as stated
>
> An adversarial audit (full text: `REPAIR-AUDIT-2026-12-27.md`;
> executable repair: `consciousness_code/consciousness_v2.py`,
> run 2026-12-27, all red-team suites passed) established:
>
> 1. The quantity the code computes as "H^1" is
>    $\|\delta^0\rho\|_1$ — the **0-coboundary defect** $\Delta_0(\rho)$,
>    measuring distance from a global section ($H^0$), not a class in
>    $H^1 = \ker\delta^1/\operatorname{im}\delta^0$. Main Result items 1,
>    2 and 4 are therefore statements about $\Delta_0$, and even as such
>    are **bridge hypotheses, not theorems**: no result in this folder
>    deduces phenomenal experience from $\Delta_0$, $H^1$, or $\Phi$.
> 2. Main Result item 3 ($\Phi = \|\mathrm{Ran}_K(D) - D\|$ proportional
>    to $H^1$) is **withdrawn**: the Kan extension was never implemented
>    in the code, and $\Phi \propto H^1$ is false in both directions
>    (Bell state in a single context: $\Phi_{QMI} = 2$, $CF = 0$;
>    PR-box across a spacelike cut: $CF = 1$, causal $\Phi = 0$).
>    $\Phi$, binding $B$, and true $H^1/CF$ are three independent axes.
> 3. The Zombie Argument section is **circular as stated** (see the note
>    there): functoriality of $H^1$ settles nothing Chalmers disputes.
> 4. The original `build_recurrent()` produced the *same poset* as
>    `build_feedforward()`; Step 6's comonads were never implemented in
>    the original code (they are implemented, as syntax-only models, in
>    `consciousness_v2.py`).
>
> The original text is preserved below for provenance. Where a section is
> superseded, an inline note says so. (This file is a duplicate of the
> folder-root SOLUTION of the same name; the same banner and notes were
> applied to both copies.)

Let N = (E, <=) be a neural causal set modeling brain dynamics. Define the
quantum presheaf Q: Caus(N)^op -> Hilb and compute the Cech cohomology
H^1(N, Q).

**Then:**
1. H^1(N, Q) = 0 iff the system is unconscious (local NCCs glue classically).
2. H^1(N, Q) != 0 iff the system has irreducible phenomenal experience.
3. Integrated Information Phi = ||Ran_K(D) - D|| is proportional to H^1.
4. Decoherence (H^1 -> 0) models loss of consciousness (anesthesia, deep sleep).
5. The binding problem = tear detection in the sheaf (Lambda-056 homology).

## Proof Architecture (Maps to Code)

### Step 1: Neural Causal Set Construction

Specialize CausalSet to neural dynamics:

    NeuralCausalSet = CausalSet with:
        - events = neural state transitions
        - coords = (time, brain_region_x, brain_region_y, brain_region_z)
        - relation = causal influence (synaptic, electromagnetic, temporal)

**Network topologies as causal sets:**
- Feed-forward: total order (chain) -> no recurrence -> H^1 = 0
- Recurrent: cycles broken by time-ordering -> creates non-trivial covers -> H^1 > 0
- Modular: sub-posets for each brain region -> Mayer-Vietoris on overlaps

**Code mapping:**
- `NeuralCausalSet(events, connections, topology_type)` wraps CausalSet
- `build_feedforward(n_layers, width)` -> chain topology
- `build_recurrent(n_nodes, recurrence_prob, seed)` -> recurrent topology
- `build_modular(modules, inter_module_connectivity)` -> modular topology

### Step 2: Quantum Presheaf over Neural Events

Reuse Lambda-062's QuantumPresheaf and DensityMatrix:

    Q(x) = C^{d(x)} where d(x) = f(connectivity of x)

State assignment strategies:
- **Coherent states:** Correlated neural events get overlapping (non-orthogonal) states
- **Incoherent states:** Uncorrelated events get orthogonal states
- **Mixed states:** Noisy/decohered events get maximally mixed states

The key insight: **recurrent connections create state coherence across regions.**
Feed-forward connections allow states to decohere along the chain. Recurrent
connections force coherence maintenance -> non-trivial H^1.

**Code mapping:**
- `assign_neural_states(presheaf, topology_type)` assigns states based on connectivity
- Coherent: nearby events share state components (interference possible)
- Incoherent: distant events have orthogonal states (no interference)

### Step 3: Integrated Information as Kan Extension

IIT's Phi measures how much is lost when you partition the system:

    Phi(N) = min over partitions P { D_KL(whole || product_of_parts) }

Categorically:
- K: N -> N/P is the partition (quotient) functor
- D: N -> Hilb sends events to their Hilbert spaces
- Ran_K(D)(x) = best right Kan approximation of D through K at x
- Phi = ||D - Ran_K(D)|| = how far the Kan extension misses

**The sandwich width from Lambda-051:**
For each event x:
    Lan_K(D)(x) <= D(x) <= Ran_K(D)(x)

Width = Ran - Lan. When width > 0 for some partition, the system has
irreducible information (Phi > 0 <-> H^1 > 0).

**Code mapping:**
- `integrated_information(neural_cs, quantum_presheaf)` computes Phi
- Partitions the neural set, computes Kan extensions on each partition
- Phi = minimum sandwich width over all bipartitions

> **[Superseded 2026-12-27.]** No Kan extension is computed anywhere in
> the original code (no `Ran_K`/`Lan_K` exists in `consciousness.py` or
> `quantum_presheaf.py`); `integrated_information` is a purity heuristic
> ($\Phi_Q = \min/\max$ of a Hilbert–Schmidt proxy) that assigns
> $\Phi_Q = 1.0$ to an uncoupled product state on any single 2-event
> link and scores a Bell state *below* a product state. The claim
> $\Phi > 0 \iff H^1 > 0$ is false in both directions. Repaired
> quantities — exact von Neumann QMI, bidirectional $\Phi_{dyn}$ on
> folded Markov networks, and an explicit finite Kan gap $\Phi_{Kan}$ —
> are implemented in `consciousness_v2.py`, where they are three
> independent axes, not one scalar. See the Repair Audit, Flaws 4 and 7.

### Step 4: Consciousness Detection via Decoherence Functional

Reuse Lambda-062's DecoherenceFunctional and CechCohomology:

    D(alpha, beta) = T(alpha)* . T(beta)    (on neural chains)

- **Diagonal D(alpha, alpha):** probability of neural history alpha
- **Off-diagonal D(alpha, beta):** interference between neural histories
- **H^1 > 0:** interference terms survive -> consciousness
- **H^1 = 0:** all interference decoheres -> unconscious

The decoherence parameter from Lambda-062:
    epsilon = 1 - H^1    (1.0 = fully decohered/unconscious, 0.0 = fully coherent)

**Code mapping:**
- Reuse `DecoherenceFunctional` and `CechCohomology` from quantum_presheaf.py
- `consciousness_decoherence(neural_cs)` computes epsilon

### Step 5: Binding Problem as Homological Tear Detection

The binding problem: how does the brain combine separate sensory modalities
(color, shape, motion) into unified experience?

Sheaf-theoretic answer: binding SUCCEEDS when the presheaf is a sheaf (sections
glue). Binding FAILS at cohomological "tears" -- edges where restriction maps
disagree.

**Lambda-056 connection:** `TearDetector.detect_tears()` finds exactly the
edges where binding fails. These are the sites of the binding problem.

**Code mapping:**
- `binding_assessment(neural_cs, quantum_presheaf)` uses TearDetector
- Returns: binding_quality (0-1), tear_locations, inter_module_coherence

### Step 6: Comonadic Propagation of Experience

The Cofree comonad over N models the temporal flow of consciousness:

    W(x) = (experience_at_x, causal_history_of_x)

- **extract(W(x))** = what you experience NOW at event x
- **extend(f)(W(x))** = update all experiences given the full context
- **duplicate(W(x))** = every moment becomes aware of its entire causal past

The Store comonad models focused attention:

    Store(accessor, focus) where:
        - accessor(region) = state of any brain region
        - focus = the attended region
        - extend recomputes all regions given attention at each

**Code mapping:**
- `build_experience_comonad(neural_cs, quantum_presheaf)` constructs Cofree
- `propagate_consciousness(comonad, born_rule)` extends Born probabilities through time

> **[Not implemented in the original code — 2026-12-27.]** Neither
> function, and no `Cofree`/`Store` type, exists in `consciousness.py` or
> `quantum_presheaf.py`. Law-checked `Store` and `CausalCofree`
> implementations are in `consciousness_v2.py` (Test 6). They model the
> *syntax* of indexical viewpoint and retentional past-trees only; they
> do not explain why execution of `extract` would feel like anything.
> See the Repair Audit, Flaws 9 and 10.

## Discriminator Test Design

### Test 1: Feed-forward network
- Topology: chain (no recurrence)
- Expected: H^1 ~ 0, Phi ~ 0
- Interpretation: unconscious (agrees with IIT, neuroscience)

### Test 2: Recurrent network
- Topology: recurrent connections with feedback loops
- Expected: H^1 > 0, Phi > 0
- Interpretation: conscious (agrees with IIT, GNW theory)

### Test 3: Split-brain
- Topology: two modules with severed inter-connections
- Expected: H^1 decomposes into two independent components
- Each module: own H^1 > 0 (own consciousness)
- Cross-module: H^1 = 0 (no unified experience)
- Interpretation: agrees with split-brain patient reports

### Test 4: Anesthesia (increasing decoherence)
- Topology: recurrent, but with noise injection
- Sweep decoherence from 0 -> 1
- Expected: H^1 decreases monotonically, Phi decreases
- Interpretation: gradual loss of consciousness

### Test 5: Phi-H^1 correlation
- Generate many random topologies
- Compute both H^1 and Phi for each
- Expected: strong positive correlation (same obstruction, different measures)

## The Zombie Argument (Categorical Refutation)

> **[Downgraded 2026-12-27 — petitio principii.]** The argument below
> shows only that a physically identical system has identical
> cohomological invariants — which Chalmers' zombie hypothesis already
> concedes. It refutes zombies only if the bridge premise
> "conscious $\iff H^1 \ne 0$" is *already* assumed, and that premise is
> the Hard Problem itself, not a theorem of this folder. It is also
> empirically false as stated in both directions (non-conscious
> contextual systems — frustrated spin triangles, passive Bell tests —
> have $CF > 0$). What survives is a **bridge hypothesis**: the
> three-axis signature ($B \approx 1$, $H^1_{quot}/CF > 0$,
> $\Phi_{dyn} > 0$) is proposed as a structural *necessary-condition
> candidate* / neural-correlate proxy, explicitly not a proved identity
> with phenomenal experience. See the Repair Audit, Flaw 10 and §3.

Chalmers: "A zombie is a physically identical being with no consciousness."

Categorical response: If Z is physically identical to C, then:
1. N_Z = N_C (same neural causal set)
2. Q_Z = Q_C (same quantum presheaf -- same physics)
3. H^1(N_Z, Q_Z) = H^1(N_C, Q_C) (cohomology is a functor)

Therefore Z has the same H^1 as C. If H^1 != 0 for C, it's != 0 for Z.
Zombies are categorically impossible: H^1 is determined by structure, not by
some additional metaphysical ingredient.

The "explanatory gap" is not a gap between categories. It IS a category:
H^1(N, Q) is the category of obstructions to classical reduction. The gap
doesn't need bridging -- it needs *computing*.

## What This Proves (If The Construction Works)

> **[Superseded 2026-12-27.]** Items 2, 3 and 5 below are withdrawn
> (Φ–H¹ equivalence, decoherence-as-theorem, zombie impossibility);
> items 1, 4 and 6 survive only as structural statements or hypotheses
> as scoped in the Repair Audit (§2–§3). The construction, as repaired,
> establishes properties of $\Delta_0$, $H^1_{quot}$, $CF$ and
> $\Phi_{dyn}$ as mathematical objects — nothing about phenomenal
> experience follows without an added bridge hypothesis.

1. **Consciousness is structural:** H^1 is determined by causal structure
2. **Phi and H^1 equivalent:** IIT's core claim gets a sheaf-theoretic proof
3. **Decoherence = unconsciousness:** Not a metaphor, a theorem (H^1 -> 0)
4. **Binding = sheaf gluing:** The binding problem is literally about sections
5. **Zombies are impossible:** H^1 is functorial, not contingent
6. **Scale invariance:** Consciousness should be renormalization-group invariant
   (conformal symmetry from Lambda-059)
