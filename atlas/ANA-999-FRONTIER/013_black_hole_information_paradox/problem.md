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

> **Repair note (2026-12-27).** This problem statement was corrected
> in place after a forensic audit found a type error at its central
> object and several false equivalences (see
> `ANA000000008-REPAIR-NOTE-2026-12-27.md` for the full audit,
> per-claim verdicts, and the claim-status table). The original Prime
> Directive claimed `H^1(C, Q)` *is* the information deficit and that
> unitarity is *equivalent* to `H^1 = 0`. Both claims are false as
> stated and have been replaced below. **This is not yet a solution
> to ANA000000008; it is a promising analogy with a type error at the
> central object, now repaired into a well-typed research problem.**
> The local-to-global obstruction intuition survives; the
> identifications do not.

## Prime Directive for Anomalon (corrected)

> Model a black hole spacetime as a causal set `C` with an adjoined
> future boundary `∂⁺C` and a horizon **cut** `H = ∂J⁻(∂⁺C)`.
> Put a sheaf of local observable algebras on a declared site over
> `C`, and define entropy from states on those algebras — separately
> from any cohomology. The open question is whether, **for a
> specified holographic code, cover, and coefficient sheaf**, failure
> of complementary recovery corresponds to a nonzero Čech class in
> `H¹(𝒰, ℱ) = ker δ¹ / im δ⁰`. That correspondence is a
> **conjecture**, not a definition and not a theorem.

### The Core Question

Given a causal set `C`, a horizon cut `H` (Layer 1), an
observable-algebra sheaf `𝒜` (Layer 2), and an abelian coefficient
sheaf `ℱ` on a declared cover `𝒰`:

1. **When is `H¹(𝒰, ℱ) ≠ 0`?** (a gluing obstruction for `ℱ` —
   not, by itself, an information deficit)
2. **How does the radiation entropy `S_rad(t)` evolve during
   evaporation?** (= the Page curve — an entropy statement, defined
   in Layer 4, not a cohomology statement)
3. **Under what model-specific conditions, if any, does a nonzero
   `H¹` class obstruct recovery of the global state from local
   data?** (= the cohomology–information conjecture)

## Layers

### Layer 1: Black Hole as Causal Set

A black hole spacetime is a causal set `(C, ≤)` with adjoined future
boundary nodes `∂⁺C`. Define

- `J⁻(∂⁺C) = {x ∈ C : ∃ y ∈ ∂⁺C, x ≤ y}` — events that can signal
  future infinity.
- **Horizon `H = ∂J⁻(∂⁺C)`**: a boundary/cut, **not** an arbitrary
  subset of events. A finite causal set without an adjoined `∂⁺C`
  (or an externally declared cut) has no intrinsic event horizon.
- **Exterior `E = J⁻(∂⁺C) ∖ H`**.
- **Interior `I = C ∖ J⁻(∂⁺C)`**.
- **Singularity `S`**: the future boundary of `I`, if the model
  declares one.

Key structural constraint: there is no directed causal chain from
`I` to `E`. (The original blanket statement "late exterior events
are spacelike-separated from interior events" is **deleted**:
infalling exterior events can be causally before interior events;
the correct condition is the local one — no causal chain `I → E`.)

Evaporation is a **time-indexed family `(C_t, H_t)`** (or one causal
set with a time function and a prescribed cut `H_t`). Events do not
move from interior to exterior; the original text's picture of
events shifting regions is **deleted**.

### Layer 2: Observable Sheaf over the Black Hole (corrected)

The original `Q: Caus(C)^op -> Hilb` is **ill-typed for the use
made of it**: a poset is not a site, `Hilb` is not an abelian
category, and a partial trace is not a map between Hilbert spaces.
Replace it by:

- A sheaf of local observable algebras
  `𝒜 : Open(C)^op -> Alg`, restriction maps being algebra
  homomorphisms for `U ⊆ V`. In finite dimension,
  `𝒜(U) = End(H_U)`.
- A global state is a positive normalized functional on `𝒜(C)`,
  in finite dimension a density operator `ρ` on `H_C`. The local
  state is `ρ_U = Tr_{U^c} ρ`, defined **only after** a tensor
  factorization `H_C = H_U ⊗ H_{U^c}` has been declared. Partial
  traces act on density operators / operator spaces, never on
  Hilbert-space vectors.
- Cohomology is taken only for an **abelian coefficient sheaf**
  `ℱ` (e.g. a sheaf of complex vector spaces) on a **declared
  cover** `𝒰`, with
  `H¹(𝒰, ℱ) = ker δ¹ / im δ⁰`. `dim H¹` is an integer counting
  gluing obstructions for `ℱ`. It is not an entropy.

The information content at a region `U` is the von Neumann entropy
of the local state:

S(ρ_U) = -Tr(ρ_U log ρ_U)

defined separately from, and not identified with, `dim H¹`.

### Layer 3: Descent, Entanglement, and What the Paradox Is

A sheaf satisfies **descent for observables**: local operators that
agree on overlaps glue. States do **not** satisfy descent from
their marginals, and this failure is ordinary entanglement, not a
black-hole-specific obstruction:

- **Bell non-identification (proved, finite-checked).**
  `|Φ⁺⟩` and `|Φ⁻⟩` have identical marginals `ρ_E = ρ_I = I/2`
  and are different global states. So "local sections on `E` and
  `I` plus restriction maps uniquely determine the global state"
  (original Layer 3) is **false**, with no horizon anywhere.
- Descent is therefore formulated for local observables; a global
  state is a functional on the global algebra, and non-uniqueness
  of extensions/purifications is expected.

**Hawking's result (1975), corrected**: the radiation is
approximately **thermal**, mode by mode with greybody factors.
Thermal does **not** mean maximally mixed: for a qubit with
`H = ωσ_z`, `ρ_β = diag(e^{-βω}, e^{βω}) / (2 cosh βω)`, which
equals `I/2` only at `β = 0`. (Original text: "a thermal state on
E is maximally mixed" — **deleted as false**.)

**The paradox, corrected**: a pure global state evolving unitarily
routinely has mixed *reduced* states (Bell state under the identity
evolution: global pure, each marginal `I/2`). "Pure → mixed
violates unitarity" (original text) is **deleted as false**.
Unitarity is a property of the *global* evolution. The paradox is
whether the final global state of radiation + remnant is pure and
whether the initial state is recoverable from the radiation — not
whether some subsystem is mixed.

### Layer 4: Page Curve as Entanglement Entropy (corrected)

Don Page (1993) showed that if black hole evaporation is unitary,
the entanglement entropy of the radiation follows a specific curve:

- **Before Page time `t_P`**: `S_rad` increases.
- **At Page time**: `S_rad` reaches its **maximum**. For a pure
  total bipartition the fine-grained entropies obey
  `S_rad(t) = S_BH(t)` at **all** times, where `S_BH(t)` is the
  remaining black hole's fine-grained entropy. The original
  "`S_rad = S_BH / 2` at Page time" is **deleted**: "half" is an
  approximate statement about the maximum relative to the
  **initial** Bekenstein–Hawking entropy `S_BH(0)`, not a
  definition, and it conflated `S_BH(t)` with `S_BH(0)`.
- **After Page time**: `S_rad` decreases.
- **At complete evaporation** (if unitary and no remnant):
  `S_rad = 0` for the total radiation state.

The original identity "`I(t) = H¹(C_t, Q_t)` IS the Page curve" is
**deleted**. The Page curve is an entanglement statement about pure
bipartite states under unitary evolution — a Page-like
rise-then-fall curve occurs in a pure 3-qubit GHZ state with no
horizon (finite-checked, Check E in the Python toy checks). Any
relation between `dim H¹` for a specified sheaf/cover and
`S_rad(t)` is the Layer-3 **conjecture**, to be proved per model.

### Layer 5: Discriminator Tests (demoted to hypotheses)

The original table asserted an "expected `H¹`" per scenario. Those
entries are **not theorems**: `H¹` depends on the site, cover, and
sheaf, and a zero or flabby sheaf has vanishing higher cohomology
regardless of any horizon. The scenarios survive only as distinct
**model hypotheses**, each requiring its own specified
`(C_t, H_t, 𝒜, ℱ, 𝒰)` before anything can be computed:

1. **Eternal BH** (no evaporation): a hypothesis about a permanent
   cut. No forced value of `H¹` (original: "`H¹ > 0` forever" —
   deleted; the same causal set with a zero/flabby sheaf gives
   `H¹ = 0`).
2. **Evaporating BH**: `S_rad` follows the Page curve if evolution
   is unitary. No identity between the Page curve and `H¹`.
3. **No-horizon spacetime**: **not** "`H¹ = 0` trivially" (original
   deleted). Counterexample: flat `T²`, no event horizon, constant
   sheaf `ℂ`, `H¹(T², ℂ) ≅ ℂ² ≠ 0`. Vanishing requires a specified
   sheaf/topology (e.g. constant sheaf on a contractible patch).
4. **Remnant scenario**: a hypothesis that evaporation stops at a
   Planck-scale remnant. No forced "small constant `H¹ > 0`"
   (original deleted); a remnant can sit in a pure global state
   entangled with the radiation.
5. **Firewall scenario** (AMPS): a physical hypothesis about
   high-energy quanta at the horizon. Nothing forces a
   discontinuity (or "sharp tear"/"large spike") in any `H¹`
   (original deleted); the same sheaf can be carried across the
   layer.
