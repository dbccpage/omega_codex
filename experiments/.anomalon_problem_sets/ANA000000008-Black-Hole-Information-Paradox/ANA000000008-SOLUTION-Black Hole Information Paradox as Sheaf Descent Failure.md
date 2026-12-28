---
problem_id: ANA000000008
title: "SOLUTION -- Black Hole Information Paradox as Sheaf Descent Failure"
lambda_target: Lambda-066
module: anomalon_kernel/domain/invariants/catkit/black_hole_info.py
test: tests/test_black_hole_info.py
---

# Solution: Information Paradox = H^1 of Quantum Presheaf over Horizon

> **Status after the 2026-12-27 forensic audit: NOT A SOLUTION.**
> This file originally claimed a theorem — "`H¹(C, Q)` measures the
> information deficit; unitarity ⟺ `H¹ = 0`; `H¹(t)` is the Page
> curve" — for `Q: Caus(C)^op -> Hilb`. That theorem is **retracted**:
> the central object is ill-typed and the identifications are false
> as general claims (counterexamples below and in
> `ANA000000008-REPAIR-NOTE-2026-12-27.md`). What remains, and what
> this file now contains, is the **corrected replacement model**:
> a declared causal site with a horizon cut, a sheaf of observable
> algebras, entropy defined separately from `dim H¹`, a list of
> corrected theorems with their evidence classes, and the
> cohomology–information relation stated as a **model-specific
> conjecture**. The good seed — the local-to-global obstruction
> idea — is kept. No Lean kernel receipt is claimed beyond the one
> abstract countermodel named in the repair note.

## The Corrected Model

### Step 1: Causal Site and Horizon Cut

Let `(C, ≤)` be a finite causal set with adjoined future boundary
nodes `∂⁺C`. Define

- `J⁻(∂⁺C) = {x ∈ C : ∃ y ∈ ∂⁺C, x ≤ y}`,
- horizon `H = ∂J⁻(∂⁺C)` — a **boundary/cut**, not a subset of
  events chosen by hand,
- exterior `E = J⁻(∂⁺C) ∖ H`, interior `I = C ∖ J⁻(∂⁺C)`.

Without `∂⁺C` (or an externally declared cut), a finite causal set
has no intrinsic event horizon, because "can reach `i⁺`" is
undefined. The only causal constraint used is: **no directed causal
chain from `I` to `E`** (the original blanket claim that late
exterior events are spacelike to all interior events is false —
infalling exterior events can be causally before interior events —
and is deleted).

Give `C` a Grothendieck topology or at least a **declared cover**
`𝒰` (Alexandrov topology, or a finite cover by causal diamonds).
Every `H¹` below depends on that choice; state it or the symbol is
undefined. Evaporation is a family `(C_t, H_t)`; events do not move
between regions (the original Step 4 mechanism is deleted).

### Step 2: Observable Sheaf, States, Entropy

Replace `Q: Caus(C)^op -> Hilb` by a sheaf of local observable
algebras

```
𝒜 : Open(C)^op -> Alg,    𝒜(U) = End(H_U)  (finite dimension),
```

restriction maps algebra homomorphisms for `U ⊆ V`. Descent is a
statement about **observables**: local operators agreeing on
overlaps glue. A global state is a positive normalized functional
on `𝒜(C)` — in finite dimension a density operator `ρ` on `H_C`.
The local state is

```
ρ_U = Tr_{U^c} ρ,   only after declaring H_C = H_U ⊗ H_{U^c}.
```

A partial trace is a map on density operators / operator spaces
with a declared tensor factorization — never a map between Hilbert
spaces (the original typing is deleted). Entropy is

```
S(ρ_U) = -Tr(ρ_U log ρ_U),
```

a real number defined from the state. It is **not** `H¹`.

Cohomology enters only through a separately chosen **abelian
coefficient sheaf** `ℱ` (e.g. linearized local observables as a
sheaf of complex vector spaces) on the declared cover `𝒰`:

```
C^p(𝒰, ℱ) = ∏ ℱ(U_{i0} ∩ … ∩ U_{ip}),
H¹(𝒰, ℱ) = ker δ¹ / im δ⁰.
```

`H¹` is a vector space; `dim H¹` is the integer one may plot. In
particular `ker δ⁰ = H⁰` (global sections) — the original Step 3
passage "the coboundary operator δ⁰ has a non-trivial kernel:
local sections look consistent locally but fail to glue globally"
is a **logical inversion** and is deleted: nontrivial `ker δ⁰`
means multiple global sections; failure to glue is a non-boundary
class in `ker δ¹ ∖ im δ⁰`.

### Step 3: Corrected State Assignments

The original Step 2 assignments are replaced:

- **Interior**: no claim that the interior *reduced* state is pure.
  If the global state is pure and the interior reduced state were
  pure, the Schmidt rank would be 1, the global state would factor,
  and the exterior marginal would be pure too (Theorem 2 below).
  "Interior pure + exterior mixed + horizon entangled" is
  **inconsistent** as a statement about reduced states and is
  deleted.
- **Exterior (late, radiation)**: approximately thermal mode by
  mode (greybody factors, conserved charges, correlations), **not**
  maximally mixed. A thermal qubit state
  `ρ_β = diag(e^{-βω}, e^{βω}) / (2 cosh βω)` equals `I/2` only at
  `β = 0` (Theorem 3 below; finite-checked as Check B).
- **Horizon**: correlations across the cut are a property of the
  global state and the declared factorization, not a state type
  assigned to "horizon events" (the horizon is a cut, Step 1).

### Step 4: Page Curve = Entropy Evolution (not H¹ evolution)

For a pure total state of radiation + remaining black hole,
`S_rad(t) = S_BH(t)` (fine-grained) at all times for the
bipartition. Page time is where `S_rad` is **maximal**; "half the
Bekenstein–Hawking entropy" is an approximate statement about that
maximum relative to `S_BH(0)`, the *initial* value — the original
"`S_rad = S_BH / 2` at Page time" and "`I(t) = H¹(C_t, Q_t)` IS
the Page curve" are both deleted. Evaporation modelling that
"gradually shifts events from interior to radiation, restoring
causal links" is deleted: use the family `(C_t, H_t)` of Step 1.
A Page-like entropy curve already occurs for a pure 3-qubit GHZ
state with no horizon (Check E), so the Page curve cannot, by
itself, be evidence about horizon cohomology.

### Step 5: Discriminator Scenarios (hypotheses, not expectations)

The original table's "Expected H¹" column is deleted in full. Each
scenario is a model hypothesis; nothing about a horizon forces a
value of `H¹` (a zero or flabby sheaf on the same causal set has
`H¹ = 0`; a firewall can be modelled with the same sheaf carried
across the layer; a remnant can be part of a pure global state):

| Scenario | Status | What can actually be asserted |
|---|---|---|
| Eternal BH | HYPOTHESIS | Permanent cut `(C, H)`; `H¹` depends on `(ℱ, 𝒰)`, unforced |
| Evaporating BH | HYPOTHESIS | `S_rad` follows the Page curve iff global evolution is unitary |
| No horizon | HYPOTHESIS | No forced `H¹ = 0`: flat `T²` with constant `ℂ` has `H¹ ≅ ℂ² ≠ 0` |
| Remnant | HYPOTHESIS | Evaporation halts at a remnant; no forced "small constant `H¹`" |
| Firewall | HYPOTHESIS | High-energy horizon quanta (AMPS); no forced `H¹` discontinuity |

## Corrected Theorem List

Evidence classes: PROVED (analytic proof in the audit / standard
result with proof sketched in the repair note), FINITE_CHECK
(exact finite computation in
`ANA000000008-PYTHON-Finite-Toy-Checks.py`, run 2026-12-27),
ESTABLISHED (standard literature result, not re-derived here),
CONJECTURE, UNDERDEFINED. See the repair note for the full
claim-status table, including what each claim does **not**
establish.

1. **Bell non-identification** — PROVED + FINITE_CHECK (Check A,
   exact rationals). Local marginals do not determine the global
   state: `Φ⁺`, `Φ⁻` share `ρ_E = ρ_I = I/2`, differ globally.
   Descent for state marginals fails with no horizon present.
2. **Pure-marginal product theorem** — PROVED (Schmidt rank) +
   FINITE_CHECK (Check C). Pure global state with pure interior
   marginal factors; both marginals pure.
3. **Thermal non-maximality** — PROVED (analytic) + FINITE_CHECK
   illustration (Check B, float). `ρ_β = I/2` iff `βω = 0` for the
   qubit model.
4. **Unitarity is global** — PROVED by counterexample (Bell state
   under identity evolution: global unitary, marginals `I/2`).
   Mixed reduced states do not violate unitarity.
5. **Čech exactness** — ESTABLISHED + FINITE_CHECK (Check D).
   `H¹ = ker δ¹ / im δ⁰`; `ker δ⁰ = H⁰`.
6. **`H¹ ≠ 0` with unitarity** — ESTABLISHED counterexample:
   `S¹` with constant sheaf `ℂ` has `H¹ ≠ 0` while time
   translation is unitary. So `H¹ ≠ 0 ⇒` nonunitarity is false.
7. **No horizon ⇏ `H¹ = 0`** — ESTABLISHED counterexample: flat
   `T²`, constant `ℂ`, `H¹ ≅ ℂ²`. (Finite analogue finite-checked
   in Check D: a 3-arc cover with `dim H¹ = 1` and no horizon.)
   Conversely `H¹ = 0` with nonunitary evolution on a point kills
   the other implication. **Unitarity ⟺ `H¹ = 0` is false in both
   directions.**
8. **Page curve is entanglement** — ESTABLISHED + FINITE_CHECK
   (Check E, Rényi-2 proxy over exact rational purities).
   `S_rad = S_BH` (fine-grained) for a pure bipartition; Page time
   = maximum of `S_rad`.
9. **Causal-set horizon needs a boundary/cut** — PROVED by
   definition analysis: without `∂⁺C`, `J⁻(i⁺)` is undefined in a
   finite causal set.
10. **Cohomology–information relation** — CONJECTURE. For a
    *specified* holographic code, cover, and coefficient sheaf,
    failure of complementary recovery may correspond to a nonzero
    `H¹` class. Unproved; it is the research problem, not a result.

## Implementation Plan (superseded)

The original plan (`black_hole_info.py`, `information_deficit(qp)`
wrapping an `h1_obstruction()`, a `page_curve()` returning `H¹`
values, and the 7-test coverage list asserting the scenario table)
implemented the retracted identifications and is **superseded**.
The delivered computational content for this folder is instead:

- `ANA000000008-PYTHON-Finite-Toy-Checks.py` — exact-rational
  finite checks A–E above, run with recorded stdout in the repair
  note.
- `ANA000000008-LEAN-Restriction-Countermodel.lean` — the one
  kernel-checked item: an abstract logic countermodel showing two
  restriction maps into trivial local types cannot determine a
  global state. It is **not** a quantum model, and no other Lean
  obligation (Bell matrices, Schmidt, Čech, topology, Page) is
  compiled; all remain UNCOMPILED obligations listed in the repair
  note.
