import Mathlib
import primitive_difference
import «lg006_pointed_obstruction_classifier»
import «lg006_primitive_obstruction_pipeline»
namespace OmegaCore

instance decidableEqPiFin {n : Nat} {A : Type _} [DecidableEq A] (f g : Fin n → A) : Decidable (f = g) :=
  if h : ∀ i, f i = g i then
    isTrue (funext h)
  else
    isFalse (fun h' => h (fun i => congrFun h' i))

structure FiniteCochainComplex where
  c0_dim : Nat
  c1_dim : Nat
  c2_dim : Nat
  d0 : (Fin c0_dim → ℚ) → (Fin c1_dim → ℚ)
  d1 : (Fin c1_dim → ℚ) → (Fin c2_dim → ℚ)
  d0_linear : ∀ (a b : ℚ) (x y : Fin c0_dim → ℚ), d0 (fun i => a * x i + b * y i) = (fun j => a * (d0 x j) + b * (d0 y j))
  d1_linear : ∀ (a b : ℚ) (x y : Fin c1_dim → ℚ), d1 (fun i => a * x i + b * y i) = (fun j => a * (d1 x j) + b * (d1 y j))
  d1_d0_eq_zero : ∀ x : Fin c0_dim → ℚ, d1 (d0 x) = 0

namespace FiniteCochainComplex

theorem d0_zero (C : FiniteCochainComplex) : C.d0 0 = 0 := by
  have h := C.d0_linear 0 0 0 0
  have h1 : (fun (i : Fin C.c0_dim) => (0:ℚ) * (0 : Fin C.c0_dim → ℚ) i + 0 * (0 : Fin C.c0_dim → ℚ) i) = 0 := by
    funext i
    simp
  have h2 : (fun (j : Fin C.c1_dim) => (0:ℚ) * C.d0 0 j + 0 * C.d0 0 j) = 0 := by
    funext j
    simp
  rw [h1, h2] at h
  exact h

theorem d0_neg (C : FiniteCochainComplex) (x : Fin C.c0_dim → ℚ) : C.d0 (-x) = -C.d0 x := by
  have h := C.d0_linear (-1) 0 x 0
  have h1 : (fun i => (-1) * x i + 0 * (0 : Fin C.c0_dim → ℚ) i) = -x := by
    funext i
    simp
  have h2 : (fun j => (-1) * C.d0 x j + 0 * C.d0 0 j) = -C.d0 x := by
    funext j
    simp [C.d0_zero]
  rw [h1, h2] at h
  exact h

theorem d0_add (C : FiniteCochainComplex) (x y : Fin C.c0_dim → ℚ) : C.d0 (x + y) = C.d0 x + C.d0 y := by
  have h := C.d0_linear 1 1 x y
  have h1 : (fun i => (1:ℚ) * x i + 1 * y i) = x + y := by
    funext i
    simp
  have h2 : (fun j => (1:ℚ) * C.d0 x j + 1 * C.d0 y j) = C.d0 x + C.d0 y := by
    funext j
    simp
  rw [h1, h2] at h
  exact h

theorem d0_smul (C : FiniteCochainComplex) (a : ℚ) (x : Fin C.c0_dim → ℚ) :
    C.d0 (a • x) = a • C.d0 x := by
  have h := C.d0_linear a 0 x 0
  have h1 : (fun i => a * x i + 0 * (0 : Fin C.c0_dim → ℚ) i) = a • x := by
    funext i; simp [Pi.smul_apply, smul_eq_mul]
  have h2 : (fun j => a * C.d0 x j + 0 * C.d0 0 j) = a • C.d0 x := by
    funext j; simp [Pi.smul_apply, smul_eq_mul]
  rw [h1, h2] at h
  exact h

theorem d0_sub (C : FiniteCochainComplex) (x y : Fin C.c0_dim → ℚ) :
    C.d0 (x - y) = C.d0 x - C.d0 y := by
  rw [sub_eq_add_neg, C.d0_add, C.d0_neg, ← sub_eq_add_neg]

theorem d1_zero (C : FiniteCochainComplex) : C.d1 0 = 0 := by
  have h := C.d1_linear 0 0 0 0
  have h1 : (fun (i : Fin C.c1_dim) => (0:ℚ) * (0 : Fin C.c1_dim → ℚ) i + 0 * (0 : Fin C.c1_dim → ℚ) i) = 0 := by
    funext i
    simp
  have h2 : (fun (j : Fin C.c2_dim) => (0:ℚ) * C.d1 0 j + 0 * C.d1 0 j) = 0 := by
    funext j
    simp
  rw [h1, h2] at h
  exact h

theorem d1_neg (C : FiniteCochainComplex) (x : Fin C.c1_dim → ℚ) : C.d1 (-x) = -C.d1 x := by
  have h := C.d1_linear (-1) 0 x 0
  have h1 : (fun i => (-1) * x i + 0 * (0 : Fin C.c1_dim → ℚ) i) = -x := by
    funext i
    simp
  have h2 : (fun j => (-1) * C.d1 x j + 0 * C.d1 0 j) = -C.d1 x := by
    funext j
    simp [C.d1_zero]
  rw [h1, h2] at h
  exact h

theorem d1_add (C : FiniteCochainComplex) (x y : Fin C.c1_dim → ℚ) : C.d1 (x + y) = C.d1 x + C.d1 y := by
  have h := C.d1_linear 1 1 x y
  have h1 : (fun i => (1:ℚ) * x i + 1 * y i) = x + y := by
    funext i
    simp
  have h2 : (fun j => (1:ℚ) * C.d1 x j + 1 * C.d1 y j) = C.d1 x + C.d1 y := by
    funext j
    simp
  rw [h1, h2] at h
  exact h

theorem d1_sub (C : FiniteCochainComplex) (x y : Fin C.c1_dim → ℚ) : C.d1 (x - y) = C.d1 x - C.d1 y := by
  have h := C.d1_linear 1 (-1) x y
  have h1 : (fun i => (1:ℚ) * x i + (-1) * y i) = x - y := by
    funext i
    simp; ring
  have h2 : (fun j => (1:ℚ) * C.d1 x j + (-1) * C.d1 y j) = C.d1 x - C.d1 y := by
    funext j
    simp; ring
  rw [h1, h2] at h
  exact h

end FiniteCochainComplex

def cochainDifference (C : FiniteCochainComplex) : PrimitiveDifference (Fin C.c1_dim → ℚ) (Fin C.c1_dim → ℚ) where
  δ := fun x y => x - y
  Zero := fun v => ∃ pot : Fin C.c0_dim → ℚ, C.d0 pot = v
  zero_refl := by
    intro x
    simp
    use 0
    exact C.d0_zero
  zero_symm := by
    intro x y h
    rcases h with ⟨pot, hpot⟩
    use -pot
    rw [C.d0_neg, hpot]
    ext i
    simp
  zero_trans := by
    intro x y z h1 h2
    rcases h1 with ⟨p1, hp1⟩
    rcases h2 with ⟨p2, hp2⟩
    use p1 + p2
    rw [C.d0_add, hp1, hp2]
    ext i
    simp

def gammaRaw (C : FiniteCochainComplex) (q : Fin C.c1_dim → ℚ) : Nat :=
  if C.d1 q = 0 then 0 else 1

theorem gammaRaw_congruent_of_cochain (C : FiniteCochainComplex) :
    PrimitiveDifference.InvariantCongruent (cochainDifference C) (gammaRaw C) := by
  intro x y h
  simp [PrimitiveDifference.ZeroRel, cochainDifference] at h
  rcases h with ⟨pot, hpot⟩
  unfold gammaRaw
  have hd1 : C.d1 x = C.d1 y := by
    have hdiff : C.d1 (x - y) = C.d1 (C.d0 pot) := by rw [hpot]
    rw [C.d1_d0_eq_zero] at hdiff
    rw [C.d1_sub] at hdiff
    ext i
    have hi := congrFun hdiff i
    simp at hi
    have h_eq : C.d1 x i = C.d1 y i := by
      calc C.d1 x i = (C.d1 x i - C.d1 y i) + C.d1 y i := by ring
      _ = 0 + C.d1 y i := by rw [hi]
      _ = C.d1 y i := by ring
    exact h_eq
  rw [hd1]

theorem gammaQuot_classOf_eq_computed_gamma
    (C : FiniteCochainComplex)
    (P : PointedPrimitiveDifference (Fin C.c1_dim → ℚ) (Fin C.c1_dim → ℚ))
    (hP : P.toPrimitiveDifference = cochainDifference C)
    (hcongr : PrimitiveDifference.InvariantCongruent P.toPrimitiveDifference (gammaRaw C))
    (x : Fin C.c1_dim → ℚ) :
    PrimitiveObstructionPipeline.gammaQuot P (gammaRaw C) hcongr (PrimitiveDifference.classOf P.toPrimitiveDifference x) = gammaRaw C x := by
  rw [PrimitiveObstructionPipeline.gammaQuot_classOf]

/-- The exact closure-charge **magnitude** `Γ₂(q) = ‖d₁ q‖₁` over ℚ (Paper 000 §1.3), as opposed
to the closure *indicator* `gammaRaw` (`0/1`). This is the actual Γ₂ the functional layer computes
(`omega_functional::gamma2`); `gammaRaw` is only its support/closure bit. -/
def gammaL1 (C : FiniteCochainComplex) (q : Fin C.c1_dim → ℚ) : ℚ :=
  ∑ i, |C.d1 q i|

/-- M1.5 (magnitude form): the closure-charge **magnitude** `Γ₂ = ‖d₁ q‖₁` descends to the residual
quotient of `cochainDifference C` — it is `InvariantCongruent`. This is the genuine Γ₂ bridge;
`gammaRaw_congruent_of_cochain` only states the weaker closure-indicator descent. -/
theorem gammaL1_congruent_of_cochain (C : FiniteCochainComplex) :
    PrimitiveDifference.InvariantCongruent (cochainDifference C) (gammaL1 C) := by
  intro x y h
  simp [PrimitiveDifference.ZeroRel, cochainDifference] at h
  rcases h with ⟨pot, hpot⟩
  have hd1 : C.d1 x = C.d1 y := by
    have hdiff : C.d1 (x - y) = C.d1 (C.d0 pot) := by rw [hpot]
    rw [C.d1_d0_eq_zero] at hdiff
    rw [C.d1_sub] at hdiff
    ext i
    have hi := congrFun hdiff i
    simp at hi
    have h_eq : C.d1 x i = C.d1 y i := by
      calc C.d1 x i = (C.d1 x i - C.d1 y i) + C.d1 y i := by ring
      _ = 0 + C.d1 y i := by rw [hi]
      _ = C.d1 y i := by ring
    exact h_eq
  unfold gammaL1
  rw [hd1]

/-!
## CPD-L1 — the cochain `Zero` predicate is exact image membership (bounded anchor)

`cochainDifference C`'s `Zero v := ∃ pot, C.d0 pot = v` is exactly membership in the **ℚ-linear
range** of `d0`, packaged as a genuine Mathlib `LinearMap` (`d0LinearMap`). The coboundary space
`im(d0)` is a **finite-dimensional** ℚ-subspace of `C¹`. This pins the specification that the Rust
`solve_in_image` decides.

**Scope (honest).** Soundness (Rust `InImage` ⟹ Lean `Zero`) is definitional — the replay-verified
`pot` witness *is* the `∃`. The remaining content, **completeness** (Rust `NotInImage` ⟹ no `pot`),
is the rank decision (`rank([d0 | v]) > rank d0` ⟹ `v ∉ im d0`, Rouché–Capelli); that is verified
**Rust-side** by exact rank + replay and is *not* re-derived here — it is the open `CPD-L1b`.
-/

/-- `C.d0` as a genuine ℚ-`LinearMap`, built from the structure's linearity field. -/
def d0LinearMap (C : FiniteCochainComplex) :
    (Fin C.c0_dim → ℚ) →ₗ[ℚ] (Fin C.c1_dim → ℚ) where
  toFun := C.d0
  map_add' := C.d0_add
  map_smul' := by
    intro a x
    simp only [RingHom.id_apply]
    exact C.d0_smul a x

@[simp] theorem d0LinearMap_apply (C : FiniteCochainComplex) (x : Fin C.c0_dim → ℚ) :
    d0LinearMap C x = C.d0 x := rfl

/-- **CPD-L1 (spec).** The cochain `Zero` predicate is exactly membership in the range of `d0` —
the image-membership predicate the Rust `solve_in_image` decides. -/
theorem cochainDifference_zero_iff_mem_range (C : FiniteCochainComplex)
    (v : Fin C.c1_dim → ℚ) :
    (cochainDifference C).Zero v ↔ v ∈ LinearMap.range (d0LinearMap C) := by
  constructor
  · rintro ⟨pot, hpot⟩
    exact LinearMap.mem_range.mpr ⟨pot, hpot⟩
  · intro h
    rcases LinearMap.mem_range.mp h with ⟨pot, hpot⟩
    exact ⟨pot, hpot⟩

/-- **CPD-L1 (finite).** The coboundary space `im(d0)` is a finite-dimensional ℚ-subspace of `C¹` —
the finite object the Rust decides membership over. -/
theorem range_d0_finiteDimensional (C : FiniteCochainComplex) :
    FiniteDimensional ℚ (LinearMap.range (d0LinearMap C)) :=
  inferInstance

/-!
## Φ₁ — the weighted-ℓ¹ projection observable descends (bounded anchor)

`Phi1(ω) = min_α ‖ω − d0 α‖_{1,w}` (Rust `omega_functional::phi1`, weights `w > 0`) is the
weighted-ℓ¹ distance from a cochain `ω` to the coboundary space `im(d0)`. We avoid the
ℚ-incompleteness of a raw `inf` by working with the **achievable-residual family**
`phi1Residuals = {‖ω − d0 α‖_{1,w} | α}` and the predicate `IsPhi1 ω v := v ∈ family ∧ v is a lower
bound` — exactly what a verified primal-dual certificate establishes (the achiever `α` puts `v` in the
family; the `im(d0)`-annihilating dual witness proves it is a lower bound).

Proved: Φ₁ is **unique**, **non-negative**, **descends** to `C¹/im(d0)` (the
projection-observable-descends thesis, Paper 001), and `IsPhi1 ω 0 ↔ ω` is a coboundary
(`↔ (cochainDifference C).Zero ω`, tying to CPD-L1). **Deferred (Rust-verified, the full-LP-duality
option):** that a certificate's primal-dual data actually *witnesses* `IsPhi1` (the weak-duality lower
bound) — checked Rust-side by exact replay.
-/

/-- The weighted ℓ¹ objective `‖r‖_{1,w} = ∑ᵢ wᵢ |rᵢ|`. -/
def wl1 {n : ℕ} (w r : Fin n → ℚ) : ℚ := ∑ i, w i * |r i|

theorem wl1_nonneg {n : ℕ} (w r : Fin n → ℚ) (hw : ∀ i, 0 ≤ w i) : 0 ≤ wl1 w r :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (abs_nonneg _))

theorem wl1_eq_zero_iff {n : ℕ} (w r : Fin n → ℚ) (hw : ∀ i, 0 < w i) :
    wl1 w r = 0 ↔ r = 0 := by
  unfold wl1
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i).le (abs_nonneg _))]
  constructor
  · intro h
    funext i
    rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with h1 | h1
    · exact absurd h1 (hw i).ne'
    · exact abs_eq_zero.mp h1
  · intro h i _
    rw [h]; simp

/-- The achievable weighted-ℓ¹ residual norms `{‖ω − d0 α‖_{1,w} | α}`. Φ₁ is its minimum. -/
def phi1Residuals (C : FiniteCochainComplex) (w ω : Fin C.c1_dim → ℚ) : Set ℚ :=
  Set.range (fun α : Fin C.c0_dim → ℚ => wl1 w (ω - C.d0 α))

/-- The residual family depends only on the class `[ω] ∈ C¹/im(d0)`: translating `ω` by a coboundary
just reindexes `α`. This is what makes any minimum over it descend. -/
theorem phi1Residuals_invariant (C : FiniteCochainComplex) (w : Fin C.c1_dim → ℚ)
    {ω ω' : Fin C.c1_dim → ℚ} (h : (cochainDifference C).ZeroRel ω ω') :
    phi1Residuals C w ω = phi1Residuals C w ω' := by
  simp only [PrimitiveDifference.ZeroRel, cochainDifference] at h
  obtain ⟨β, hβ⟩ := h
  ext v
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨α - β, ?_⟩
    show wl1 w (ω' - C.d0 (α - β)) = v
    have heq : ω' - C.d0 (α - β) = ω - C.d0 α := by rw [C.d0_sub, hβ]; abel
    rw [heq]; exact hα
  · rintro ⟨α, hα⟩
    refine ⟨α + β, ?_⟩
    show wl1 w (ω - C.d0 (α + β)) = v
    have heq : ω - C.d0 (α + β) = ω' - C.d0 α := by rw [C.d0_add, hβ]; abel
    rw [heq]; exact hα

/-- `0` is an achievable residual norm iff `ω` is a coboundary (weights `> 0`). -/
theorem zero_mem_phi1Residuals_iff (C : FiniteCochainComplex) (w ω : Fin C.c1_dim → ℚ)
    (hw : ∀ i, 0 < w i) :
    (0 : ℚ) ∈ phi1Residuals C w ω ↔ ω ∈ LinearMap.range (d0LinearMap C) := by
  constructor
  · rintro ⟨α, hα⟩
    have hr : ω - C.d0 α = 0 := (wl1_eq_zero_iff w _ hw).mp hα
    refine LinearMap.mem_range.mpr ⟨α, ?_⟩
    rw [d0LinearMap_apply]
    exact (sub_eq_zero.mp hr).symm
  · intro h
    rcases LinearMap.mem_range.mp h with ⟨α, hα⟩
    rw [d0LinearMap_apply] at hα
    refine ⟨α, ?_⟩
    show wl1 w (ω - C.d0 α) = 0
    have hr : ω - C.d0 α = 0 := by rw [hα, sub_self]
    rw [hr]; simp [wl1]

/-- `v` is the Φ₁ value at `ω`: achieved by some `α` and a lower bound for every residual norm —
exactly what a verified primal-dual certificate establishes (achiever + `im(d0)`-annihilating dual). -/
def IsPhi1 (C : FiniteCochainComplex) (w ω : Fin C.c1_dim → ℚ) (v : ℚ) : Prop :=
  v ∈ phi1Residuals C w ω ∧ ∀ x ∈ phi1Residuals C w ω, v ≤ x

/-- The Φ₁ value is unique (it is *the* minimum). -/
theorem isPhi1_unique (C : FiniteCochainComplex) (w ω : Fin C.c1_dim → ℚ) {v v' : ℚ}
    (hv : IsPhi1 C w ω v) (hv' : IsPhi1 C w ω v') : v = v' :=
  le_antisymm (hv.2 v' hv'.1) (hv'.2 v hv.1)

/-- **Φ₁ ≥ 0.** -/
theorem isPhi1_nonneg (C : FiniteCochainComplex) (w ω : Fin C.c1_dim → ℚ) (hw : ∀ i, 0 ≤ w i)
    {v : ℚ} (hv : IsPhi1 C w ω v) : 0 ≤ v := by
  obtain ⟨α, hα⟩ := hv.1
  rw [← hα]; exact wl1_nonneg w _ hw

/-- **Φ₁ descends.** The Φ₁ value depends only on the residual class `[ω] ∈ C¹/im(d0)` — the
projection-observable-descends thesis (Paper 001). -/
theorem isPhi1_descends (C : FiniteCochainComplex) (w : Fin C.c1_dim → ℚ)
    {ω ω' : Fin C.c1_dim → ℚ} {v : ℚ} (h : (cochainDifference C).ZeroRel ω ω')
    (hv : IsPhi1 C w ω v) : IsPhi1 C w ω' v := by
  unfold IsPhi1 at hv ⊢
  rw [← phi1Residuals_invariant C w h]; exact hv

/-- **Φ₁ = 0 ⟺ coboundary** (weights `> 0`). -/
theorem isPhi1_zero_iff (C : FiniteCochainComplex) (w ω : Fin C.c1_dim → ℚ) (hw : ∀ i, 0 < w i) :
    IsPhi1 C w ω 0 ↔ ω ∈ LinearMap.range (d0LinearMap C) := by
  constructor
  · intro hv
    exact (zero_mem_phi1Residuals_iff C w ω hw).mp hv.1
  · intro h
    refine ⟨(zero_mem_phi1Residuals_iff C w ω hw).mpr h, ?_⟩
    rintro x ⟨α, hα⟩
    rw [← hα]
    exact wl1_nonneg w _ (fun i => (hw i).le)

/-- **Φ₁ = 0 ⟺ the cochain `Zero` predicate** — Φ₁ is the quantitative refinement of CPD-L1. -/
theorem isPhi1_zero_iff_cochain_zero (C : FiniteCochainComplex) (w ω : Fin C.c1_dim → ℚ)
    (hw : ∀ i, 0 < w i) :
    IsPhi1 C w ω 0 ↔ (cochainDifference C).Zero ω := by
  rw [isPhi1_zero_iff C w ω hw, ← cochainDifference_zero_iff_mem_range]

/-!
## Obstruction trichotomy — Φ₁/Γ₂ → repair / survivor / open (rests on `d₁∘d₀ = 0`)

The synthesis of the two observables. Every degree-1 residual is classified by `(Φ₁, Γ₂)`:
`Φ₁ = 0` (coboundary) → `exactRepair`; `Φ₁ > 0 ∧ Γ₂ = 0` (closed, non-exact) → `stabilizedSurvivor`
(structure arises); `Γ₂ > 0` (not closed) → `openObstruction`. Mirrors the Rust
`omega_functional::trichotomy::ObstructionStatus`. Soundness reduces to ONE structural fact —
**exact ⟹ closed** — which is exactly `d₁∘d₀ = 0`.
-/

/-- Γ₂ = ‖d₁ q‖₁ vanishes iff `q` is closed (`d₁ q = 0`). -/
theorem gammaL1_eq_zero_iff_closed (C : FiniteCochainComplex) (q : Fin C.c1_dim → ℚ) :
    gammaL1 C q = 0 ↔ C.d1 q = 0 := by
  unfold gammaL1
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)]
  constructor
  · intro h
    funext i
    simpa using abs_eq_zero.mp (h i (Finset.mem_univ i))
  · intro h i _
    rw [h]; simp

/-- **Exact ⟹ closed (the keystone).** A coboundary has zero closure charge, because `d₁∘d₀ = 0`. -/
theorem gammaL1_eq_zero_of_mem_range (C : FiniteCochainComplex) (q : Fin C.c1_dim → ℚ)
    (h : q ∈ LinearMap.range (d0LinearMap C)) : gammaL1 C q = 0 := by
  rw [gammaL1_eq_zero_iff_closed]
  obtain ⟨pot, hpot⟩ := LinearMap.mem_range.mp h
  rw [d0LinearMap_apply] at hpot
  rw [← hpot]
  exact C.d1_d0_eq_zero pot

open Classical in
/-- **Instantiate the reusable trichotomy operad** (`OmegaCore.ObstructionClassifier`) for the
cochain: `Φ` = coboundary indicator (`0` iff exact, i.e. `Φ₁ = 0`), `Γ` = closure indicator
`gammaRaw` (`0` iff closed). The abstract `terminalize` then classifies every residual into
`exactRepair / stabilizedSurvivor / openObstruction` for free, with totality/exclusivity already
proved once and for all on the operad. -/
noncomputable def cochainClassifier (C : FiniteCochainComplex) :
    ObstructionClassifier (Fin C.c1_dim → ℚ) where
  Phi q := if q ∈ LinearMap.range (d0LinearMap C) then 0 else 1
  Gamma := gammaRaw C

/-- The cochain `Φ` vanishes iff `q` is a coboundary (exact) — ties to CPD-L1 / `Φ₁ = 0`. -/
theorem cochainClassifier_phi_eq_zero_iff (C : FiniteCochainComplex) (q : Fin C.c1_dim → ℚ) :
    (cochainClassifier C).Phi q = 0 ↔ q ∈ LinearMap.range (d0LinearMap C) := by
  unfold cochainClassifier
  by_cases h : q ∈ LinearMap.range (d0LinearMap C) <;> simp [h]

/-- The cochain `Γ` vanishes iff `q` is closed (`d₁ q = 0`) — equivalently `Γ₂ = gammaL1 = 0`. -/
theorem cochainClassifier_gamma_eq_zero_iff (C : FiniteCochainComplex) (q : Fin C.c1_dim → ℚ) :
    (cochainClassifier C).Gamma q = 0 ↔ C.d1 q = 0 := by
  unfold cochainClassifier gammaRaw
  by_cases h : C.d1 q = 0 <;> simp [h]

/-- **The keystone, lifted to the operad: exact ⟹ closed.** An `exactRepair` cochain residual has
`Γ = 0` — the `d₁∘d₀ = 0` nesting, in the abstract classifier. So the cochain can never be classified
"exact yet open"; the trichotomy is well-founded on a single axiom. -/
theorem cochainClassifier_exact_imp_gamma_zero (C : FiniteCochainComplex) (q : Fin C.c1_dim → ℚ)
    (h : (cochainClassifier C).IsExactRepair q) : (cochainClassifier C).Gamma q = 0 := by
  have hphi : (cochainClassifier C).Phi q = 0 := h
  rw [cochainClassifier_phi_eq_zero_iff] at hphi
  rw [cochainClassifier_gamma_eq_zero_iff]
  exact (gammaL1_eq_zero_iff_closed C q).mp (gammaL1_eq_zero_of_mem_range C q hphi)

end OmegaCore
