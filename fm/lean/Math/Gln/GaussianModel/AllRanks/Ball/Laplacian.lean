import Gln.GaussianModel.AllRanks.TestFunctions.AdelicVectors

namespace Grand.Ball
open Filter Topology Set

variable (n : ℕ) (A X : Type*) [AddCommGroup A] [Module ℚ A] [TopologicalSpace X] [CompactSpace X]

variable {X} in
structure IsPole (D : Submodule ℝ C(X, ℝ)) (Δ : C(X, ℝ) →ₗ[ℝ] C(X, ℝ) →L[ℝ] ℝ) (Z : Set X) (W : ℕ → C(X, ℝ)) : Prop where
  mem (i) : W i ∈ D
  mono : Monotone W
  bound : ∃ C, ∀ i, ‖Δ (W i)‖ ≤ C
  stable {U} : U ∈ 𝓝ˢ Z → ∃ i, ∀ k ≥ i, ∀ x ∉ U, W k x = W i x

structure Laplacian where
  shift : A → C(X, X)
  shift_zero (x) : shift 0 x = x
  shift_add (a b x) : shift (a + b) x = shift a (shift b x)
  scale : ℚˣ → C(X, X)
  scale_shift (k a x) : scale k (shift a x) = shift ((k : ℚ) • a) (scale k x)
  zero : X
  scale_zero (k) : scale k zero = zero
  dense_shift : DenseRange fun a => shift a zero
  inf : X
  shift_inf (a) : shift a inf = inf
  zero_ne : zero ≠ inf
  tor : (Fin n → 𝔸) →ₗ[ℚ] A
  continuous_tor : Continuous fun p : (Fin n → 𝔸) × X => shift (tor p.1) p.2
  eq_zero {u} : shift (tor u) zero = zero → u = 0
  D : Submodule ℝ C(X, ℝ)
  Δ : C(X, ℝ) →ₗ[ℝ] C(X, ℝ) →L[ℝ] ℝ
  dense : Dense (D : Set C(X, ℝ))
  one_mem : 1 ∈ D
  Δ_one : Δ 1 = 0
  sup_mem {h} : h ∈ D → h ⊔ 0 ∈ D
  symm {g h} : g ∈ D → h ∈ D → Δ g h = Δ h g
  nonneg {h} : h ∈ D → 0 ≤ Δ h h
  orth {h} : h ∈ D → Δ (h ⊔ 0) (-h ⊔ 0) = 0
  shift_mem {h} (a) : h ∈ D → h.comp (shift a) ∈ D
  Δ_shift {h} (a) (g : C(X, ℝ)) : h ∈ D → Δ (h.comp (shift a)) (g.comp (shift a)) = Δ h g
  scale_mem {h} (k) : h ∈ D → h.comp (scale k) ∈ D
  Δ_scale {h} (k) (g : C(X, ℝ)) : h ∈ D → Δ (h.comp (scale k)) (g.comp (scale k)) = Δ h g
  unit : ∃ C, ∀ (S : Finset C(X, ℝ)), ∀ ε > 0, ∃ g ∈ D, ‖Δ g‖ ≤ C ∧ ∀ h ∈ S, ∀ a, |Δ g (h.comp (shift a)) - (h (shift a zero) - h inf)| ≤ ε
  poles {K} (b : A) : K ∈ 𝓝 (0 : Fin n → 𝔸) → ∀ ε > 0, ∃ W W', IsPole D Δ ((fun u => shift (tor u) zero) '' K) W ∧
    IsPole D Δ ((fun u => shift (b + tor u) zero) '' K) W' ∧ ∀ h : C(X, ℝ), ‖h‖ ≤ 1 → ∀ s t, (∀ u ∈ K, s ≤ h (shift (tor u) zero)) →
      (∀ u ∈ K, h (shift (b + tor u) zero) ≤ t) → ∀ᶠ i in atTop, s - t - ε ≤ Δ (W i - W' i) h
  polar_inf {U} : U ∈ 𝓝 inf → ∀ ε > 0, ∃ g ∈ D, ‖Δ g‖ ≤ ε ∧ 1 ≤ g inf ∧ ∀ x ∉ U, g x ≤ 0
  polar_tor : ∃ K ∈ 𝓝 (0 : Fin n → 𝔸), ∃ K', IsCompact K' ∧ ∀ U ∈ 𝓝ˢ ((fun u => shift (tor u) zero) '' K'), ∀ ε > 0,
    ∃ g ∈ D, ‖Δ g‖ ≤ ε ∧ (∀ u ∈ K, 1 ≤ g (shift (tor u) zero)) ∧ ∀ x ∉ U, g x ≤ 0

end Grand.Ball
