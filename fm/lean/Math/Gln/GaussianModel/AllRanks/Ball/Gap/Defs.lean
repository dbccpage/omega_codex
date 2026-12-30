import Gln.GaussianModel.AllRanks.Ball.Radii

noncomputable section
namespace Grand.Ball.Gap
open MeasureTheory Filter Topology Set

variable {n : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℚ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousConstSMul ℚ Q]

def Within (σ : C(Q, ℝ) →ₗ[ℝ] ℝ) (Z : Set Q) (C : ℝ) : Prop := ∀ f : C(Q, ℝ), (∀ x ∈ Z, |f x| ≤ 1) → |σ f| ≤ C

def shift (x : Q) (g : C(Q, ℝ)) : C(Q, ℝ) := ⟨fun y => g (x + y), by fun_prop⟩
def scale (k : ℚ) (g : C(Q, ℝ)) : C(Q, ℝ) := ⟨fun y => g (k • y), by fun_prop⟩

variable (n Q) in
structure Motion where
  j : (Fin n → 𝔸) →ₗ[ℚ] Q
  continuous_j : Continuous j
  D : Submodule ℝ C(Q, ℝ)
  Δ : C(Q, ℝ) →ₗ[ℝ] C(Q, ℝ) →ₗ[ℝ] ℝ
  compact {g} : g ∈ D → HasCompactSupport g
  within {g} : g ∈ D → ∃ C, Within (Δ g) (tsupport g) C
  bump {Z U : Set Q} : IsCompact Z → U ∈ 𝓝ˢ Z → ∃ g ∈ D, 0 ≤ g ∧ g ≤ 1 ∧ (∀ x ∈ Z, g x = 1) ∧ ∀ x ∉ U, g x = 0
  mul_mem {g h} : g ∈ D → h ∈ D → g * h ∈ D
  conv_mem {g σ Z C} : g ∈ D → IsCompact Z → Within σ Z C → ∃ h ∈ D, ∀ x, h x = σ (shift x g)
  symm {g h} : g ∈ D → h ∈ D → Δ g h = Δ h g
  pos {g} : g ∈ D → g ≠ 0 → 0 < Δ g g
  cubic {g} : g ∈ D → 3 * Δ (g ^ 2) (g ^ 2) = 4 * Δ g (g ^ 3)
  shift_mem {g} (x) : g ∈ D → shift x g ∈ D
  Δ_shift {g} (x f) : g ∈ D → Δ (shift x g) (shift x f) = Δ g f
  scale_mem {g k} : k ≠ 0 → g ∈ D → scale k g ∈ D
  Δ_scale {g k} (f) : k ≠ 0 → g ∈ D → Δ (scale k g) (scale k f) = Δ g f
  pole {K} {Z : Set Q} : K ∈ 𝓝 (0 : Fin n → 𝔸) → IsCompact Z → ∃ (w : C(Q, ℝ)) (W : ℕ → C(Q, ℝ)) (N : Set Q) (C : ℝ), IsCompact N ∧ Monotone W ∧
    (∀ i, W i ∈ D ∧ 0 ≤ W i ∧ tsupport (W i) ⊆ N ∧ Within (Δ (W i)) N C) ∧
    ∀ g ∈ D, tsupport g ⊆ Z → (∀ x, |g x| ≤ 1) → (∀ u ∈ K, 1 / 2 ≤ g (j u)) → ∃ i, 1 / 4 ≤ Δ g (w + W i)

def Motion.mean (M : Motion n Q) {ℓ} (ι : Euc (Fin ℓ) → Q) (φ : (Fin n → 𝔸) → ℝ) (t : ℝ) (g : Q → ℝ) : ℝ :=
  ∫ x, gaussianDensity t x * ∫ u, φ u * g (M.j u + ι x)

structure Euclid (M : Motion n Q) extends Graph n where
  ι : Euc (Fin ℓ) →ₗ[ℚ] Q
  continuous_ι : Continuous ι
  mem_H (z) : z ∈ H ↔ ι z.1 + M.j z.2 = 0
  escapes {Z} : IsCompact Z → ∃ x, ι x ∉ Z
  liouville {f : C(Q, ℝ)} {C} : (∀ y, |f y| ≤ C) → (∀ g ∈ M.D, M.Δ g f = 0) → ∀ x, f (ι x) = f 0
  mean_le {φ t N} : IsProfile φ → 0 < t → IsCompact N → ∀ C, ∃ C', ∀ g ∈ M.D, 0 ≤ g → tsupport g ⊆ N → Within (M.Δ g) N C → ∀ y, M.mean ι φ t (shift y g) ≤ C'
  pot : ((Fin n → 𝔸) → ℝ) → ℝ → ℝ → C(Q, ℝ)
  potential_spec {φ s t g} : IsProfile φ → 0 < s → s ≤ t → g ∈ M.D → M.Δ g (pot φ s t) = M.mean ι φ s g - M.mean ι φ t g
  potential_tendsto_zero {φ s t} : IsProfile φ → 0 < s → s ≤ t → Tendsto (pot φ s t) (cocompact Q) (𝓝 0)
  potential_nonneg₂ {φ s t} : IsProfile φ → 0 < s → s ≤ t → 0 ≤ pot φ s t
  potential_support {φ s t y} : IsProfile φ → 0 < s → s ≤ t → pot φ s t y ≠ 0 → ∃ x u, φ u ≠ 0 ∧ y = M.j u + ι x
  potentialZeroEqLintegral {φ s t} : IsProfile φ → 0 < s → s ≤ t → ENNReal.ofReal (pot φ s t 0) = ∫⁻ u, .ofReal (φ u) ∂between toGraph.μ s t
  potential_far {φ} : IsProfile φ → ∃ Z C, IsCompact Z ∧ ∀ s ∈ Ioc 0 1, ∀ y ∉ Z, pot φ s 1 y ≤ C

end Grand.Ball.Gap
