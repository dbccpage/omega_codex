import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankTwoSurfaceStatement

namespace PadicSections
namespace MagnusFiltration

open Matrix

def RankTwoSurfaceWordsDivisible : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 3 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : Fin g × Bool → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (Fin g × Bool → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (e : Fin 2 → (Fin g × Bool → ℤ_[p])),
    LinearIndependent (ZMod p) (fun k i => PadicInt.toZMod (e k i)) →
  ∀ (w : ℕ), 2 ≤ w →
  ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod p) A) (X : Type) (_ : Fintype X)
    (_ : DecidableEq X) (D : WordData p A X)
    (κ : (Fin g × Bool → ℤ_[p]) ≃ₗ[ℤ_[p]] (X → ℤ_[p])) (gen : X → F)
    (der : Matrix X X (ZMod p) → A →ₗ[ZMod p] A),
    κ (e 0) = Pi.single (D.x true) 1 ∧ κ (e 1) = Pi.single (D.x false) 1 ∧
    (∀ a, κ (ab (gen a)) = Pi.single a 1) ∧
    (∀ M a, der M (D.l a) = ∑ b, M b a • D.l b) ∧
    (∀ M n f, D.pr n (der M f) = der M (D.pr n f)) ∧
    (∀ (c : ZMod p) n f, D.pr n (der (c • 1) f) = (c * n) • D.pr n f) ∧
    ∀ Λ : LinData p A, Λ.pr = D.pr → Λ.Lie = D.Lie →
      (∀ z : W p, Λ.ι z = z.1 • D.l (D.x true) + z.2 • D.l (D.x false)) →
      (∀ z f, Λ.ad z f = Λ.ι z * f - f * Λ.ι z) →
    ∃ Φ : Filt Λ F w,
      (∀ m, (Φ.S m).Normal ∧ IsOpen (Φ.S m : Set F) ∧ IsClosed (Φ.S m : Set F) ∧
        ∀ φ : MulAut F, Continuous φ → ∀ f ∈ Φ.S m, φ f ∈ Φ.S m) ∧
      (⨅ m, Φ.S m) = ⊥ ∧
      (∀ m m', w ≤ m → w ≤ m' → ⁅Φ.S m, Φ.S m'⁆ ≤ Φ.S (m + m')) ∧
      (∀ a, Φ.σ w (gen a) = D.l a) ∧
      (∀ m, w ≤ m → ∀ f ∈ Φ.S m, ∃ c : X → ℤ_[p], κ (ab f) = (p : ℤ_[p]) ^ (m - w) • c ∧
        D.pr 1 (Φ.σ m f) = ∑ a, (PadicInt.toZMod (c a)) • D.l a) ∧
      (∀ m m', w ≤ m → w ≤ m' → ∀ f ∈ Φ.S m, ∀ f' ∈ Φ.S m',
        Φ.σ (m + m') (f * f' * f⁻¹ * f'⁻¹) =
          Φ.σ m f * Φ.σ m' f' - Φ.σ m' f' * Φ.σ m f) ∧
      (∀ φ : MulAut F, Continuous φ → ∀ v, (∀ a, (gen a)⁻¹ * φ (gen a) ∈ Φ.S (w + v)) →
        ∀ m, w ≤ m → ∀ f ∈ Φ.S m, f⁻¹ * φ f ∈ Φ.S (m + v)) ∧
      (∀ φ : MulAut F, Continuous φ → ∀ (v : ℕ) (u : W p) (M : Matrix X X (ZMod p)), 1 ≤ v →
        (∀ a, (gen a)⁻¹ * φ (gen a) ∈ Φ.S (w + v) ∧
          Φ.σ (w + v) ((gen a)⁻¹ * φ (gen a)) = der M (D.l a) + Λ.ad u (D.l a)) →
        ∀ m, w ≤ m → ∀ f ∈ Φ.S m, f⁻¹ * φ f ∈ Φ.S (m + v) ∧
          Φ.σ (m + v) (f⁻¹ * φ f) = der M (Φ.σ m f) + Λ.ad u (Φ.σ m f)) ∧
      (∀ φ : MulAut F, Continuous φ → (∀ m, w ≤ m → ∀ f ∈ Φ.S m, f⁻¹ * φ f ∈ Φ.S (m + 1)) →
        ∀ n a, (gen a)⁻¹ * (φ ^ p ^ n) (gen a) ∈ Φ.S (w + n + 1) ∧
          D.pr 1 (Φ.σ (w + n + 1) ((gen a)⁻¹ * (φ ^ p ^ n) (gen a))) =
            Φ.σ (w + n + 1) ((gen a)⁻¹ * (φ ^ p ^ n) (gen a))) ∧
      (∀ k, k ≤ w → ∀ f, (∃ y : X → ℤ_[p], κ (ab f) = (p : ℤ_[p]) ^ k • y) → f ∈ Φ.S (w + k))

theorem rankTwoSurfaceWords_of_divisible (h : RankTwoSurfaceWordsDivisible) : RankTwoSurfaceWords := by
  intro p _ hp g hg F _ _ x hx ab hab hab1 hab2 e he w hw
  obtain ⟨A, iA, iA', X, iX, iX', D, κ, gen, der, h1, h2, h3, h4, h5, h6, hΛ⟩ :=
    h p hp g hg F x hx ab hab hab1 hab2 e he w hw
  refine ⟨A, iA, iA', X, iX, iX', D, κ, gen, der, h1, h2, h3, h4, h5, h6, ?_⟩
  intro Λ q1 q2 q3 q4
  obtain ⟨Φ, k1, k2, k3, k4, k5, k6, k7, k8, k9, -⟩ := hΛ Λ q1 q2 q3 q4
  exact ⟨Φ, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩

end MagnusFiltration
end PadicSections
