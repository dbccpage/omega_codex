import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.Statements

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def GaloisMovesForms : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → ∀ (Δ : CoordinateDerivation₂ C)
    (σ : Ω ≃ₐ[K] Ω), (∀ c ∈ k0 K k Ω, σ c = c) → ∀ (D : C.Dv) (x : C.F), x ∈ Δ.FormsWithBoundedPoles D →
      (C.lift σ).σ x ∈ Δ.FormsWithBoundedPoles (C.gs σ D)

theorem ne_zero_of_isUnif₆ {K F : Type} [Field K] [Field F] [Algebra K F] (V : B.HPlace K F) (t : F)
    (hu : B.IsUnif V t) : t ≠ 0 := by
  rintro rfl
  apply V.2.2
  rw [eq_top_iff]
  intro x _
  by_contra hx
  have hinv : x⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem x).resolve_left hx
  have hv : V.1.valuation x⁻¹ < 1 := by
    have h1 : 1 < V.1.valuation x := by
      by_contra h2
      exact hx ((V.1.valuation_le_one_iff x).1 (not_lt.1 h2))
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1
  have h3 := hu.2 x⁻¹ hv
  rw [map_zero] at h3
  have h4 : x⁻¹ = 0 := (map_eq_zero _).1 (le_antisymm h3 zero_le)
  exact hx (inv_eq_zero.1 h4 ▸ V.1.zero_mem)

theorem mul_mem_LSp_sub {K F : Type} [Field K] [Field F] [Algebra K F] (f : F) (A E : B.HDiv K F)
    (hf : B.IsDivOf K F f E) : ∀ x ∈ B.LSp A, f * x ∈ B.LSp (A - E) := by
  intro x hx
  have hle : B.LSp A ≤ (B.LSp (A - E)).comap (LinearMap.mulLeft K f) := by
    rw [B.LSp, Submodule.span_le]
    intro y hy
    show f * y ∈ B.LSp (A - E)
    apply Submodule.subset_span
    intro V t ht
    have h1 := hy V t ht
    have h0 : V.1.valuation t ≠ 0 := (map_ne_zero _).2 (ne_zero_of_isUnif₆ V t ht)
    rw [map_mul, hf V t ht]
    calc V.1.valuation t ^ E V * V.1.valuation y ≤ V.1.valuation t ^ E V * V.1.valuation t ^ (-A V) :=
          mul_le_mul_right h1 _
      _ = V.1.valuation t ^ (-(A - E) V) := by
          rw [← zpow_add₀ h0]
          congr 1
          simp only [Finsupp.coe_sub, Pi.sub_apply]
          ring
  exact hle hx

end PadicSections.G.Mv
