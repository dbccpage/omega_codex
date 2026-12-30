import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.LiftConstruction
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.PurelyInseparableBase
import Gln.AnabelianGeometry.Foundations.Curves.LinearDescent.Main
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.DualDerivations

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ValuationDivisionOneDerivation : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω,
    C.IsCurveModel → ∀ (L : Subfield k) (F₁ : Subfield C.F), SL p L → IsFormOver₂ C L F₁ →
    ∀ D : Ω → Ω, DerOn (iO L) D → ∀ Δ : CoordinateDerivation₂ C,
    (∀ ks : C.F → Ω, IsKodairaSpencerMapAlongForm Δ L F₁ D ks → ∀ q ∈ B.LSp (2 • Δ.K₀), ks q = 0) →
    ∃ δ : C.F → C.F, DerOn F₁ δ ∧ (∀ b ∈ iO L, δ (algebraMap Ω C.F b) = algebraMap Ω C.F (D b)) ∧
      ∀ V : C.CurvePlace₂, ∀ f ∈ F₁, f ∈ V.1 → δ f ∈ V.1

end PadicSections.G.Mv

namespace PadicSections.G.ValuationDivision

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G PadicSections.G.UniformizerExactValuation PadicSections.G.SubfieldTranscendenceDegree

theorem conv {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (V : HPlace Ω F) (u a b τ : F)
    (hτ : IsUnif V τ) (k k' : ℤ) (hu : V.1.valuation u = V.1.valuation τ ^ (k - k'))
    (hab : V.1.valuation (u * a - b) ≤ V.1.valuation τ ^ k) :
    V.1.valuation (a - b * u⁻¹) ≤ V.1.valuation τ ^ k' := by
  have hne := unif_ne' V τ hτ
  have hu0 : u ≠ 0 := by
    intro h; rw [h, map_zero] at hu; exact zpow_ne_zero _ hne hu.symm
  have : a - b * u⁻¹ = u⁻¹ * (u * a - b) := by field_simp
  rw [this, map_mul, map_inv₀, hu]
  calc (V.1.valuation τ ^ (k - k'))⁻¹ * V.1.valuation (u * a - b)
      ≤ (V.1.valuation τ ^ (k - k'))⁻¹ * V.1.valuation τ ^ k := mul_le_mul_right hab _
    _ = V.1.valuation τ ^ k' := by
      rw [← zpow_neg, ← zpow_add₀ hne]; congr 1; ring

end PadicSections.G.ValuationDivision
