import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.TraceInTower

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def RationalPlaceUniformizer : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (a : K), Transcendental ka a → ∀ (c : ka) (x : B.HPlace ka K),
    x.1.valuation (a - algebraMap ka K c) < 1 →
    ∀ z ∈ IntermediateField.adjoin ka ({a} : Set K), x.1.valuation z < 1 →
      z / (a - algebraMap ka K c) ∈ x.1

theorem pos_of_zpow_lt_one_of_lt_one₂ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (hγ : γ < 1) {k : ℤ}
    (hk : γ ^ k < 1) (h0 : γ ^ k ≠ 0) : 0 < k := by
  by_contra hk0
  push Not at hk0
  obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hk0
  rw [hm, zpow_neg, zpow_natCast] at hk h0
  have hm0 : γ ^ m ≠ 0 := fun h => h0 (by rw [h, inv_zero])
  have : 1 ≤ (γ ^ m)⁻¹ := (one_le_inv_iff₀).2 ⟨zero_lt_iff.2 hm0, pow_le_one₀ zero_le (le_of_lt hγ)⟩
  exact absurd hk (not_lt.2 this)

theorem valuation_algebraMap_const_eq_one₁₀ {ka K : Type} [Field ka] [Field K] [Algebra ka K] (V : B.HPlace ka K)
    {c : ka} (hc : c ≠ 0) : V.1.valuation (algebraMap ka K c) = 1 := by
  have h1 : V.1.valuation (algebraMap ka K c) * V.1.valuation (algebraMap ka K c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h3 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  refine le_antisymm h3 (not_lt.1 fun hlt => ?_)
  have := lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h1] at this
  exact lt_irrefl _ this

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
