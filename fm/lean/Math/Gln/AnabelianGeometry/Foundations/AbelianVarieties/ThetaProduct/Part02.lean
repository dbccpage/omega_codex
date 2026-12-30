import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.ConjugateGenericPoints

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductPart02

def ThetaProductClause : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T'.IsThetaVariety p k h' →
    ∀ L, IsAlgClosedFiniteTrdeg L → ∀ X, (ThetaVarietyData.prod T T').Gen (h + h') L X → ∀ Y, ∃ s : Sp Ω,
      s.IsSpecializationOver L ∧ (ThetaVarietyData.prod T T').red s X - Y ∈ (ThetaVarietyData.prod T T').Λ

theorem p6d_of (hs : ThetaProductClause) : Statements₆.P6d := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' L hL X hX
  refine ⟨ThetaProductPointSplitting.theta_ne T T' hT hT' L hL X hX, fun Y => ?_⟩
  obtain ⟨s, hsL, hsY⟩ := hs p K k Ω hp hU h h' T T' hT hT' L hL X hX Y
  exact ⟨s, hsL, hsY, fun hY => ThetaProductGaloisAction.sigma_part hp hU T T' hT hT' L hL X Y hX hY⟩

end ThetaProductPart02

end PadicSections.G.ThetaVarieties
