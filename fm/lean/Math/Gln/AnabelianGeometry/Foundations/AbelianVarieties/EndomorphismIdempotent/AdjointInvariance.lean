import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EndomorphismIdempotent.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Models.FinitelyGeneratedFieldOfDefinition

noncomputable section

open Classical

namespace PadicSections.G.AdjointInvariance

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians Matrix

theorem ok_of_k0_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {k k' : Type} [Field k] [Algebra K k]
    [Algebra k Ω] [IsScalarTower K k Ω] [Field k'] [Algebra K k'] [Algebra k' Ω] [IsScalarTower K k' Ω]
    {p h : ℕ} {T : ThetaVarietyData K Ω} (h0 : k0 K k Ω = k0 K k' Ω) (hT : T.IsThetaVariety p k h) : T.IsThetaVariety p k' h := by
  obtain ⟨o1, o2, o3, o4, o5a, o5b, o5c, o5d, o5e, o5f, o5g, o5h, o6a, o6b, o6c, o6d, o7, o8, o9, o10,
    o11, o12, o13⟩ := hT
  exact ⟨o1, o2, o3, o4, o5a, o5b, o5c, o5d, o5e, o5f, o5g, o5h, o6a, o6b, o6c, o6d, h0 ▸ o7, h0 ▸ o8,
    o9, o10, h0 ▸ o11, o12, o13⟩

theorem adjoint_congr_definitionField {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (T0 : ThetaVarietyData k Ω)
    (f : T0.M → IntermediateField k Ω) (hf : f = T0.fl) (u u' : ThetaQuotientGroup T0 →+ ThetaQuotientGroup T0) :
    IsHeightPairingAdjoint k (T := { T0 with fl := f }) (T' := { T0 with fl := f }) u u' ↔ IsHeightPairingAdjoint k (T := T0) (T' := T0) u u' := by
  subst hf
  rfl

end PadicSections.G.AdjointInvariance
