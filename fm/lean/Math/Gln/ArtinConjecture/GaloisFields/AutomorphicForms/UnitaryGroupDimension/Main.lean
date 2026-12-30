import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.MultiplicityBound
set_option autoImplicit false
open NumberField

theorem ArtinGalois.UnitaryFormCount.dDim_holds : ArtinGalois.UnitaryFormCount.ConstituentContribution := by
  unfold ArtinGalois.UnitaryFormCount.ConstituentContribution ArtinGalois.UnitaryFormCount.ForallHyperspecialFrames
  intro k _ _ B _ _ _ _ _ N C S A F l hU hN h1 hD hH d Λ σ₀ hΛ
  obtain ⟨n, rfl⟩ := hN
  obtain rfl : C = UnitaryLift.cA k := UnitaryBaseChange.DefiniteUnitaryForms₃.adConj_unique _ _
  exact ⟨d * ((2 * n + 1) * d) ^ S.card, fun w₁ h₁ m θ π σ hs₁ hC _ =>
    ArtinGaloisProofs.UnitaryFormDimension.main F l hU (by omega) hD hH Λ hΛ w₁ h₁ m θ π σ hs₁ hC⟩
