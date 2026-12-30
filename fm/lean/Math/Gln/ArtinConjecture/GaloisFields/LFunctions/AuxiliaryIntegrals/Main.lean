import Gln.ArtinConjecture.GaloisFields.LFunctions.AuxiliaryIntegrals.AllFactors
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.LabelledConfigurationBounds

theorem ArtinGalois.AuxiliaryFactorMean.auxStepN_holds : ArtinGalois.AuxiliaryFactorMean.AuxStepN := by
  unfold ArtinGalois.AuxiliaryFactorMean.AuxStepN ArtinGalois.AuxiliaryFactorMean.AuxStep
  intro hT hEx c e₂ he₂ B W ax
  unfold TowerWithFamilies.EventuallyWithUniformConstant
  refine ⟨1, Real.exp (1 / (2 * c.y)), one_pos, fun i hTi => ?_⟩
  intro a o g l M Θ hl hg ha hX _ _ hΘ hΘs
  obtain ⟨hι, hι'⟩ := ArtinGaloisProofs.A6Aux.iota_pos_and_le ax i hTi
  have hY1 : 1 ≤ W.T i ^ e₂ := Real.one_le_rpow (by linarith [ax.T1 i]) he₂
  exact ArtinGaloisProofs.A6Aux.step_i hT hEx ax i hι hι' e₂ hY1 a o g l M Θ hl hg ha hX hΘ hΘs

theorem ArtinGalois.AuxiliaryFactorMean.auxAllN_holds : ArtinGalois.AuxiliaryFactorMean.AuxAllN := by
  unfold ArtinGalois.AuxiliaryFactorMean.AuxAllN ArtinGalois.AuxiliaryFactorMean.AuxAll
  intro hT hStep c e₂ he₂ B W ax
  obtain ⟨K₀, T₀, -, hS⟩ := hStep c e₂ he₂ B W ax
  unfold TowerWithFamilies.EventuallyWithUniformConstant
  refine ⟨1, max T₀ (Real.exp (1 / (2 * c.y))), one_pos, fun i hTi => ?_⟩
  obtain ⟨hι, hι'⟩ := ArtinGaloisProofs.A6Aux.iota_pos_and_le ax i (le_of_max_le_right hTi)
  have hY1 : 1 ≤ W.T i ^ e₂ := Real.one_le_rpow (by linarith [ax.T1 i]) he₂
  exact ArtinGaloisProofs.A6Aux.all_i hT ax i hι hι' e₂ hY1 (hS i (le_of_max_le_left hTi))
