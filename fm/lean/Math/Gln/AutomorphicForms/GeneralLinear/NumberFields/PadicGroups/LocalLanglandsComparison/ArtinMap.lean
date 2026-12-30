import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.TwistsAndTensorProducts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.HeckeCharacterFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems

open NumberField RamanujanSelberg Matrix

namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open GeneralLinearForms.Local GeneralLinearForms.LocalBijection GeneralLinearForms.Deligne

namespace Artin
theorem character_eq_restrict_of_monodromy_zero (x : WeilDeligneTheory.Pt) (θ σ c) : character x (WeilDeligneTheory.parameterOfCharacter x θ) σ c = WeilDeligneTheory.chP x (WeilDeligneTheory.parameterOfCharacter x θ) σ := by
  rw [character, WeilDeligneTheory.chP, WeilDeligneTheory.parameterOfCharacter, Multiset.map_map, Multiset.map_map, Pi.multiset_sum_apply, Multiset.map_map]
  simp [WeilDeligneTheory.seg, TotallyRealAndCMFunctoriality.symPowerMatrix, trace]
end Artin

theorem s_artin : St_artin := by
  intro _ _ x r p i a par hr _ b d h w σ o
  refine LocalArtinMap₄.separate fun ξ => ?_
  let χ : x.Kˣ →* ℂˣ := Circle.toUnits.comp (LocalArtinMap₄.loc x.v ξ).toMonoidHom
  have c : Continuous ((Units.coeHom ℂ).comp χ) := continuous_subtype_val.comp (LocalArtinMap₄.loc x.v ξ).continuous
  have c' : Continuous χ := Units.continuous_iff.2 ⟨c, (c.comp continuous_inv).congr fun z => by simp⟩
  let π := (Irr.one x.v one_pos).twist _ c
  let g : CompletionLanglandsSubgroup (emb x i) := ⟨(w.1, 1), w.2⟩
  obtain ⟨ρ, -, e⟩ := b.parameter π
  have k := h π g σ o
  rw [show r _ (underlyingRep π) = _ from hr.gl1 χ c', WeilDeligneTheory.parameterOfQuasicharacter, Artin.character_eq_restrict_of_monodromy_zero, ← WeilDeligneTheory.parameterOfQuasicharacter, LocalCoefficients.Lift.chP_parQ_eq_recL x c', ← e, trace_fin_one, ← det_fin_one (ρ _)] at k
  have l := LinearMap.congr_fun (d 1 π ρ e g⁻¹) (1 : ℂ)
  rw [k, show toWeil g⁻¹ = w⁻¹ from rfl, map_inv] at l
  exact Circle.ext (by simpa [π, χ, det_partialScalar] using l.symm)

end GeneralLinearForms.LocalLanglandsComparisonSteps
