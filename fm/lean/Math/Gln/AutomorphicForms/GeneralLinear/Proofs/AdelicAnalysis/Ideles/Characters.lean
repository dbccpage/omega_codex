import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.CharacterOnPositiveReals

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleCharacters

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility → GeneralLinearForms.AdelicAnalysis.St_bas → GeneralLinearForms.AdelicAnalysis.AllIdeleLogNormProperties → GeneralLinearForms.AdelicAnalysis.St_char := by
  intro _ hp _ hl k _ _
  exact ⟨fun f => exists_centralCharacter_satake_prod hp f, fun χ hχ => exists_character_positiveRealIdele_eq_exp (hl k) χ hχ⟩

end GeneralLinearForms.Proofs₂.IdeleCharacters
