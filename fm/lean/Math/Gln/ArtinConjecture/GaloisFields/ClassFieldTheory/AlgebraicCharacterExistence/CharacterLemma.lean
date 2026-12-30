import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.AlgebraicCharacter

set_option autoImplicit false

open scoped NumberField Pointwise
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.Data

noncomputable section

theorem ArtinGalois.BNodes14.characterExistsOfAlgebraic_holds : ArtinGalois.BNodes14.CharacterExistsOfAlgebraic := by
  unfold ArtinGalois.BNodes14.CharacterExistsOfAlgebraic
  intro hA hP
  unfold ArtinGalois.BNodes12.CrystallineCharacterExistsGeSeven LemmaB1_2
  intro p _ E j hp hE hS Mf hEM hfd hcm hu w hw
  obtain ⟨ν, hν⟩ := hA p E j hp hE hS Mf hEM hfd hcm hu w hw
  exact hP p E Mf j w ν hfd hν
