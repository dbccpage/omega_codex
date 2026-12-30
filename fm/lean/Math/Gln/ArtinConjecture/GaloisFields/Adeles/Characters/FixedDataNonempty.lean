import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.GenericityFixedData
import Gln.ArtinConjecture.GaloisFields.Adeles.Characters.StandardNontrivial
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.ParameterGenericNonempty.fixedData_nonempty : ArtinGalois.AutomorphicHeckeAnalysis.ParameterGenericNonempty.FixDataNonempty := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ParameterGenericNonempty.FixDataNonempty
  intro k _ _ r _
  exact ArtinGaloisProofs.StandardAdelicCharacterNontrivial.fix_ne k r
