import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroModel.Nebentypus
import Gln.ArtinConjecture.GaloisFields.Families.ModelComparison.LevelZero
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.fMMod0cF_holds : ArtinGalois.Fam.LevelZeroNaturalModelFinOrder := by
  unfold ArtinGalois.Fam.LevelZeroNaturalModelFinOrder
  intro hOps _ _ _ B D c W0 _ hOK _ χ f0 hδ hμ hEv hle hunit I hI _ _ πU hπ
  have ho := ArtinGaloisProofs.LevelZeroOpenUniform.openI_comapOpenIdeal hδ hμ hEv hle I hI
  exact ArtinGaloisProofs.FiniteModelCoefficientChange.mod.modG_of_opHyp hOps W0 f0 hOK.2 hle hunit (ArtinGaloisProofs.FiniteModelCoefficientChange.invNebentypusAtWeightPoint_hom hμ hEv) I hI
    (ArtinGaloisProofs.LevelZeroOpenUniform.exists_uniform_opHyp_comapOpenIdeal W0 hμ hEv I ho) (fun o => hEv.1.1 o) πU hπ
