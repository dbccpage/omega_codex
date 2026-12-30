import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeakInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ArtinRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.GeneralBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.GammaFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SplitLocalIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanFactors
namespace CMBaseChange
open AutomorphicTensorProduct
theorem lh (I : LocalLanglandsCorrespondence.GlobalFamilyInputs) : LocalLanglandsInputs₂ := ⟨I.gl, LocalLanglandsCorrespondence.end1_holds I, LocalLanglandsCorrespondence.M.ri, LocalLanglandsCorrespondence.M.rt, LocalLanglandsCorrespondence.M.et I, LocalLanglandsCorrespondence.M.pg I.gl, LocalLanglandsCorrespondence.M.sg I, LocalLanglandsCorrespondence.M.tg I⟩
theorem c16 (H : LocalLanglandsInputs₂) (BT : BaseChangeForTwistsUniform) (g : TotallyRealFunctoriality.BCg) : TotallyRealFunctoriality.WeakInductionBaseChangeOverBase ∧ TotallyRealFunctoriality.CMExtensionIsobaricStatement ∧ TensorProductLocalParameters.CMInductionBaseChangeExist :=
  have a := weakInduction_cm_holds H.I BT
  have xa := exA H f0 f1 (cyclicStepTranslation_holds f1) a (weakInduction_exact_at_split_places H a)
  have b := weakBaseChange_cm_holds H a g xa
  ⟨weakInductionBaseChangeOverBase_of_AIa_BCa a b, x16 (xA H f0 b (xBM H a)) (xBM H a), cmInductionBaseChangeExist_of_AIa_BCa a b xa (exB H (xBM H a))⟩
theorem cm_induction_and_baseChange (I : LocalLanglandsCorrespondence.GlobalFamilyInputs) (BT : BaseChangeForTwistsUniform) (hx : TotallyRealFunctoriality.MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) : TotallyRealFunctoriality.WeakInductionBaseChangeOverBase ∧ TotallyRealFunctoriality.CMExtensionIsobaricStatement ∧ TensorProductLocalParameters.CMInductionBaseChangeExist ∧ C5w ∧ TotallyRealFunctoriality.C5k :=
  have c := c16 (lh I) BT (TotallyRealFunctoriality.baseChange_of_induction_cm I.gl TotallyRealFunctoriality.split_places_finite_extension (TotallyRealFunctoriality.g1g I.gl) (TotallyRealFunctoriality.local_identities_at_split_place I.gl) (TotallyRealFunctoriality.base_change_archimedean hx hd))
  have c5 := c5w I.gl f0 (weakInduction_cm_holds I.gl BT)
  ⟨c.1, c.2.1, c.2.2, c5, c5k (LocalLanglandsCorrespondence.M.vi I) c5⟩
end CMBaseChange
