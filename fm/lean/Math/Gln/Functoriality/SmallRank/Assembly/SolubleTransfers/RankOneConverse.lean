import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ExactLifts
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.SolubleRadical
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MixedArtin
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.NonNormalTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.PlaceComparison
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.NormalClosure
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ExactTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.UnitaryNormalization
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TopFieldTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleClosureTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.DeepCharacterCandidates
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MackeyFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.SolubleClosureModels
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TemperedEverywhere
section
namespace SolubleTowers.M
open SolubleTowers.N
variable (A : SolubleTowers.Cv.G1A)
include A
theorem qa : ExactLiftsAllDegrees := exactLiftsInduction_of_converse (conv' ws xw syA de) (conv1A ws xw syA de A)
theorem ex : ExactTransferSolubleClosure := endX I Z ws syA (wXa I) qe cmp twF arthur_clozel_induction_baseChange (qa A)
theorem ew : WeakTransferSolubleClosure := endW I Z ws syA (wXa I) qe cmp twF arthur_clozel_induction_baseChange (qa A) infinitesimalCharArtin_holds bct ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds
theorem aa : StrongArtinAdmissible := strongArtinAdmissible_holds (ew A) eig monI vg mA mB v1 art
theorem nn : NonNormal := nonNormal automorphicTransferInputs_holds I (modelsInAlgClosure_of_towers twF) (plD I) twF (ew A) (aa A) (wXa I) (wXt I) tpall infta c4 core ab inf00
end SolubleTowers.M
end
section
namespace SolubleTowers
theorem nonNormal : NonNormal := M.nn N.g1A
theorem transfers_and_soluble_artin : SolubleTransferAdmissible.Transfers ∧ SolubleTransferAdmissible.SolubleArtin := transfers_and_solubleArtin_of_nonNormal nonNormal
theorem exactLifts : N.ExactTransferSolubleClosure := M.ex N.g1A
theorem weakLifts : N.WeakTransferSolubleClosure := M.ew N.g1A
end SolubleTowers
end
section
namespace SolubleTowers
open M N
theorem M.second_assembled_auxiliary_statement : TPa := tPa I (tPn I Z (t3n I Z spt (recSp Z) tpu) (bCn I ws xw exactLifts weakLifts) (baseChange_conjugate_members_finite_descents I ws xw exactLifts weakLifts)
  (deep_characters_unramified_at_places xH art) assembled_auxiliary_statement exactLifts ws syA (wXa I) twF art) qe cmp twF arthur_clozel_induction_baseChange nonUnitaryLifts_holds
theorem tensorAll' : TensorAll := tensorAll automorphicTransferInputs_holds I (modelsInAlgClosure_of_towers twF) (plD I) twF M.second_assembled_auxiliary_statement tpall (wXt I) infta
end SolubleTowers
end
section
namespace SolubleTowers
open M N
theorem temperedAll' : TemperedAll := temperedAll automorphicTransferInputs_holds I Z (modelsInAlgClosure_of_towers twF) UnitaryConverseTheorem.SolubleBaseChangeInduction.fieldX UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf infO tU tB automorphic_induction_statement_holds bco UnitaryConverseTheorem.SolubleBaseChangeInduction.locEx t4f t4i
variable (S : OneVariableTwistSeparation)
include S
theorem M.mx : ExactTransferTotallyRealCompositum := mixX I Z ws syA (wXa I) qe cmp twF arthur_clozel_induction_baseChange
  (g86 I ws syA art cmp twF S (finiteDeepCandidates_holds I ws xw syA cliffU (splitC I) ac twF art equalOrbitSums_holds mA xc (allDescentProperties_of_hypotheses I ws xw syA xc ac mA twF) (qa g1A)) (qa g1A) de)
  (xCM ws syA O.aiW O.bcW O.op4.op3.X2') exactLifts
theorem M.mw : WeakTransferTotallyRealCompositum := mixW I Z ws syA qe cmp twF arthur_clozel_induction_baseChange infinitesimalCharArtin_holds (infTc I (TotallyRealFunctoriality.archimedean_input_of_extended_form hx) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds (M.mx S)
theorem M.mt : MixedTransfers := mixedTransfers automorphicTransferInputs_holds I (plD I) (M.mw S) (wXa I) (modelsInAlgClosure_of_towers twF)
theorem M.si : StrongInside := strongInside ab (strongArtinRadical_holds I twF (M.mw S) (aa g1A) (brQ eig monI vg) mA mB vg v1 inf00) (modelsInAlgClosure_of_towers twF)
end SolubleTowers
end
