import Gln.ArtinConjecture.GaloisFields.Assembly.HidaFamilies.AutomorphicHypothesesStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.HeckeMain
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.NormAndCentralCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.FiniteOrder
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ComplexParameters.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.FixedVectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.LocalCompatibility
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.Main02
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Main
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.UnramifiedAlmostEverywhere
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalVector
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterTriviality
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.FormToCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.CharacterToForm
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.WeilDeligne
set_option autoImplicit false
namespace ArtinGalois.Fam.FAsmD
open ArtinGalois.Fam

theorem automorphicInputsOfCited_holds : AutomorphicInputsOfCited := by
  intro _ hL hLLC h1b h3a h3b hA2i hPar
  have h1 : ArtinGalois.Fam.InTw := ArtinGalois.Fam.n_InTw_holds hLLC ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds
  have h2 : ArtinGalois.Fam.LocalParameterExistsUnique := (ArtinGalois.Fam.localParametersOfSameSpace_holds ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds).1
  have h3 : ArtinGalois.Fam.SatakeIffUnramifiedParameter := (ArtinGalois.Fam.localParametersOfSameSpace_holds ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds).2
  have h4 : ArtinGalois.Fam.ExistsSphericalCuspVector := ArtinGalois.Fam.sphericalVectorOfLocalParameters_holds₂ ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds h2 h3
  have h5 : ArtinGalois.Fam.StrongMultiplicityOneHypothesis := ArtinGalois.Fam.strong_multiplicity_one_holds h2 h3 ArtinGalois.Fam.uniqueComplexParameter_holds h4
  have h6 : ArtinGalois.Fam.CyclicBaseChangeHypothesis := (ArtinGalois.Fam.cyclic_baseChange_holds h1 h5 h1b).1
  have h7 : ArtinGalois.Fam.BaseChangeIsobaricSum := (ArtinGalois.Fam.cyclic_baseChange_holds h1 h5 h1b).2
  have h8 : ArtinGalois.Fam.BaseChangeExactUnramified := ArtinGalois.Fam.baseChangeUnramifiedOfMultOne_holds ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds h5 h1b
  have h9 : ArtinGalois.Fam.BaseChangeExactAtInfinity := ArtinGalois.Fam.baseChangeAtInfinityOfMultOne_holds₂ ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds h5 h1b
  have h10 : ArtinGalois.Fam.BaseChangeLocallyExact := ArtinGalois.Fam.baseChangeLocalOfFiniteInfinite_holds h8 h9
  have h11 : ArtinGalois.Fam.HeckeCharOfDeRhamCharacter := ArtinGalois.Fam.heckeCharOfUnramifiedAlmostEverywhere_holds ArtinGalois.Fam.inUnr_holds
  have h12 : ArtinGalois.Fam.NormCompositionOfLocalLanglands := ArtinGalois.Fam.F8B_hk2.n_j2_holds ArtinGalois.Fam.F8B_hk2.heckeCharTrivialOfAlmostAll_holds hL.cenParC hL.parC1 hL.normA
  have h13 : ArtinGalois.Fam.HeckeCharNormCompositionExact := h12 hLLC
  have h14 : ArtinGalois.Fam.F8B_hk3.ArtinReciprocityForward := ArtinGalois.Fam.F8B_hk3.n_Fwd_holds ArtinGalois.Fam.F8B_hk2.heckeCharTrivialOfAlmostAll_holds hL.cenParC hL.parC1
  have h15 : ArtinGalois.Fam.F8B_hk3.ArtinReciprocityBackward := ArtinGalois.Fam.F8B_hk3.n_Bwd_holds ArtinGalois.Fam.F8B_hk2.heckeCharTrivialOfAlmostAll_holds hL.cenParC hL.parC1
  have h16 : ArtinGalois.Fam.ArtinReciprocityOfLocalLanglands := ArtinGalois.Fam.F8B_hk3.n_join_holds h14 h15 ArtinGalois.Fam.F8B_hk3.wDl_holds ArtinGalois.Fam.F8B_hk3.wDp_holds
  have h17 : ArtinGalois.Fam.ArtinReciprocityTotallyComplex := h16 hLLC
  have h18 : ArtinGalois.Fam.CentralCharacterOfLocalLanglands := ArtinGalois.Fam.F8B_hk2.n_j4_holds ArtinGalois.Fam.F8B_hk2.heckeCharTrivialOfAlmostAll_holds hL.cenParC hL.parC1
  have h19 : ArtinGalois.Fam.CentralCharacterRankOneForm := h18 hLLC ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds
  have h20 : ArtinGalois.Fam.InRat := ArtinGalois.Fam.n_InRat_holds hA2i hPar h1b h5
  have h21 : ArtinGalois.Fam.F8B_lev.LocalComponentIsotypic := hL.isotypicOfSameSpace₂ ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds
  have h22 : ArtinGalois.Fam.N_InLev := ArtinGalois.Fam.F8B_lev.n_join_holds hL.levDn hL.levUp h21
  have h23 : ArtinGalois.Fam.InLev := h22 hLLC h5
  have h24 : ArtinGalois.Fam.InTor := ArtinGalois.Fam.n_InTor_holds hLLC
  exact ⟨h6, h7, h10, h1, h5, ⟨h11, h13, h17, h19⟩, h20, h23, h24, h1b, h3a, h3b, hLLC⟩

end ArtinGalois.Fam.FAsmD
