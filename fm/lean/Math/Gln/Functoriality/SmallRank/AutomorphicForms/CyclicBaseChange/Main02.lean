import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Main
import Gln.Functoriality.SmallRank.FieldTheory.SolubleExtensions.CyclicTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Temperedness
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.LiftingTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.LocalIdentities02
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.ArchimedeanTotallyComplex
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SupportExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.MonomialFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ArchimedeanTotallyComplex
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.WeakBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.RankinSelbergExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.CharacterOverBaseField
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.ArchimedeanMixedSignature
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ArchimedeanMixedSignature
import Gln.Functoriality.SmallRank.AutomorphicForms.InfinitesimalBaseChange.AnySignature
import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.IsobaricTensorProducts
import Gln.Functoriality.SmallRank.LFunctions.Asai.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
variable (I : AutomorphicTensorProduct.In) (hx : TotallyRealFunctoriality.MbX) (hB : ArchimedeanWhittakerTheory.R.BlockParameterFunctionalEquation) (hC : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete)
include I hx hB hC
theorem inf' : WeakBaseChangeInfinitesimalCharacter := infinitesimalCharacter_prime_cyclic ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds (UnitaryWhittaker.infinitesimalCharacter_baseChange_totallyComplex hx)
theorem up' : UPo := upOperator (UnitaryWhittaker.M.quadratic_baseChange_totallyComplex BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.poleX BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds)
theorem ai' : AIo := automorphicInduction_primeDegree (converse_theorem_cogdell_piatetskiShapiro SimpleTraceFormula.simpleSupercuspidal_types I) (up' I hx hB hC) locO monomial_local_factors irrO (archOc hx hC (inf' I hx hB hC)) 
  (archOm hx hB (UnitaryWhittaker.infinitesimalCharacter_baseChange_totallyComplex hx))
theorem bc' : BaseChangeOfAutomorphicInduction := bco I (converse_theorem_cogdell_piatetskiShapiro SimpleTraceFormula.simpleSupercuspidal_types I) monoB irrB (archBc hx hC (inf' I hx hB hC)) (archBm hx hC ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds)
theorem core' {r : ℕ} (t1 : AutomorphicTensorProduct.T1) (hd : TensorProductLocalParameters.Del r) (tf : TensorProductLocalParameters.T4f) (ti : TensorProductLocalParameters.T4i) : Core :=
  core fieldX tpInf (inf' I hx hB hC) (temperedCyclicDescent_of_temperedIffHalfIntegral (up' I hx hB hC) (inf' I hx hB hC) tpInf) (temperedFromInduction_of_halfIntegral hd ti tpInf) (ai' I hx hB hC)
    (bc' I hx hB hC) locEx (del109 I AutomorphicTensorProduct.fl (CMBaseChange.isobaric_tensor_product_nonunitary I (CMBaseChange.t1n I t1)) (anK I AutomorphicTensorProduct.fl (CMBaseChange.t1n I t1) CMBaseChange.asH) exists_finite_order_character_separated_conjugates) tf ti
theorem c3b_all {r : ℕ} (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (t1 : AutomorphicTensorProduct.T1) (hd : TensorProductLocalParameters.Del r) (tf : TensorProductLocalParameters.T4f) (ti : TensorProductLocalParameters.T4i) : TotallyRealAndCMFunctoriality.SolubleExtensionFieldCase :=
  c3b S (TotallyRealFunctoriality.smf I) tpInf (core' I hx hB hC t1 hd tf ti)
end UnitaryConverseTheorem.SolubleBaseChangeInduction
