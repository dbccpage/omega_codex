import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.PeakElements
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ArchimedeanConstants
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.FunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SplitLocalIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.GeneralBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonunitarySums
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.SimpleSupercuspidalFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.TemperedAtInfinity
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.TwistLifting
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.BiquadraticBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.InfinitesimalBaseChange.CMExtension
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.Main
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Main
import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.RankFive
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicTensorProduct
structure Op1 : Prop where
  core : Core
  mb : MbX
  ac : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete
  ar : ArchimedeanWhittakerTheory.R.RealArchimedeanFactorCodiscrete
  t4i : TensorProductLocalParameters.T4i
theorem quadraticAutomorphicInduction_holds : BaseChangeAndInduction.AI2 := BaseChangeAndInduction.ai2 BaseChangeAndInduction.Main.converseTheorem_holds BaseChangeAndInduction.tate_thesis_unitary_hecke BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob AutomorphicTensorProduct.places BaseChangeAndInduction.Main.wOps BaseChangeAndInduction.Main.uniW
  RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.part RankinSelbergTheory.Main.ent RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds RankinSelbergTheory.Main.fe
namespace Op1
variable (O : Op1)
include O
omit O in
theorem upQ : UPq := twist_lifting_quadratic_cm BaseChangeAndInduction.Main.i1c (UnitaryWhittaker.R.cm_baseChange_totallyReal BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.poleX BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds)
theorem temperedOfSimpleSupercuspidal_holds : TemperedAtInfinityOfSimpleSupercuspidal := tempered_at_infinity_of_simple_supercuspidal O.core.gl v4 upQ 5 (CMBaseChange.ramanujan_almost_all_rank_le_five O.core) O.t4i (UnitaryWhittaker.infinitesimalCharacter_baseChange_totallyReal O.mb) RankinSelbergTheory.Main.ms
theorem aiQ : AIq := automorphic_induction_quadratic_step (UnitaryConverseTheorem.converse_theorem_cogdell_piatetskiShapiro SimpleTraceFormula.simpleSupercuspidal_types O.core.gl) quadraticAutomorphicInduction_holds upQ O.temperedOfSimpleSupercuspidal_holds localIdentity_goodPlace (local_factors_monomial_simple_supercuspidal SimpleTraceFormula.simpleSupercuspidal_types)
  (archimedean_quadratic_automorphic_induction O.mb O.ac O.ar (UnitaryWhittaker.infinitesimalCharacter_baseChange_totallyReal O.mb) RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.gj0) induction_datum_irreducible
theorem aI4 : BiquadraticInduction := ai4 O.aiQ
theorem bcG : BCg := baseChange_of_induction_cm O.core.gl split_places_finite_extension (g1g O.core.gl) (local_identities_at_split_place O.core.gl) (base_change_archimedean O.mb ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds)
theorem bC4 : BiquadraticBaseChangeExists := bc4 O.bcG O.aI4
theorem bcN : BCN := baseChange_of_isobaric_sums O.core.gl O.bC4
theorem dn : Down := down O.core.gl v4 O.aI4
theorem dn3 : DescentFromSplitSquares := descent_of_biquadraticInduction O.core.gl O.aI4
theorem T2 : TensorProductLocalParameters.T2 := t2 O.core.gl O.dn O.bC4 (finalT1 O.core)
theorem T1c : SatakeTensorOverCMFields := satakeTensorOverCMFields_of_baseChange O.core.gl O.dn O.bC4 (finalT1 O.core)
end Op1
end TotallyRealFunctoriality
