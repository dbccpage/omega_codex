import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Places
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Tower
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.DefiniteForms
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.BaseChangeTransfer
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Grouping
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Congruences
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Family
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.CountArithmetic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GeneralLinearCount.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigensystemFiniteness.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.Main
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.NonemptyTowersLemmas
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Gln.Functoriality.SmallRank.Assembly.UnitaryBaseChange.DefiniteUnitaryGroups
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy

theorem uIn_holds : UIn :=
  ⟨UnitaryBaseChange.abstract_ascent, UnitaryBaseChange.abstract_descent, UnitaryBaseChange.inp AutomorphicTensorProduct.CoreHypothesesAssembly.SP_unitaryIsobaricStrongMultiplicityOne AutomorphicTensorProduct.CoreHypothesesAssembly.globalization_holds₂,
    UnitaryBaseChange.hp' AutomorphicTensorProduct.CoreHypothesesAssembly.SP_unitaryIsobaricStrongMultiplicityOne AutomorphicTensorProduct.CoreHypothesesAssembly.globalization_holds₂ AutomorphicTensorProduct.CoreHypothesesAssembly.rankinSelberg_auxiliary_hypothesis AutomorphicTensorProduct.CoreHypothesesAssembly.rankinSelberg_second_hypothesis (SimpleTraceFormula.globalJacquetLanglandsTransfer_of AutomorphicTensorProduct.CoreHypothesesAssembly.SP_unitaryIsobaricStrongMultiplicityOne AutomorphicTensorProduct.CoreHypothesesAssembly.globalization_holds₂),
    UnitaryBaseChange.gd', UnitaryBaseChange.ida, UnitaryBaseChange.count UnitaryBaseChange.soft⟩

theorem countGood (h2 : Lem2) (hD : DefiniteUnitaryFormCount) {p : ℕ} [Fact p.Prime] {C : Const p} {k : DworkFamily.St.Fld} [NumberField k]
    [IsCMField k] {w : ℕ} (hk : IsGround C k) (hN : p - 1 ∣ 2 * C.b) (hp : p < C.N) (hw : 2 * (p ^ 2 - 1) ∣ w)
    (ι : PadicAlgCl p ≃+* ℂ) : CountGoodP C k w ι :=
  countOfH_holds ArtinGalois.AutomorphyLiftingGlobalData.floorFin_holds p C k w ι
    (familyH_holds h2 hD ArtinGalois.GL.theta_holds ArtinSoluble.X.A12.NeIn.e1
      (ArtinGalois.AutomorphyLiftingGlobalData.ellipticSupercuspidalOfDictionary_holds ArtinSoluble.X.A12.NeIn.autD ArtinSoluble.X.A12.NeIn.e1) placesY_holds towerY_holds
      (formsH_holds UnitaryBaseChange.gd') (transferH_holds uIn_holds ArtinSoluble.X.A12.NeIn.autD ArtinSoluble.X.A12.NeIn.e1)
      (groupH_holds uIn_holds) (satakeCongruenceOfAutomorphy_holds ArtinSoluble.X.A12.NeIn.autD) p C k w ι hk hN hp hw)

end ArtinAllFieldsProofs.EligibleFormCount.Count
