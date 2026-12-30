import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part10
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part11
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part15
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part16
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
namespace X
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.X.hodgeTate_weights_any_weight : X.HtW := X.htW
  (X.crystallineDistinctWeightsAnyLevel_of_TDim0 RankTwoModularityLifting.LI.patchMain ((FurtherClosedImplications.LF.X.s1S hGA1 hCRe) s) X.box ((FurtherClosedImplications.LF.X.crystallineWeightBounds_holds₂ hGA1 hCRe) s) (X.tameLiftingRingDimension_of_tameGalois _root_.TameTaylorWilesSystems.tameGal) ((FurtherClosedImplications.LF.X.galX hGA1 hCRe) s)) ((FurtherClosedImplications.LF.X.lifting_any_weight_cm_field hGA1 hCRe) s)
  ((FurtherClosedImplications.LF.X.lifting_monodromy_cm_field hGA1 hCRe) s) (FurtherClosedImplications.LF.E.upFS hGA1) bf tw E.at' ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galW hGA1) s) lifting_auxiliary_third_holds PolarisedDeformation.H.imUp TotallyRealFunctoriality.v4
end X
namespace LiftingStatements
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.LiftingStatements₂.lift2S : LiftingStatements.AutomorphyLiftingWeightAndMonodromy := LiftingStatements.automorphyLiftingWeightAndMonodromy_of_liftWF_liftMF ((FurtherClosedImplications.LF.X.lifting_any_weight_cm_field hGA1 hCRe) s) ((FurtherClosedImplications.LF.X.lifting_monodromy_cm_field hGA1 hCRe) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galW hGA1) s)
end LiftingStatements
end AutomorphyLifting
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting
include htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.spec : UnitaryTraceFormula.TwistedSpectralExpansion := UnitaryTraceFormula.spec_of htwistedSpectral
namespace E
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.E.gal0Main : GaloisRepresentationExistsEveryRank := (FurtherClosedImplications.LF.E.galS hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral))
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.E.auxiliary_main_statement_holds : TowerDescentEveryRank := (FurtherClosedImplications.LF.E.tower_descent hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral))
end E
namespace X
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.X.liftWMain : LiftW := (FurtherClosedImplications.LF.X.lifting_any_weight hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.X.liftMMain : LiftM := (FurtherClosedImplications.LF.X.lifting_monodromy hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.X.liftWFMain : LiftWF := (FurtherClosedImplications.LF.X.lifting_any_weight_cm_field hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.X.liftMFMain : LiftMF := (FurtherClosedImplications.LF.X.lifting_monodromy_cm_field hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.X.htWMain : HtW := (FurtherClosedImplications.LF.X.hodgeTate_weights_any_weight hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.X.thmBMain : SemisimpleAttachedRepresentations := (FurtherClosedImplications.LF.X.any_weight_main_theorem_of_spectral hGA1) (FurtherClosedImplications.LF.spec htwistedSpectral)
end X
namespace LiftingStatements
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.LiftingStatements₂.lift2 : LiftingStatements.AutomorphyLiftingWeightAndMonodromy := (FurtherClosedImplications.LF.LiftingStatements₂.lift2S hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)
end LiftingStatements
namespace LiftingStatements
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LF.LiftingStatements₂.lift : LiftingStatements.Lift := (FurtherClosedImplications.LF.LiftingStatements₂.liftS hGA1 hCRe) (FurtherClosedImplications.LF.spec htwistedSpectral)
end LiftingStatements
end AutomorphyLifting
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace Crystallinity
include htwistedSpectral in
theorem _root_.FurtherClosedImplications.Crystallinity₂.spec : UnitaryTraceFormula.TwistedSpectralExpansion := UnitaryTraceFormula.spec_of htwistedSpectral
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.Crystallinity₂.crW : CrW := (FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.crW hGA1 hCRe) (FurtherClosedImplications.Crystallinity₂.spec htwistedSpectral)
end Crystallinity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
namespace ModularityAssembly
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 : WeightZeroOrTowerImplication := weightZeroImplication_of_multiplicityOne (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt : WtC := wtC (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).aiW (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.reI' (ClosedImplications.AutomorphicImplications.T.reRes hGA1) (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.seed : Seed := seedOf (ModusPonensForm.ConditionalMainTheorem.parU hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.op2.smF (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.recS (ClosedImplications.AutomorphicImplications.T.op hGA1).aiW (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2' TotallyRealModularity.cc cusp (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.potentialModularity_galoisCM (e : SphericalBaseChangeExactCM) : PotentialModularityGaloisCMField :=
  potentialModularity_galois_cmField_implication ⟨(ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl, (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds⟩ (ModusPonensForm.main_theorem_of_hypothesis hGA1) TotallyRealModularity.chebotarevDegreeOne_holds cusp (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) e
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.closed_statement_of_hypothesis (e : SphericalBaseChangeExactCM) : EGc := egcOf (ClosedImplications.AutomorphicImplications.T.op hGA1).aiW (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.FirstModularityImplications.adj hGA1) (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl) TotallyRealModularity.trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) TotallyRealModularity.cc (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) e
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.satoTate_statement_holds : STc := satoTate_cmField_implication TotallyRealModularity.dn (ClosedImplications.AutomorphicImplications.satoTate2 hGA1) CyclicBaseChange.primeIdealThm TotallyRealModularity.gm TotallyRealModularity.quad
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.mod2 (L : Lift') (o : WeightZeroAssemblyHypotheses) : ModularAtConjugateGoodPlaces := mod2Of TotallyRealModularity.gm o.setup (chainOf L o.tmp (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.seed hGA1) o.imIrr) ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.potentialModularity_galoisCM hGA1) o.ex) ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.closed_statement_of_hypothesis hGA1) o.ex)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.modT (c : Core) (o : WeightZeroAssemblyHypotheses) : EllipticModularityOverCMFields := modTOf (EllipticTateModule.UnitaryHeckeCharacterCM.partialLFunction_entire RankinSelbergTheory.Main.part BaseChangeAndInduction.Main.glob)
  (modFOf cmCriterionAlgClosure_holds EllipticTateModule.UnitaryHeckeCharacterCM.asm' o.bigC ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.mod2 hGA1) c.lift o) (o.loc4 c.localGlobalPower))
end ModularityAssembly
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.final_of (o : WeightZeroAssemblyHypotheses) (c : Core) : Main := (mainOf ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.modT hGA1) c o) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.satoTate_statement_holds hGA1)).1
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.finalEnd_of (o : WeightZeroAssemblyHypotheses) (h : TwoCharactersForceCM) (c : Core) : ModularityOverCMViaEndomorphismRing := (mainOf ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.modT hGA1) c o) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.satoTate_statement_holds hGA1)).2 TotallyRealModularity.cmCrit h
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
namespace ModularityAssembly
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex : SphericalBaseChangeExactCM := exC (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.recT (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2'
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.tmp : WeightZeroTempered := weightZeroTempered_of_supercuspidalCorrespondence (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ModusPonensForm.main_theorem_of_hypothesis hGA1)
include hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.setup' : Setup := setup hCoh moret_bailly_twisted_modular_cm
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.loc4 : Loc4Of := loc4Of hCoh (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)
  TotallyRealModularity.totallyRealFieldWithFrobeniusPower_holds
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.own (b : BigImageTrichotomyCM) : WeightZeroAssemblyHypotheses := ⟨(FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.setup' hCoh), b, imIrr, (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.loc4 hGA1 hCoh), (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1), (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.tmp hGA1)⟩
end ModularityAssembly
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.final (c : Core) : Main := (FurtherClosedImplications.PotentialModularityResults.final_of hGA1) ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.own hGA1 hCoh) bigImageTrichotomyCM_holds) c
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.final1 (h : ModularityLiftingOnePlaceBound) (g : LGp) : Main := (FurtherClosedImplications.PotentialModularityResults.final hGA1 hCoh) ⟨lift1Of h, g⟩
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.finalB (h : ModularityLiftingOnePlaceBound) (g : LGp) : EllipticModularityCMField.Main := ellipticModularityCMField_of_main TotallyRealModularity.dn TotallyRealModularity.gm ((FurtherClosedImplications.PotentialModularityResults.final1 hGA1 hCoh) h g)
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.modF (h : ModularityLiftingOnePlaceBound) (g : LGp) : IsobaricModularityOverCMFields :=
  modFOf ModularityAssembly.cmCriterionAlgClosure_holds EllipticTateModule.UnitaryHeckeCharacterCM.asm' bigImageTrichotomyCM_holds ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.mod2 hGA1) (lift1Of h) ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.own hGA1 hCoh) bigImageTrichotomyCM_holds)) ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.loc4 hGA1 hCoh) g)
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.finalEnd (c : TwoCharactersForceCM) (h : ModularityLiftingOnePlaceBound) (g : LGp) : ModularityOverCMViaEndomorphismRing := (FurtherClosedImplications.PotentialModularityResults.finalEnd_of hGA1) ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.own hGA1 hCoh) bigImageTrichotomyCM_holds) c ⟨lift1Of h, g⟩
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
variable {k : Fld} [NumberField k] [IsCMField k]
include hGA1 in
set_option maxHeartbeats 800000 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.RankTwoIsobaricFunctionalEquation.cusp_functional_equation (π : Cusp k (Fin 2)) (hu : π.Unitary) (hcc : π.IsCC (Hecke.one k))
    (hinf : ∀ w : CP k, pz (π.parC w) = {1 / 2, -1 / 2} ∧ antiholomorphicExponents (π.parC w) = {1 / 2, -1 / 2}) :
    ∃ (L Λ : ℂ → ℂ) (A : ℝ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ 0 < A ∧ (w = 1 ∨ w = -1) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : TotallyRealModularity.Pl k => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (L s)) ∧
      (∀ s : ℂ, 0 < s.re → Λ s = (A : ℂ) ^ (s / 2) * Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧
      ∀ s, Λ (1 - s) = w * Λ s := by
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have := empty_case (k := k)
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, hPd, hε⟩ := (FurtherClosedImplications.ModularityImplications.EpsilonProduct.local_lFactor_dual_epsilon_eq hGA1) π
  have sd : ∀ v : TotallyRealModularity.Pl k, dualP (Cusp.par (ptV k v) π) = Cusp.par (ptV k v) π := fun v =>
    ((congrArg (fun c => Cusp.par (ptV k v) c) (TotallyRealModularity.ArchimedeanFactorCancellation.dual_self π hcc)).symm.trans
      (LocalCoefficients.Det.parOps (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) 2 (ptV k v) π).1).symm
  have hd : ∀ v (s : ℂ), (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := fun v s => by
    rw [hPd, hP, sd]
  obtain ⟨F, dF, -, lF⟩ := (RankinSelbergTheory.Main.ent k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J).1
    (fun t ⟨h, _⟩ => by omega)
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 2 1 π (Hecke.one k).cusp two_pos one_pos hu u'
  have G := hab π (Hecke.one k).cusp hu u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨C, A, hA, hE⟩ := (FurtherClosedImplications.ModularityImplications.EpsilonProduct.eps_prod hGA1) π ε hε
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    have : (fun s => ∏ᶠ v, ε v s) = fun s => C * (A : ℂ) ^ (-s) := funext hE
    rw [this]
    exact continuous_const.mul (continuous_neg.const_cpow (Or.inl (by exact_mod_cast hA.ne')))
  have hFE := TotallyRealModularity.ArchimedeanFactorCancellation.functional_equation_identity G J hd dF lF cE
  choose pa hpa hI using ind_ex π
  obtain ⟨c, c0, hg⟩ := RankinSelbergTheory.Main.gj0 k 2 π (Hecke.one k).cusp (fun w => isEmptyElim w) (fun w => isEmptyElim w)
    (fun w i => (pa w i).1) (fun w i => (pa w i).2) _ _ _ _ a b two_pos hu u' ⟨fun w => isEmptyElim w, hI⟩
    UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction.ind_one G
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Pi.zero_apply, add_zero] at hg
  choose h σ hσ hh hY using fun w => gam_cplx (pa w) (by rw [← hpa w]; exact (hinf w).1) (by rw [← hpa w]; exact (hinf w).2)
  have eY : ∀ t : ℂ, t ≠ 1 / 2 → (∏ w, ∏ i, RankinSelbergTheory.iC (pa w i).1 (t + (pa w i).2)) =
      (∏ w, h w t) * (Gammaℂ (t + 1 / 2))⁻¹ ^ (2 * Fintype.card (CP k)) := fun t ht => by
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => (hY w t ht).2.1
  have eY' : ∀ t : ℂ, 1 - t ≠ 1 / 2 → (∏ w, ∏ i, RankinSelbergTheory.iC (pa w i).1 (1 - t - (pa w i).2)) =
      (∏ w, h w (1 - t)) * (Gammaℂ (1 - t + 1 / 2))⁻¹ ^ (2 * Fintype.card (CP k)) := fun t ht => by
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => (hY w (1 - t) ht).2.2
  obtain ⟨Λ, w, dΛ, hw, hpos, hfe⟩ := TotallyRealModularity.ArchimedeanFactorCancellation.core (F := F) (a := a) (b := b) (E := fun s => ∏ᶠ v, ε v s)
    (H := fun t => ∏ w, h w t) (c := c) (σ := ∏ w, σ w) (C := C) (d := 2 * Fintype.card (CP k)) hA dF G.2.1 G.2.2.2.1
    hE (by rw [← Finset.prod_pow]; simp [hσ]) (fun s => by simp [hh, Finset.prod_mul_distrib])
    (fun s hs => Finset.prod_ne_zero_iff.2 fun w _ => (hY w s hs).1) hFE (fun s hs => by
      have h1 : 1 - s ≠ 1 / 2 := fun e => hs (by linear_combination -e)
      have := hg s
      rw [eY s hs, eY' s h1] at this
      exact this)
  refine ⟨F, Λ, A, w, dF, dΛ, hA, hw, fun s hs => (FurtherClosedImplications.ModularityImplications.EpsilonProduct.conv hGA1) π hu P hP (fun v s hs =>
    RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J v s hs) dF lF s hs,
    fun s hs => by rw [hpos s hs, two_mul_card_complexPlaces₃], hfe⟩
end ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicTensorProduct (Isob cf satI)
end ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
namespace ModularityOverCMFields.Zz
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicTensorProduct (Isob cf satI)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.AbelianFunctionalEquation.feC (hab : ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.FunctionalEquationHeckePair) : FEc := by
  intro k _ _ A hU hr hinf hp
  rcases ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.shape A hr with ⟨π, rfl⟩ | ⟨χ₁, χ₂, rfl⟩
  · have hu : π.Unitary := hU _ (Multiset.mem_singleton_self _)
    have hcc : π.IsCC (Hecke.one k) := TotallyRealModularity.cc k 2 π two_pos hu (hp.mono fun v h => by
      show (AutomorphicTensorProduct.sat (π.loc v)).prod = 1
      simpa [AutomorphicTensorProduct.satI] using h)
    have hi : ∀ w : CP k, pz (π.parC w) = {1 / 2, -1 / 2} ∧ antiholomorphicExponents (π.parC w) = {1 / 2, -1 / 2} := fun w => by
      have e1 := hinf w.1.embedding
      have e2 := hinf (ComplexEmbedding.conjugate w.1.embedding)
      simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] at e1 e2
      rw [RankinSelbergTheory.UnitaryExponents.inf_emb] at e1
      rw [RankinSelbergTheory.UnitaryExponents.inf_conj] at e2
      exact ⟨e1, e2⟩
    obtain ⟨L, Λ, A', w, h1, h2, h3, h4, h5, h6, h7⟩ := (FurtherClosedImplications.PotentialModularityResults.RankTwoIsobaricFunctionalEquation.cusp_functional_equation hGA1) π hu hcc hi
    have e : ∀ v : TotallyRealModularity.Pl k, LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) {cf π two_pos} = Cusp.par (ptV k v) π := fun v => by
      simp [LocalLanglandsCorrespondence.parI]
    exact ⟨L, Λ, A', w, h1, h2, h3, h4, fun s hs => by simpa only [e] using h5 s hs, h6, h7⟩
  · exact hab k χ₁ χ₂ hU hinf hp
end ModularityOverCMFields.Zz
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.mainZOf (hab : RankTwoIsobaricFunctionalEquation.FunctionalEquationHeckePair) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (hc : UnitarySimilitudeShimura.HasCoh) (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x2 : TotallyRealFunctoriality.X2) (tb : TotallyRealModularity.BaseChangeInductionTraces) (w0 : WeightZeroOrTowerImplication) (wt : WtC) (ex : SphericalBaseChangeExactCM) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (T : LocalLanglandsCorrespondence.ReciprocityTransport)
    (hs : TotallyRealFunctoriality.SmallExponentRigidity) (pg : TotallyRealModularity.PotentiallyGoodReduction) (no : TotallyRealModularity.NeronOggShafarevichPotentiallyGood) : IsobaricModularityOverCMFields → LGp → BigImageTrichotomyCM → HasseWeilCMField :=
  mainZOf' ((FurtherClosedImplications.PotentialModularityResults.AbelianFunctionalEquation.feC hGA1) hab) pu hc I S C bw x2 tb w0 wt ex fa T hs pg no
end ModularityOverCMFields
end
