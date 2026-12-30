import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part07
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part11
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part12
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.E
open AutomorphicTensorProduct.TensorProductFromCohomology
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.E.upFS : T.UpF := T.upF global_property_holds exponent_finite_place_holds lifting_first_property_holds weakLiftFormalProperties_holds SP_unitaryIsobaricStrongMultiplicityOne BaseChangeAndInduction.Main.archimedeanBaseChange_holds ((ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)).bcW
  ((ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)).op4.op1.bC4 fieldConstructions_unconditional
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.E.inp : SpectralCrystallineHypotheses := ⟨s, (FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.crystallineEvenRankCM_holds₂ hGA1 hCRe) s⟩
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.E.descFS : T.BiquadraticDescent := T.biquadraticDescent_of_weakBaseChange ((ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)).op4.op1.dn ((FurtherClosedImplications.LF.E.galS hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) at' SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds
  ((ModusPonensForm.LL.LocalLanglandsConsequences.op hGA1)).bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.E.automorphy_lifting_step_cm : AutomorphyLiftingStepCM := automorphyLiftingStepCM_of ((FurtherClosedImplications.LF.E.liftGS hGA1 hCRe) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) ((FurtherClosedImplications.LF.liftGS hGA1 hCRe) s) (FurtherClosedImplications.LF.E.upFS hGA1) ((FurtherClosedImplications.LF.E.descFS hGA1 hCRe) s) at'
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.E.automorphy_lifting_split_cm : AutomorphyLiftingSplitCM := automorphyLiftingSplitCM_of ((FurtherClosedImplications.LF.E.automorphy_lifting_split hGA1 hCRe) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) (FurtherClosedImplications.LF.E.upFS hGA1) ((FurtherClosedImplications.LF.E.descFS hGA1 hCRe) s)
end AutomorphyLifting.E
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.infB' : InfinitesimalCharWeakBaseChange := infinitesimalCharWeakBaseChange_of_weakInduction (ClosedImplications.AutomorphicImplications.T.op hGA1).aiW (ClosedImplications.AutomorphicImplications.T.reRes hGA1) (ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl)
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.auxiliary_statement_holds : CommonInductionMember := comOf (ClosedImplications.AutomorphicImplications.T.op hGA1).aiW (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.FirstModularityImplications.adj hGA1) (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl) trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.residualPotentialAutomorphy_primeField (k : LgK) (s : IntersectionSolubleTotallyReal) : ResidualPotentialAutomorphy 6 entriesInPrimeField :=
  residual_potential_automorphy_primeField_implication BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob MoretBaillyTheory.twistedModularCurvePoint_holds (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) k s cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds (ClosedImplications.FirstModularityImplications.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds)
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.galU : GaloisRepParallelEvenWeight := galUOf HilbertGaloisRepresentation.patchG (HilbertGaloisRepresentation.splitCMFieldFamilyExists_holds QuaternionJacquetLanglands.U.exQ)
  (locUOf ((FurtherClosedImplications.LF.E.galS hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) existsConjugateTwistingCharacter_holds (FurtherClosedImplications.ModularityImplications.G.infB' hGA1) ((FurtherClosedImplications.ModularityImplications.G.bcU hGA1) (ModusPonensForm.main_theorem_of_hypothesis hGA1)) twoCharactersParallelWeight_holds BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂)
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.egU : DisjointCMDescent := disjointCMDescentImplication_holds ⟨(ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl, (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds⟩ ((FurtherClosedImplications.ModularityImplications.G.galU hGA1 hCRe) s) (FurtherClosedImplications.ModularityImplications.G.auxiliary_statement_holds hGA1) cuspidalityParallelWeight_holds (FurtherClosedImplications.ModularityImplications.G.infB' hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW
  (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.op2.tensorSymmetricClause_cmField (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl) (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) cc
include hGA1 hCoh hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.solU : SolubleDescentParallelWeight := (FurtherClosedImplications.ModularityImplications.G.solUOf hGA1 hCoh) ((FurtherClosedImplications.ModularityImplications.G.galU hGA1 hCRe) s) (FurtherClosedImplications.ModularityImplications.G.infB' hGA1) (ClosedImplications.SO.M.ac hGA1) (ModusPonensForm.main_theorem_of_hypothesis hGA1) (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl) trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1)
include hGA1 hCoh hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.fontaineMazurOddWeight_of_residual₂ (k : LgK) (C : ℕ) (Q : ResidualMatrixCondition) (h : 6 ≤ C) (r : ResidualPotentialAutomorphy C Q) : FontaineMazurOddWeight C Q :=
  fontaineMazur_oddWeight_implication ((FurtherClosedImplications.LF.E.automorphy_lifting_step_cm hGA1 hCRe) s) k ((FurtherClosedImplications.ModularityImplications.G.egU hGA1 hCRe) s) ((FurtherClosedImplications.ModularityImplications.G.solU hGA1 hCoh hCRe) s) C Q h r
end TotallyRealModularity.G
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.residualPotentialAutomorphy_six₂ : ResidualPotentialAutomorphy 6 entriesInPrimeField := (FurtherClosedImplications.ModularityImplications.G.residualPotentialAutomorphy_primeField hGA1 hCoh hSBg) lgK intersectionSolubleTotallyReal_holds
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCoh hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.fontaineMazurOddWeight_of_residualPotentialAutomorphy (C : ℕ) (Q : ResidualMatrixCondition) (h : 6 ≤ C) (r : ResidualPotentialAutomorphy C Q) : FontaineMazurOddWeight C Q := (FurtherClosedImplications.ModularityImplications.G.fontaineMazurOddWeight_of_residual₂ hGA1 hCoh hCRe) s lgK C Q h r
include hGA1 hCoh hSBg hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.fmS : FontaineMazurStatements.FontaineMazurParallelWeight := fontaineMazur_of_oddWeight ((FurtherClosedImplications.ModularityImplications.G.fontaineMazurOddWeight_of_residualPotentialAutomorphy hGA1 hCoh hCRe) s 6 entriesInPrimeField le_rfl (FurtherClosedImplications.ModularityImplications.G.residualPotentialAutomorphy_six₂ hGA1 hCoh hSBg)) lgK RamanujanSelberg.up
include hGA1 hCoh hSBg hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.sysS : FontaineMazurStatements.CompatibleSystemModularityParallel := sysOf ((FurtherClosedImplications.ModularityImplications.G.fmS hGA1 hCoh hSBg hCRe) s) bigImageParallelWeight_holds
end TotallyRealModularity.G
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
include htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.spec : UnitaryTraceFormula.TwistedSpectralExpansion := UnitaryTraceFormula.spec_of htwistedSpectral
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.fm : FontaineMazurStatements.FontaineMazurParallelWeight := (FurtherClosedImplications.ModularityImplications.G.fmS hGA1 hCoh hSBg hCRe) (FurtherClosedImplications.ModularityImplications.G.spec htwistedSpectral)
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.sys : FontaineMazurStatements.CompatibleSystemModularityParallel := (FurtherClosedImplications.ModularityImplications.G.sysS hGA1 hCoh hSBg hCRe) (FurtherClosedImplications.ModularityImplications.G.spec htwistedSpectral)
end TotallyRealModularity.G
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.H
open AutomorphicTensorProduct.TensorProductFromCohomology AutomorphyLifting AutomorphyLifting.E
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.H.automorphyLiftingFiniteness_holds : AutomorphyLiftingFiniteness := automorphyLiftingFiniteness_of_DimLe_of_At_of_ExpF RankTwoModularityLifting.LI.patchMain ((FurtherClosedImplications.LF.E.sys1 hGA1 hCRe) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) (AutomorphyLifting.T.suppV_of_copIrr PolarisedDeformation.C.copIrr) (AutomorphyLifting.T.smoothUnramifiedPoint_of_tameGalois _root_.TameTaylorWilesSystems.tameGal)
  PolarisedDeformation.C.copFlat PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta PerfectRingCohomology.dimLe at' exponent_finite_place_holds
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.H.serreLiftFiniteness_holds : KnF := knF global_property_holds (FurtherClosedImplications.LF.E.upFS hGA1) ((FurtherClosedImplications.LF.E.w2 hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) (FurtherClosedImplications.LF.potentiallyIwahoriLevel_holds₂ hGA1) bf AutomorphyLifting.tw at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.H.finC (h : RankTwoLocalRepLiftingStatement) : FinitenessOverCMField := finCOf BreuilKisin.deformationRing_hypotheses_holds lifting_auxiliary_third_holds fieldConstructions_unconditional ((FurtherClosedImplications.ModularityImplications.H.automorphyLiftingFiniteness_holds hGA1 hCRe) s) ((FurtherClosedImplications.ModularityImplications.H.serreLiftFiniteness_holds hGA1 hCRe) s) h (closureConditionsTensorRestrict_holds PolarisedDeformation.K.sim)
  (AutomorphyLifting.E.T.crystallineExpectedWeightsEveryRank_of_attached ((FurtherClosedImplications.LF.E.first_lifting_theorem_of_spectral hGA1 hCRe) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) fiG inG AutomorphyLifting.T.adT bf ((FurtherClosedImplications.LF.E.galS hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds PolarisedDeformation.K.sim PolarisedDeformation.H.imUp fieldConstructions_unconditional)
  inG bf ((FurtherClosedImplications.LF.E.galS hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) s)) at'
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.H.liftG2 (h : RankTwoLocalRepLiftingStatement) (d : PotCrystallineLiftingRingDimension) (c : CrystallineDeterminant) (C : ℕ) (Q : G.ResidualMatrixCondition) (hC : 6 ≤ C) (r : G.ResidualPotentialAutomorphy C Q) : LiftG2 C Q :=
  potCrystallineLiftImplicationC_holds SerreNebentypus.kw (famSOf PolarisedDeformation.K.sim BreuilKisin.kisin_potentially_crystalline_lifting_rings d c SerreNebentypus.retr) localComponentAwayFromL_holds ((FurtherClosedImplications.ModularityImplications.H.finC hGA1 hCRe) s h) G.lgK C Q hC r
include hGA1 hCoh hSBg hCRe in
theorem _root_.FurtherClosedImplications.ModularityImplications.H.serre_of (h : RankTwoLocalRepLiftingStatement) (d : PotCrystallineLiftingRingDimension) (c : CrystallineDeterminant) (i : PtI) (r : ReducibleLocalLiftExists) : SerreAny :=
  serreOf ((FurtherClosedImplications.ModularityImplications.H.liftG2 hGA1 hCRe) s h d c 6 G.entriesInPrimeField le_rfl ((FurtherClosedImplications.ModularityImplications.G.residualPotentialAutomorphy_primeField hGA1 hCoh hSBg) G.lgK G.intersectionSolubleTotallyReal_holds)) i r ptV
    ((FurtherClosedImplications.ModularityImplications.G.fontaineMazurOddWeight_of_residual₂ hGA1 hCoh hCRe) s G.lgK 6 G.entriesInPrimeField le_rfl ((FurtherClosedImplications.ModularityImplications.G.residualPotentialAutomorphy_primeField hGA1 hCoh hSBg) G.lgK G.intersectionSolubleTotallyReal_holds)) (FurtherClosedImplications.ModularityImplications.DescentAndLifting.formT hGA1) weightTwoIffInfinitesimalCharacter_holds mdlEx
end TotallyRealModularity.H
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp coE CP Hecke chC rhoB)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.CrystallineWeightTwist
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallineWeightTwist.tw_sph {P : Cusp k (Fin N)} (hN : 0 < N) (uP : P.Unitary) (P₁ : Cusp k (Fin 1)) {v : Pl k} (sP : (P.loc v).Sph)
    (s1 : (P₁.loc v).Sph) : ((P.tw (ch P₁)).loc v).Sph ∧
      AutomorphicTensorProduct.sat ((P.tw (ch P₁)).loc v) = (AutomorphicTensorProduct.sat (P.loc v)).map (· * ((ch P₁).loc v (SymplecticTransfer.unif v) : ℂ)) := by
  have hb : AutomorphicTensorProduct.sat (P₁.loc v) = {(((ch P₁).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)} := by
    have e := eq_cusp_char P₁
    have := AttachedGaloisRepresentation.satake_character_eq_singleton (χ := ch P₁) (v := v) (e ▸ s1)
    rwa [← e] at this
  exact TotallyRealFunctoriality.SymmetricPowerRankTwo.tw_sat (ClosedImplications.AutomorphicImplications.Top.inn hGA1) (P := AutomorphicTensorProduct.cf P hN) (Q := AutomorphicTensorProduct.cf P₁ Nat.one_pos) uP sP s1 hb
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallineWeightTwist.coh_tw (smos : StrongMultiplicityOneSplit) {P : Cusp k (Fin N)} (hN : 0 < N) {P₁ : Cusp k (Fin 1)} {a : (k →+* ℂ) → Fin N → ℤ}
    {b : (k →+* ℂ) → Fin 1 → ℤ} (ca : Coh a P) (cb : Coh b P₁) :
    Coh (fun τ j => a τ j + b τ 0) (P.tw (ch P₁)) := by
  have I := (ClosedImplications.AutomorphicImplications.Top.inn hGA1)
  have e1 := eq_cusp_char P₁
  have cjb : ∀ τ, b (ComplexEmbedding.conjugate τ) 0 = -b τ 0 := fun τ => by
    simpa using UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev cb.2.1 cb.2.2 τ 0
  have wb : (ch P₁).cusp.Wt b := e1 ▸ cb.2.2
  have W := wt_tw ca.2.2 wb cjb
  obtain ⟨v⟩ : Nonempty (Pl k) := inferInstance
  have uh : BaseChangeAndInduction.UH (ch P₁) := (Hecke.unitary_iff (ch P₁)).1 (e1 ▸ cb.1)
  have hPu : (P.tw (ch P₁)).Unitary := ((I.glob k N P v hN).2.2.2.2.2.2.2.1 (ch P₁)).2 uh ca.1
  refine ⟨hPu, ?_, W⟩
  have e := smos k {AutomorphicTensorProduct.cf ((P.tw (ch P₁)).cj (IsCMField.complexConj k).toRingEquiv) hN} {AutomorphicTensorProduct.cf (P.tw (ch P₁)).dual hN} ?_ ?_
  · exact TwistInfinitesimalCharacter.cuspidal_eq_of_cf_eq (Multiset.singleton_inj.1 e)
  · intro π mπ
    rw [Multiset.mem_singleton.1 mπ]
    obtain ⟨φ⟩ : Nonempty (k →+* ℂ) := inferInstance
    refine ⟨AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary hPu _, φ, fun x hx y hy => ?_⟩
    have e : CyclicBaseChange.exI φ (AutomorphicTensorProduct.cf ((P.tw (ch P₁)).cj (IsCMField.complexConj k).toRingEquiv) hN) =
        ((P.tw (ch P₁)).inf (ComplexEmbedding.conjugate φ)).map (·.re) := congrArg _ (TwistInfinitesimalCharacter.infinitesimalCharacter_complexConj _ φ)
    rw [e, (W _).2] at hx hy
    obtain ⟨x', mx, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨y', my, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 mx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 my
    refine ⟨-(a (ComplexEmbedding.conjugate φ) i + b (ComplexEmbedding.conjugate φ) 0) +
      (a (ComplexEmbedding.conjugate φ) j + b (ComplexEmbedding.conjugate φ) 0) + (i : ℤ) - j, ?_⟩
    simp [AutomorphicRepresentationsGL.rhoB]
    ring
  · have inj : Function.Injective (cP : Pl k → Pl k) := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
    have gs := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf P hN)
    have g1 := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf P₁ Nat.one_pos)
    have gP := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf (P.tw (ch P₁)) hN)
    have sP := TwistInfinitesimalCharacter.sat_Pi I hN P (ch P₁)
    filter_upwards [gs, g1, gP, inj.tendsto_cofinite.eventually gP, sP, inj.tendsto_cofinite.eventually sP] with w s1 t1 s2 s3 a1 a2 ne
    obtain ⟨-, b'⟩ := BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp (P.tw (ch P₁)) hN hPu (IsCMField.complexConj k).toRingEquiv (cP w) s3
    have eb : AutomorphicTensorProduct.below (IsCMField.complexConj k).toRingEquiv.toRingHom (cP w) = w :=
      (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply (cP w)).trans (UnitaryLift.conjPlace_conjPlace₆ w)
    rw [eb] at b'
    have d := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp (P.tw (ch P₁)) hN hPu w s2).2
    have mc : (((ch P₁).loc (cP w) (SymplecticTransfer.unif (cP w)) : ℂˣ) : ℂ) = (((ch P₁).loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ)⁻¹ := by
      have t1' : ((ch P₁).cusp.loc w).Sph := e1 ▸ t1
      obtain ⟨c1, c2⟩ := TwistInfinitesimalCharacter.conj_sat I Nat.one_pos (e1 ▸ cb.1) (e1 ▸ cb.2.1) w t1'
      rw [AttachedGaloisRepresentation.satake_character_eq_singleton c1, AttachedGaloisRepresentation.satake_character_eq_singleton t1', Multiset.map_singleton] at c2
      exact Multiset.singleton_inj.1 c2
    show (Multiset.bind _ _) = (Multiset.bind _ _)
    rw [Multiset.singleton_bind, Multiset.singleton_bind]
    show AutomorphicTensorProduct.sat (((P.tw (ch P₁)).cj (IsCMField.complexConj k).toRingEquiv).loc w) = AutomorphicTensorProduct.sat ((P.tw (ch P₁)).dual.loc w)
    rw [b', d, a1, a2, (TwistInfinitesimalCharacter.conj_sat I hN ca.1 ca.2.1 w s1).2, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun t _ => ?_
    simp only [Function.comp, mc, mul_inv, inv_inv]
end Crystallinity.CrystallineWeightTwist
end
end
