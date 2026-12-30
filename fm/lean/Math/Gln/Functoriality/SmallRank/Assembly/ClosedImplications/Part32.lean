import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part28
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part29
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part31
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace LocalGlobalTorsion.T
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.AttachedRepresentations.T.iwahoriInertiaTraceCongruence_ok (hfs : FsI) : IwahoriInertiaTraces.IwahoriInertiaTraceCongruence := by
  intro l _ ι F _ _ Pi r w P χ hl hBs hUn hov hCoh hSph hS0 hAtt hOv hlP hs hq hχ hb hx hne g hg n
  obtain ⟨S0, hS0⟩ := hS0
  obtain ⟨κ, k1, k2, k3⟩ := LocalGlobalInterpolation.kap (l := l) w hq
  obtain ⟨S, hwS, hcS, hoS, hSS⟩ := LocalGlobalInterpolation.exS (l := l) Pi w S0 hS0
  have hwo := LocalGlobalInterpolation.not_mem_places_over_l hOv hlP
  obtain ⟨y₁, hy₁, hy₁'⟩ := k3
  obtain ⟨J, fJ, Pi', ζ, b, b₀, hb₀, hj, hQ⟩ := hfs l ι F Pi w χ (LocalGlobalInterpolation.aa χ) κ S hBs hUn hov hCoh hSph hs hwo hχ hb hne
    k1 ⟨y₁, hy₁, by rw [hy₁']; exact one_ne_zero⟩ k2 hwS hcS hoS hSS
  letI := Fintype.ofFinite J
  choose r' hr' using fun j => (FurtherClosedImplications.AttachedRepresentations.T.LocalGlobalInterpolation.exists_attached_rep hGA1 htwistedSpectral) ι (Pi' j) (hj j).1
  have hζl : ∀ j, (ζ j : Ql l) ^ l = 1 := fun j => by
    have := congrArg (fun x : Ol l => (x : Ql l)) (hj j).2.2.2.2.1
    simpa using this
  have hζ1 : ∀ j, (ζ j : Ql l) ≠ 1 := fun j e => (hj j).2.2.2.2.2.1 (Subtype.ext (by simpa using e))
  have hgG : g ∈ Gal F := (Subgroup.mem_inf.1 hg).2
  have htr : ∀ j, ((gen (r' j) g).val ^ n).trace = ∑ i, LocalGlobalInterpolation.tw χ (LocalGlobalInterpolation.aa χ) κ (ζ j) i (TameTaylorWilesSystems.rc w P g) ^ n :=
    fun j => (FurtherClosedImplications.AttachedRepresentations.T.LocalGlobalInterpolation.trIn hGA1 htwistedSpectral) ι F (Pi' j) (r' j) w P _ hUn (hj j).1 (hr' j) hOv hlP hs
      (fun i => LocalGlobalInterpolation.tame_tw hχ k1 k2 _ (hζl j) i) (LocalGlobalInterpolation.sep hχ hb hx ⟨y₁, hy₁, hy₁'⟩ (hζl j) (hζ1 j))
      (hj j).2.2.2.2.2.2 g hg n
  set z := TameTaylorWilesSystems.rc w P g with hz
  let c : Fin 4 → Ol l := fun i => ⟨χ i z ^ n, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb i z))⟩
  let e : Fin 4 → ℕ := fun i => LocalGlobalInterpolation.aa χ i * (κ z).val * n
  have htr' : ∀ j, (r' j (g ^ n)).val.trace = ∑ i, c i * ζ j ^ e i := fun j => by
    apply Subtype.ext
    rw [← UnitarySimilitudeShimura.Cg.tr_pow (hr' j).1.1 hgG n, htr j]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LocalGlobalInterpolation.tw, c, e, mul_pow, ← pow_mul]
  have key := LocalGlobalInterpolation.lim ι hAtt hoS hSS hr' (fun j => (hj j).2.2.1) ζ b b₀ hb₀ (fun j => (hj j).2.2.2.1) hQ
    (pow_mem hgG n) c e htr'
  obtain ⟨x, hx'⟩ := LocalGlobalInterpolation.dvd_of_norm key
  refine ⟨x, ?_⟩
  rw [UnitarySimilitudeShimura.Cg.tr_pow hAtt.1.1 hgG n, ← hx']
  push_cast
  rfl
end LocalGlobalTorsion.T
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocalGlobalTorsion.T
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.AttachedRepresentations.T.galoisInertiaSeparatedBlocks_main : GaloisInertiaSeparatedBlocks :=
  galoisInertiaSeparatedBlocks_of ModularityOverCMFields.rtU inertiaEigenvaluesRootsOfUnity_holds ((FurtherClosedImplications.AttachedRepresentations.T.iwahoriInertiaTraceCongruence_ok hGA1 htwistedSpectral) (ModularityOverCMFields.fsI (FurtherClosedImplications.GaloisRepImplications.Top.in1 hGA1 htwistedSpectral) UnitaryTraceFormula.cAR (FurtherClosedImplications.GaloisRepImplications.Top.up hGA1 htwistedSpectral) (FurtherClosedImplications.GaloisRepImplications.Top.down hGA1 htwistedSpectral)))
end LocalGlobalTorsion.T
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocalGlobalTorsion.Final
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.AttachedRepresentations.Final.core : T.Core := T.core_of T.coefficient_extension_holds T.sep_holds₂ T.splitting_statement_holds T.surjectiveOfResidualTraceNe_holds₂
  (T.galoisFamilyExists_of_ext_of_cft_of_galW T.coefficient_extension_holds T.cft_holds (FurtherClosedImplications.GaloisRepImplications.Top.galW hGA1 htwistedSpectral)) (T.admEx_of_chr T.chebotarev_degree_one_places_holds T.cft_holds (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) T.cft_holds
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.AttachedRepresentations.Final.lg1 : DistinctConjugateCharacters := T.distinctConjugateCharacters_of_galoisFamilyExists (FurtherClosedImplications.AttachedRepresentations.Final.core hGA1 htwistedSpectral) (T.galoisFamilyExists_of_ext_of_cft_of_galW T.coefficient_extension_holds T.cft_holds (FurtherClosedImplications.GaloisRepImplications.Top.galW hGA1 htwistedSpectral))
  (T.admEx_of_chr T.chebotarev_degree_one_places_holds T.cft_holds (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) (FurtherClosedImplications.AttachedRepresentations.T.galoisIwahoriU1EigenvectorWeilRep_holds hGA1 htwistedSpectral) T.cft_holds T.quoOf_holds
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.AttachedRepresentations.Final.piece : T.Piece := T.piece_of (FurtherClosedImplications.AttachedRepresentations.Final.core hGA1 htwistedSpectral) (T.galoisFamilyExists_of_ext_of_cft_of_galW T.coefficient_extension_holds T.cft_holds (FurtherClosedImplications.GaloisRepImplications.Top.galW hGA1 htwistedSpectral))
  (T.admEx_of_chr T.chebotarev_degree_one_places_holds T.cft_holds (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) T.quoOf_holds (T.tWof_of_quoOf T.quoOf_holds) T.ihOf_holds T.fLt_holds T.fontaineLaffailleUntwist_holds
  (T.psiL_of_cyc T.cyc_holds₂) (FurtherClosedImplications.AttachedRepresentations.T.galois_eigenvector_statement_holds hGA1 htwistedSpectral) (FurtherClosedImplications.AttachedRepresentations.T.galoisInertiaSeparatedBlocks_main hGA1 htwistedSpectral) (FurtherClosedImplications.Crystallinity₂.crW hGA1 hCRe htwistedSpectral) Crystallinity.residually_multiplicity_free_statement
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.AttachedRepresentations.Final.main2 : Main2 := T.main_of_glue_of_piece T.gluing_holds₂ (FurtherClosedImplications.AttachedRepresentations.Final.piece hGA1 hCRe htwistedSpectral)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.AttachedRepresentations.Final.th2 (hds : DegreeShiftingUniform) : DerivedPatching.LocalGlobalTorsionTheorem := th2_of (FurtherClosedImplications.AttachedRepresentations.Final.main2 hGA1 hCRe htwistedSpectral) hds (ModularityOverCMFields.resOf ModularityOverCMFields.imIrr) DerivedPatching.pglTwo_system_exists DerivedPatching.B.cohomology_base_change
end LocalGlobalTorsion.Final
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DerivedPatching
variable (hH : ArithmeticGroupCohomology.Top.TopFinH) (hd : LocalGlobalTorsion.DegreeShiftingUniform)
include hH hd
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.lift5 : ModularityOverCMFields.ModularityLiftingOnePlaceBound := (FurtherClosedImplications.LocalGlobalAtP₂.lift4 hGA1) hH (FurtherClosedImplications.AttachedRepresentations.Final.main2 hGA1 hCRe htwistedSpectral) hd
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.localGlobal_at_p : ModularityOverCMFields.LGp := (FurtherClosedImplications.LocalGlobalAtP₂.localGlobal_at_p_of_topFinite hGA1) hH (FurtherClosedImplications.AttachedRepresentations.Final.lg1 hGA1 htwistedSpectral) hd
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.galF5 (hr : ModularityOverCMFields.Q.ResidualHypothesesHold) : Q.WeightZeroCrystallineGaloisRep :=
  Q.galois_representation_base_field_aux (cohomology_finite_of_top_finite hH) (cohomology_bounded_of_top_finite hH) (FurtherClosedImplications.AuxiliaryImplications.a2i_holds hGA1) (Q.liftingTheoremBaseLevel_of_degree_shifting (FurtherClosedImplications.AttachedRepresentations.Final.main2 hGA1 hCRe htwistedSpectral) hd) Q.point_kills_intersection Q.residual_setup_exists hr
end DerivedPatching
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DerivedPatching
include hGA1 in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.lift1U (h2 : U.WeightZeroLiftingTheorem) : ModularityOverCMFields.Lift1U :=
  U.A.lift1M pglTwo_system_exists (FurtherClosedImplications.AuxiliaryImplications.a2i_holds hGA1) (FurtherClosedImplications.AuxiliaryImplications.a2o_holds hGA1) h2 (U.B.occurrenceTorsionToComplex_of_hypotheses U.a1f U.a1b B.complexProFree_holds B.cohomology_base_change) (U.B.eigensystem_of_pglTwoSystemExists U.a1b pglTwo_system_exists)
    (U.A.setup_exists G.discreteLog_character_exists) U.A.core
include hGA1 in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.lift0U (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (h2 : U.WeightZeroLiftingTheorem) : ModularityOverCMFields.Lift0U :=
  U.A.lift0M pglTwo_system_exists (FurtherClosedImplications.AuxiliaryImplications.a2i_holds hGA1) ho h2 (U.B.occurrenceTorsionToComplex_of_hypotheses U.a1f U.a1b B.complexProFree_holds B.cohomology_base_change) (U.B.eigensystem_of_pglTwoSystemExists U.a1b pglTwo_system_exists)
    (U.A.setup_exists G.discreteLog_character_exists) U.A.core
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.lift0 (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (hd : LocalGlobalTorsion.DegreeShiftingUniform) : ModularityOverCMFields.Lift :=
  A.lift0M pglTwo_system_exists (FurtherClosedImplications.AuxiliaryImplications.a2i_holds hGA1) ho ((FurtherClosedImplications.AttachedRepresentations.Final.th2 hGA1 hCRe htwistedSpectral) hd) (B.occurrenceTorsionToComplex_of_proFree a1f a1b B.complexProFree_holds B.cohomology_base_change) (B.eigensystem_integral_of_pgl2System a1b pglTwo_system_exists)
    (A.setup_exists G.discreteLog_character_exists) (A.coreOf a1f a1l)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.lift6 (hd : LocalGlobalTorsion.DegreeShiftingUniform) : ModularityOverCMFields.ModularityLiftingOnePlaceBound := (FurtherClosedImplications.LocalGlobalAtP₂.lift5 hGA1 hCRe htwistedSpectral) ArithmeticGroupCohomology.Top.topFinH hd
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.localGlobal_at_p_of_degreeShifting (hd : LocalGlobalTorsion.DegreeShiftingUniform) : ModularityOverCMFields.LGp := (FurtherClosedImplications.LocalGlobalAtP₂.localGlobal_at_p hGA1 htwistedSpectral) ArithmeticGroupCohomology.Top.topFinH hd
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.galF6 (hd : LocalGlobalTorsion.DegreeShiftingUniform) (hr : ModularityOverCMFields.Q.ResidualHypothesesHold) : Q.WeightZeroCrystallineGaloisRep := (FurtherClosedImplications.LocalGlobalAtP₂.galF5 hGA1 hCRe htwistedSpectral) ArithmeticGroupCohomology.Top.topFinH hd hr
end DerivedPatching
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ArithmeticGroupCohomology
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.VH.siegelMiddleDegreeResidue_of_vanishing₂ (hV : MiddleDegreeVanishing.Van) (hB : TopBd) (hF : TopFin) (hH : Top.TopFinH) : SiegelMiddleDegreeResidue :=
  midU2_top BaseChangeAndInduction.Main.glob hV (FurtherClosedImplications.AuxiliaryImplications.chr_holds hGA1 htwistedSpectral) hB hF (LocallySymmetricDeRham.s6abs_of diesLift) (UniformisedCompactification.GroupCohomologyBaseChange.baseChU hH geoU UniformisedCompactification.UniversalCoefficientTorsion.universalCoefficientsDvr_holds levDesc)
end ArithmeticGroupCohomology
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ArithmeticGroupCohomology
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.VH.midU2_of_van (hV : MiddleDegreeVanishing.Van) : SiegelMiddleDegreeResidue := (FurtherClosedImplications.VH.siegelMiddleDegreeResidue_of_vanishing₂ hGA1 htwistedSpectral) hV topBd topFin Top.topFinH
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.VH.degreeShiftingUniform_of_vanishing (hV : MiddleDegreeVanishing.Van) : LocalGlobalTorsion.DegreeShiftingUniform :=
  degreeShifting_of_chebotarev_topFin (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) topFin (LocallySymmetricDeRham.pieceEx_of runEx2_holds ((FurtherClosedImplications.VH.midU2_of_van hGA1 htwistedSpectral) hV) localHeckeRingExists_holds lrgSplit residueMap_holds) psiEx2
end ArithmeticGroupCohomology
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.main_results_of_degreeShifting (d : LocalGlobalTorsion.DegreeShiftingUniform) :
    Main ∧ ModularityOverCMViaEndomorphismRing ∧ EllipticModularityCMField.Main ∧ HasseWeilCMField ∧ FunctionalEquationConductorCMField ∧ EllipticLocalGlobalCompatibility ∧ ModLift ∧ GaloisRepWeightZeroCMField :=
  have h := (FurtherClosedImplications.LocalGlobalAtP₂.lift6 hGA1 hCRe htwistedSpectral) d
  have g := (FurtherClosedImplications.LocalGlobalAtP₂.localGlobal_at_p_of_degreeShifting hGA1 htwistedSpectral) d
  ⟨(FurtherClosedImplications.PotentialModularityResults.final1 hGA1 hCoh) h g, (FurtherClosedImplications.PotentialModularityResults.finalE hGA1 hCoh) h g, (FurtherClosedImplications.PotentialModularityResults.finalB hGA1 hCoh) h g, (FurtherClosedImplications.PotentialModularityResults.finalZ hGA1 hCoh) h g, (FurtherClosedImplications.PotentialModularityResults.finalC hGA1 hCoh) h g, (FurtherClosedImplications.PotentialModularityResults.finalL hGA1 hCoh) h g, (FurtherClosedImplications.PotentialModularityResults.modLiftOf hGA1) h,
    (FurtherClosedImplications.PotentialModularityResults.galCMOf hGA1) (DerivedPatching.Q.galois_representation_base_field ((FurtherClosedImplications.LocalGlobalAtP₂.galF6 hGA1 hCRe htwistedSpectral) d Q.resB'))⟩
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.bcL' : L.BcL :=
  L.bcL (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.modularityLiftingOverBase_of_lift (b : Prop) (h : SplitLiftingStep b) : ModularityLiftingOverBase b := modularity_lifting_cm_reduction b h (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.tmp hGA1) L.quasiUnipotentInertia_holds L.fldL L.genOf (FurtherClosedImplications.PotentialModularityResults.U.bcL' hGA1) (Z.localParameterDetOne_of (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds) L.decomposedGenericPrimeAvoidsFinite_holds
  ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.potentialModularity_galoisCM hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)) ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.closed_statement_of_hypothesis hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)) imIrr
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.desc : DescentCompositeIrreducible := descent_of_sphericalBaseChangeExactCM ⟨(ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl, (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds⟩ (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds TotallyRealModularity.chebotarevDegreeOne_holds SolubleTowers.PrescribedCharacters.art
  ModularityAssembly.cusp (ClosedImplications.AutomorphicImplications.T.op hGA1).aiW (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.FirstModularityImplications.adj hGA1) (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl) TotallyRealModularity.trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2' (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)
  (Z.localParameterDetOne_of (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds) (Z.inertiaTrivialSphericalOrSteinberg_of (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ModusPonensForm.main_theorem_of_hypothesis hGA1) Z.psU)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.cgK (h : CgAllD) : CgK := cgKOf h
  (bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)) L.fldL L.genOf L.decomposedGenericPrimeAvoidsFinite_holds
  (resOf imIrr) (Z.localParameterDetOne_of (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.potentialModularity_implication (b : Prop) (h : PotentialModularityCM b) : PotentialModularityGaloisDisjoint b :=
  potentialModularityImplication_of_hyp ⟨(ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl, (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds⟩ b h ModularityAssembly.cusp (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
end ModularityOverCMFields.U
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurCrystalline_of_lifts (b : Prop) (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : SplitLiftingStep b) (u : UnramifiedLiftingStep₂ b) (w : CgAllD) : FontaineMazurCrystalline₂ b :=
  fontaine_mazur_cm_reduction b ((FurtherClosedImplications.PotentialModularityResults.U.potentialModularity_implication hGA1) b (potential_modularity_reduction (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) TotallyRealModularity.chebotarevDegreeOne_holds b u curveC auxiliaryField_exists ((FurtherClosedImplications.PotentialModularityResults.modF hGA1 hCoh) h g) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.tmp hGA1) L.quasiUnipotentInertia_holds L.genOf (FurtherClosedImplications.PotentialModularityResults.U.bcL' hGA1) (Z.localParameterDetOne_of (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds)
    TotallyRealModularity.inertia_preserves_SL2_holds TotallyRealModularity.FontaineLaffaille.boxFl imIrr)) (FurtherClosedImplications.PotentialModularityResults.U.desc hGA1) ((FurtherClosedImplications.PotentialModularityResults.U.cgK hGA1) w) ((FurtherClosedImplications.PotentialModularityResults.U.modularityLiftingOverBase_of_lift hGA1) b s) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurCrystalline_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : Lift) (u : Lift0U) (w : CgAllD) : FontaineMazurCrystalline₂ False :=
  (FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurCrystalline_of_lifts hGA1 hCoh) False h g (liftOf.2.1 s) (liftOf.2.2.2 u) w
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.fontaineMazur_of_lifting_of_localGlobal (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : Lift) (u : Lift0U) (w : CgAllD) : FontaineMazurWithoutRamanujan := tru.2.1 ((FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurCrystalline_of_lifting hGA1 hCoh) h g s u w)
include hGA1 in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.modLift0 (s : Lift) : ModularityLiftingWithoutRamanujan := tru.2.2 ((FurtherClosedImplications.PotentialModularityResults.U.modularityLiftingOverBase_of_lift hGA1) False (liftOf.2.1 s))
end ModularityOverCMFields.U
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.fontaineMazur_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : Lift) (u : Lift0U) (w : CgAllD) : WithoutGenericity.FontaineMazurCrystallineCMSplit ∧ CrystallineAutomorphyCMField.Main ∧ OrdinaryModularityCMField.Main :=
  have f := (FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurCrystalline_of_lifting hGA1 hCoh) h g s u w
  ⟨(fontaine_mazur_transport RamanujanSelberg.up).1 f, crystallineAutomorphy_of_fontaineMazur ((fontaine_mazur_transport RamanujanSelberg.up).1 f), fontaineMazur_automorphy_cmField TotallyRealModularity.FontaineLaffaille.ordBox TotallyRealModularity.mdlEx TotallyRealModularity.lat RamanujanSelberg.tr f⟩
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurUnram_of_lifting (b : Prop) (h : ModularityLiftingOnePlaceBound) (g : LGp) (u : UnramifiedLiftingStep₂ b) (w : CgAllD) (x : FontaineLaffailleInertialCharsUnram) : FontaineMazurUnram b :=
  have S := (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds
  fontaine_mazur_unram_reduction b (potential_modularity_galois_unram_reduction ⟨(ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl, S⟩ b (potential_modularity_unram_reduction (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) TotallyRealModularity.chebotarevDegreeOne_holds b u curveV equalResidueDegreeFieldExists_holds ((FurtherClosedImplications.PotentialModularityResults.modF hGA1 hCoh) h g) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.tmp hGA1) L.quasiUnipotentInertia_holds L.genOf (FurtherClosedImplications.PotentialModularityResults.U.bcL' hGA1)
      (Z.localParameterDetOne_of S) TotallyRealModularity.inertia_preserves_SL2_holds x imIrr) ModularityAssembly.cusp (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1) TotallyRealModularity.inertia_preserves_SL2_holds imIrr) (FurtherClosedImplications.PotentialModularityResults.U.desc hGA1)
    (congruenceCMFieldUnramImplication_holds w (bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl S (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.X2' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.w0 hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.wt hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)) equalResidueDegreeFieldExists_holds L.genOf L.decomposedGenericPrimeAvoidsFinite_holds
      resU (Z.localParameterDetOne_of S) TotallyRealModularity.inertia_preserves_SL2_holds imIrr)
    (modularity_lifting_unram_reduction b u (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.tmp hGA1) L.quasiUnipotentInertia_holds equalResidueDegreeFieldExists_holds L.genOf (FurtherClosedImplications.PotentialModularityResults.U.bcL' hGA1) (Z.localParameterDetOne_of S) L.decomposedGenericPrimeAvoidsFinite_holds ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.potentialModularity_galoisCM hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)) ((FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.closed_statement_of_hypothesis hGA1) (FurtherClosedImplications.PotentialModularityResults.PotentialModularityAssembly.ex hGA1)) imIrr) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurGL2CMUnramified_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (u : Lift0U) (w : CgAllD) (x : FontaineLaffailleInertialCharsUnram) : WithoutGenericity.FontaineMazurGL2CMUnramified :=
  (trV RamanujanSelberg.up).1 ((FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurUnram_of_lifting hGA1 hCoh) False h g (liftOf.2.2.2 u) w x)
end ModularityOverCMFields.U
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.T LocalGlobalTorsion.T.GeometricFrobeniusDensity
noncomputable section
namespace DerivedPatching.W
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.W.galois_family_weight_zero : GaloisFamilyWeightZero := by
  intro l _ ι E E' F _ _ D ρb c w₀ X θ R N₁ N₂ hP ⟨J, fJ, Pi, σ, b, hPi, hclo⟩
  have hk := hP.ok
  have hrep : ∀ j, ∃ r : Rep 4 (Ol l), IsRep (Gal F) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen r) ∧ UnitarySimilitudeShimura.IsConjugateSelfDual F r ∧
      ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ UnitaryTraceFormula.ovP F l → ((Pi j).loc w).Sph →
        UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial 4 w (AutomorphicTensorProduct.sat ((Pi j).loc w))) := fun j =>
    (FurtherClosedImplications.GaloisRepImplications.Top.galW hGA1 htwistedSpectral) F l ι 4 (Pi j) (by norm_num) ⟨⟨_, (hPi j).1.2.2⟩, (hPi j).1.2.1⟩
  choose r h1 h2 h3 h4 using hrep
  obtain ⟨Θ, hΘ⟩ := T.cft_holds F c.T.R (productRayClassCharacter c θ) hP.fin
  rw [productRayClassCharacter_loc] at hΘ
  have hw₀ : w₀ ∈ D.B := hk.sub.2.2 hP.w0
  have hf : ∀ j (i : good D (X ∪ R)) (k : ℕ), (r j i.1.2.2.1⁻¹).val.charpoly.coeff k = b j (goodPlaceOf i, k) := by
    rintro j ⟨⟨w, P, φ, e⟩, hw, hc, ho, hφ⟩ k
    have nB : w ∉ D.B := fun h => hw (Finset.mem_union_left _ h)
    have nZ : w ∉ X ∪ R := fun h => hw (Finset.mem_union_right _ h)
    have hs := (hPi j).2.2.1 w (by
        simp only [Finset.mem_union, not_or] at hw ⊢
        exact ⟨⟨fun h => hw.1 (hk.sub.2.1 h), hw.2.1⟩, hw.2.2⟩)
      (fun h => nB (h ▸ hw₀)) (fun h => nB (h ▸ hk.cj.1 _ hw₀))
    have := (h4 j w ⟨P, ho.1, ho.2.symm⟩ (fun h => nB (hk.sub.2.2 h)) hs).2 φ hφ
    exact coeff_of ι this ((hPi j).2.2.2.2.1 (goodPlaceOf ⟨(w, P, φ, e), hw, hc, ho, hφ⟩, k))
  obtain ⟨t, J', e, hF⟩ := T.coefficient_extension_holds l E' F c.T 4 D.S (Index F) J (fun z => c.ev (D.s z)) indexFrobenius (good D (X ∪ R)) (indexTraceCoeff c θ) r
    (fun j => σ j) ⟨inferInstance, hP.fd, hP.fin, by have := hP.big; omega⟩ (dense_frobenius_good hP.res.bs.2.2 _) h1
    (closure_relation_traces_goodFrobenii hclo h1 hf)
  refine ⟨Θ, J', fun j => r j, fun j => σ j, t, hF, hΘ, fun w hw hc P φ ho hφ => ?_, fun ⟨j, _⟩ => ?_⟩
  · have hg : ∀ e : Bool, ((w, P, φ, e) : Index F) ∈ good D (X ∪ R) := fun e =>
      ⟨by rwa [← Finset.union_assoc], hc, ho, hφ⟩
    have a := e _ (hg false)
    have a' := e _ (hg true)
    simp only [indexFrobenius, indexTraceCoeff] at a a'
    simp at a a'
    exact ⟨a, a'.trans (by ring)⟩
  · exact ⟨Pi j, (hPi j).1, (hPi j).2.1, (hPi j).2.2.1, (hPi j).2.2.2.1, (hPi j).2.2.2.2.2, h2 j, h3 j, h4 j⟩
end DerivedPatching.W
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DerivedPatching
namespace W
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.W.trW : W.TrW := W.residues_at_good_places (W.admissible_of_generic_exists W.generic_element_exists_weight_zero) (FurtherClosedImplications.LocalGlobalAtP₂.W.galois_family_weight_zero hGA1 htwistedSpectral) W.burnside_two_subgroups
end W
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.cgAllD (hd : LocalGlobalTorsion.DegreeShiftingUniformUnramified) : ModularityOverCMFields.U.CgAllD := W.congruence_all_places U.a1f U.a1b (FurtherClosedImplications.AuxiliaryImplications.a2i_holds hGA1) hd (FurtherClosedImplications.LocalGlobalAtP₂.W.trW hGA1 htwistedSpectral) W.twoOfM
end DerivedPatching
end
