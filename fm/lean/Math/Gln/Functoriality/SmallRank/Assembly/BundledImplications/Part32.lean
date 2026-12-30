import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part02
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part31
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocalGlobalTorsion.T
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.T.galoisInertiaSeparatedBlocks_main : GaloisInertiaSeparatedBlocks :=
  galoisInertiaSeparatedBlocks_of ModularityOverCMFields.rtU inertiaEigenvaluesRootsOfUnity_holds ((BundledImplications.V.BundledAttachedRepresentations.T.iwahoriInertiaTraceCongruence_ok hGA1 htwistedSpectral) (ModularityOverCMFields.fsI (BundledImplications.V.P2.galoisRep_top_auxImplication hGA1.p2 htwistedSpectral) UnitaryTraceFormula.cAR (BundledImplications.V.P2.galoisRep_top_up hGA1.p2 htwistedSpectral) (BundledImplications.V.P1.galoisRep_top_down hGA1.p1 htwistedSpectral)))
end LocalGlobalTorsion.T
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocalGlobalTorsion.Final
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.Final.core : T.Core := T.core_of T.coefficient_extension_holds T.sep_holds₂ T.splitting_statement_holds T.surjectiveOfResidualTraceNe_holds₂
  (T.galoisFamilyExists_of_ext_of_cft_of_galW T.coefficient_extension_holds T.cft_holds (BundledImplications.V.GaloisRepProperties.Top.galW hGA1 htwistedSpectral)) (T.admEx_of_chr T.chebotarev_degree_one_places_holds T.cft_holds (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) T.cft_holds
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.Final.lg1 : DistinctConjugateCharacters := T.distinctConjugateCharacters_of_galoisFamilyExists (BundledImplications.V.BundledAttachedRepresentations.Final.core hGA1 htwistedSpectral) (T.galoisFamilyExists_of_ext_of_cft_of_galW T.coefficient_extension_holds T.cft_holds (BundledImplications.V.GaloisRepProperties.Top.galW hGA1 htwistedSpectral))
  (T.admEx_of_chr T.chebotarev_degree_one_places_holds T.cft_holds (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) (BundledImplications.V.BundledAttachedRepresentations.T.galoisIwahoriU1EigenvectorWeilRep_holds hGA1 htwistedSpectral) T.cft_holds T.quoOf_holds
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.Final.piece : T.Piece := T.piece_of (BundledImplications.V.BundledAttachedRepresentations.Final.core hGA1 htwistedSpectral) (T.galoisFamilyExists_of_ext_of_cft_of_galW T.coefficient_extension_holds T.cft_holds (BundledImplications.V.GaloisRepProperties.Top.galW hGA1 htwistedSpectral))
  (T.admEx_of_chr T.chebotarev_degree_one_places_holds T.cft_holds (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) T.quoOf_holds (T.tWof_of_quoOf T.quoOf_holds) T.ihOf_holds T.fLt_holds T.fontaineLaffailleUntwist_holds
  (T.psiL_of_cyc T.cyc_holds₂) (BundledImplications.V.BundledAttachedRepresentations.T.galois_eigenvector_statement_holds hGA1 htwistedSpectral) (BundledImplications.V.BundledAttachedRepresentations.T.galoisInertiaSeparatedBlocks_main hGA1 htwistedSpectral) (BundledImplications.V.CrystallineProperty.crW hGA1 hCRe htwistedSpectral) Crystallinity.residually_multiplicity_free_statement
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.Final.main2 : Main2 := T.main_of_glue_of_piece T.gluing_holds₂ (BundledImplications.V.BundledAttachedRepresentations.Final.piece hGA1 hCRe htwistedSpectral)
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.Final.th2 (hds : DegreeShiftingUniform) : DerivedPatching.LocalGlobalTorsionTheorem := th2_of (BundledImplications.V.BundledAttachedRepresentations.Final.main2 hGA1 hCRe htwistedSpectral) hds (ModularityOverCMFields.resOf ModularityOverCMFields.imIrr) DerivedPatching.pglTwo_system_exists DerivedPatching.B.cohomology_base_change
end LocalGlobalTorsion.Final
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DerivedPatching
variable (hH : ArithmeticGroupCohomology.Top.TopFinH) (hd : LocalGlobalTorsion.DegreeShiftingUniform)
include hH hd
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.lift5 : ModularityOverCMFields.ModularityLiftingOnePlaceBound := (BundledImplications.V.P2.localGlobalAtP_liftFour hGA1.p2) hH (BundledImplications.V.BundledAttachedRepresentations.Final.main2 hGA1 hCRe htwistedSpectral) hd
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.localGlobal_at_p : ModularityOverCMFields.LGp := (BundledImplications.V.P2.localGlobalAtP hGA1.p2) hH (BundledImplications.V.BundledAttachedRepresentations.Final.lg1 hGA1 htwistedSpectral) hd
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.galF5 (hr : ModularityOverCMFields.Q.ResidualHypothesesHold) : Q.WeightZeroCrystallineGaloisRep :=
  Q.galois_representation_base_field_aux (cohomology_finite_of_top_finite hH) (cohomology_bounded_of_top_finite hH) (BundledImplications.V.P2.f_VC_a2i_holds hGA1.p2) (Q.liftingTheoremBaseLevel_of_degree_shifting (BundledImplications.V.BundledAttachedRepresentations.Final.main2 hGA1 hCRe htwistedSpectral) hd) Q.point_kills_intersection Q.residual_setup_exists hr
end DerivedPatching
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DerivedPatching
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.lift_of_classToCuspForm_degreeShifting (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (hd : LocalGlobalTorsion.DegreeShiftingUniform) : ModularityOverCMFields.Lift :=
  A.lift0M pglTwo_system_exists (BundledImplications.V.P2.f_VC_a2i_holds hGA1.p2) ho ((BundledImplications.V.BundledAttachedRepresentations.Final.th2 hGA1 hCRe htwistedSpectral) hd) (B.occurrenceTorsionToComplex_of_proFree a1f a1b B.complexProFree_holds B.cohomology_base_change) (B.eigensystem_integral_of_pgl2System a1b pglTwo_system_exists)
    (A.setup_exists G.discreteLog_character_exists) (A.coreOf a1f a1l)
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.lift_of_degreeShiftingUniform (hd : LocalGlobalTorsion.DegreeShiftingUniform) : ModularityOverCMFields.ModularityLiftingOnePlaceBound := (BundledImplications.V.LiftingLocalGlobalAtP.lift5 hGA1 hCRe htwistedSpectral) ArithmeticGroupCohomology.Top.topFinH hd
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.localGlobal_at_p_of_degreeShifting (hd : LocalGlobalTorsion.DegreeShiftingUniform) : ModularityOverCMFields.LGp := (BundledImplications.V.LiftingLocalGlobalAtP.localGlobal_at_p hGA1 htwistedSpectral) ArithmeticGroupCohomology.Top.topFinH hd
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.galF6 (hd : LocalGlobalTorsion.DegreeShiftingUniform) (hr : ModularityOverCMFields.Q.ResidualHypothesesHold) : Q.WeightZeroCrystallineGaloisRep := (BundledImplications.V.LiftingLocalGlobalAtP.galF5 hGA1 hCRe htwistedSpectral) ArithmeticGroupCohomology.Top.topFinH hd hr
end DerivedPatching
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.ResultsFromVanishing.main_results_of_degreeShifting (d : LocalGlobalTorsion.DegreeShiftingUniform) :
    Main ∧ ModularityOverCMViaEndomorphismRing ∧ EllipticModularityCMField.Main ∧ HasseWeilCMField ∧ FunctionalEquationConductorCMField ∧ EllipticLocalGlobalCompatibility ∧ ModLift ∧ GaloisRepWeightZeroCMField :=
  have h := (BundledImplications.V.LiftingLocalGlobalAtP.lift_of_degreeShiftingUniform hGA1 hCRe htwistedSpectral) d
  have g := (BundledImplications.V.LiftingLocalGlobalAtP.localGlobal_at_p_of_degreeShifting hGA1 htwistedSpectral) d
  ⟨(BundledImplications.V.P2.vanishing_firstResult hGA1.p2 hCoh) h g, (BundledImplications.V.P2.vanishing_fourthResult hGA1.p2 hCoh) h g, (BundledImplications.V.P2.vanishing_secondResult hGA1.p2 hCoh) h g, (BundledImplications.V.P2.vanishing_thirdResult hGA1.p2 hCoh) h g, (BundledImplications.V.P2.vanishing_sixthResult hGA1.p2 hCoh) h g, (BundledImplications.V.P2.vanishing_fifthResult hGA1.p2 hCoh) h g, (BundledImplications.V.P2.vanishing_modularityLiftingOf hGA1.p2) h,
    (BundledImplications.V.P2.vanishing_galoisCMOf hGA1.p2) (DerivedPatching.Q.galois_representation_base_field ((BundledImplications.V.LiftingLocalGlobalAtP.galF6 hGA1 hCRe htwistedSpectral) d Q.resB'))⟩
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.T LocalGlobalTorsion.T.GeometricFrobeniusDensity
noncomputable section
namespace DerivedPatching.W
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.W.galois_family_weight_zero : GaloisFamilyWeightZero := by
  intro l _ ι E E' F _ _ D ρb c w₀ X θ R N₁ N₂ hP ⟨J, fJ, Pi, σ, b, hPi, hclo⟩
  have hk := hP.ok
  have hrep : ∀ j, ∃ r : Rep 4 (Ol l), IsRep (Gal F) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen r) ∧ UnitarySimilitudeShimura.IsConjugateSelfDual F r ∧
      ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ UnitaryTraceFormula.ovP F l → ((Pi j).loc w).Sph →
        UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial 4 w (AutomorphicTensorProduct.sat ((Pi j).loc w))) := fun j =>
    (BundledImplications.V.GaloisRepProperties.Top.galW hGA1 htwistedSpectral) F l ι 4 (Pi j) (by norm_num) ⟨⟨_, (hPi j).1.2.2⟩, (hPi j).1.2.1⟩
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
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DerivedPatching
namespace W
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.W.trW : W.TrW := W.residues_at_good_places (W.admissible_of_generic_exists W.generic_element_exists_weight_zero) (BundledImplications.V.LiftingLocalGlobalAtP.W.galois_family_weight_zero hGA1 htwistedSpectral) W.burnside_two_subgroups
end W
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.cgAllD (hd : LocalGlobalTorsion.DegreeShiftingUniformUnramified) : ModularityOverCMFields.U.CgAllD := W.congruence_all_places U.a1f U.a1b (BundledImplications.V.P2.f_VC_a2i_holds hGA1.p2) hd (BundledImplications.V.LiftingLocalGlobalAtP.W.trW hGA1 htwistedSpectral) W.twoOfM
end DerivedPatching
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DerivedPatching
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.lift_of_vanishing (hV : MiddleDegreeVanishing.Van) : ModularityOverCMFields.ModularityLiftingOnePlaceBound := (BundledImplications.V.LiftingLocalGlobalAtP.lift_of_degreeShiftingUniform hGA1 hCRe htwistedSpectral) ((BundledImplications.V.P2.degreeShifting hGA1.p2 htwistedSpectral) hV)
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.localGlobal_at_p_of_vanishing (hV : MiddleDegreeVanishing.Van) : ModularityOverCMFields.LGp := (BundledImplications.V.LiftingLocalGlobalAtP.localGlobal_at_p_of_degreeShifting hGA1 htwistedSpectral) ((BundledImplications.V.P2.degreeShifting hGA1.p2 htwistedSpectral) hV)
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.lift08 (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (hV : MiddleDegreeVanishing.Van) : ModularityOverCMFields.Lift := (BundledImplications.V.LiftingLocalGlobalAtP.lift_of_classToCuspForm_degreeShifting hGA1 hCRe htwistedSpectral) ho ((BundledImplications.V.P2.degreeShifting hGA1.p2 htwistedSpectral) hV)
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.galF8 (hV : MiddleDegreeVanishing.Van) (hr : ModularityOverCMFields.Q.ResidualHypothesesHold) : Q.WeightZeroCrystallineGaloisRep := (BundledImplications.V.LiftingLocalGlobalAtP.galF6 hGA1 hCRe htwistedSpectral) ((BundledImplications.V.P2.degreeShifting hGA1.p2 htwistedSpectral) hV) hr
end DerivedPatching
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocalGlobalTorsion.FinalU
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.FinalU.coreU : T.RankTwoFactorUnramified := T.rankTwoFactorUnramified_of_galoisFamilyExists T.coefficient_extension_holds T.sep_holds₂ T.splitting_statement_holds T.surjectiveOfResidualTraceNe_holds₂
  (T.galoisFamilyExistsUnramified_of_ext_of_cft_of_galW T.coefficient_extension_holds T.cft_holds (BundledImplications.V.GaloisRepProperties.Top.galW hGA1 htwistedSpectral)) (T.admExU_of_chr T.chebotarev_degree_one_places_holds) T.cft_holds
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.FinalU.pieceU : T.PieceU := T.pieceU_of (BundledImplications.V.BundledAttachedRepresentations.FinalU.coreU hGA1 htwistedSpectral) (T.galoisFamilyExistsUnramified_of_ext_of_cft_of_galW T.coefficient_extension_holds T.cft_holds (BundledImplications.V.GaloisRepProperties.Top.galW hGA1 htwistedSpectral)) (T.admExU_of_chr T.chebotarev_degree_one_places_holds)
  T.quoOf_holds (T.tWof_of_quoOf T.quoOf_holds) T.ihOf2_holds T.fLtU_holds T.fontaineLaffailleUntwistCover_holds T.localTwistCharacterCrystalline_holds (BundledImplications.V.BundledAttachedRepresentations.T.galois_eigenvector_statement_holds hGA1 htwistedSpectral) (BundledImplications.V.BundledAttachedRepresentations.T.galoisInertiaSeparatedBlocks_main hGA1 htwistedSpectral) (BundledImplications.V.CrystallineProperty.crW hGA1 hCRe htwistedSpectral) T.cft_holds
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.FinalU.main2U : Main2U := T.main2U_of T.glueU_holds (BundledImplications.V.BundledAttachedRepresentations.FinalU.pieceU hGA1 hCRe htwistedSpectral)
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.BundledAttachedRepresentations.FinalU.th2U (hds : DegreeShiftingUniformUnramified) : DerivedPatching.U.WeightZeroLiftingTheorem := U.localGlobalCompatibility_of_degreeShifting (BundledImplications.V.BundledAttachedRepresentations.FinalU.main2U hGA1 hCRe htwistedSpectral) hds (ModularityOverCMFields.resOfU ModularityOverCMFields.imIrr)
end LocalGlobalTorsion.FinalU
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DerivedPatching
variable (hV : MiddleDegreeVanishing.Van)
include hV
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.liftV : ModularityOverCMFields.Lift := (BundledImplications.V.LiftingLocalGlobalAtP.lift08 hGA1 hCRe htwistedSpectral) (BundledImplications.V.P2.classToCuspFormUntempered hGA1.p2) hV
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.lift1UV : ModularityOverCMFields.Lift1U := (BundledImplications.V.P2.localGlobalAtP_liftOne hGA1.p2) ((BundledImplications.V.BundledAttachedRepresentations.FinalU.th2U hGA1 hCRe htwistedSpectral) ((BundledImplications.V.P2.degreeShiftingUnramified hGA1.p2 htwistedSpectral) hV))
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.lift0UV : ModularityOverCMFields.Lift0U := (BundledImplications.V.P2.localGlobalAtP_liftZero hGA1.p2) (BundledImplications.V.P2.classToCuspFormUntempered hGA1.p2) ((BundledImplications.V.BundledAttachedRepresentations.FinalU.th2U hGA1 hCRe htwistedSpectral) ((BundledImplications.V.P2.degreeShiftingUnramified hGA1.p2 htwistedSpectral) hV))
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.congruences_all_degrees_holds : ModularityOverCMFields.U.CgAllD := (BundledImplications.V.LiftingLocalGlobalAtP.cgAllD hGA1 htwistedSpectral) ((BundledImplications.V.P2.degreeShiftingUnramified hGA1.p2 htwistedSpectral) hV)
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.galoisRep_rank_two_holds : Q.WeightZeroCrystallineGaloisRep := (BundledImplications.V.LiftingLocalGlobalAtP.galF8 hGA1 hCRe htwistedSpectral) hV (ModularityOverCMFields.Q.residualHypotheses_of_imageIrreducible ModularityOverCMFields.imIrr)
include hGA1 hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.LiftingLocalGlobalAtP.allV : ModularityOverCMFields.ModularityLiftingOnePlaceBound ∧ ModularityOverCMFields.LGp ∧ ModularityOverCMFields.Lift ∧ ModularityOverCMFields.Lift1U ∧ ModularityOverCMFields.Lift0U ∧ ModularityOverCMFields.U.CgAllD ∧ ModularityOverCMFields.Q.GaloisRepOverBaseField :=
  ⟨(BundledImplications.V.LiftingLocalGlobalAtP.lift_of_vanishing hGA1 hCRe htwistedSpectral) hV, (BundledImplications.V.LiftingLocalGlobalAtP.localGlobal_at_p_of_vanishing hGA1 htwistedSpectral) hV, (BundledImplications.V.LiftingLocalGlobalAtP.liftV hGA1 hCRe htwistedSpectral) hV, (BundledImplications.V.LiftingLocalGlobalAtP.lift1UV hGA1 hCRe htwistedSpectral) hV, (BundledImplications.V.LiftingLocalGlobalAtP.lift0UV hGA1 hCRe htwistedSpectral) hV, (BundledImplications.V.LiftingLocalGlobalAtP.congruences_all_degrees_holds hGA1 htwistedSpectral) hV, Q.galois_representation_base_field ((BundledImplications.V.LiftingLocalGlobalAtP.galoisRep_rank_two_holds hGA1 hCRe htwistedSpectral) hV)⟩
end DerivedPatching
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.ResultsFromVanishing.fontaineMazur_of_vanishing (v : MiddleDegreeVanishing.Van) : WithoutGenericity.FontaineMazurCrystallineCMSplit ∧ FontaineMazurWithoutRamanujan ∧ ModularityLiftingWithoutRamanujan ∧ CrystallineAutomorphyCMField.Main ∧ OrdinaryModularityCMField.Main ∧ (U.FontaineLaffailleInertialCharsUnram → WithoutGenericity.FontaineMazurGL2CMUnramified) := by
  obtain ⟨h, g, s, -, u, w, -⟩ := (BundledImplications.V.LiftingLocalGlobalAtP.allV hGA1 hCRe htwistedSpectral) v
  have f := (BundledImplications.V.P2.fontaineMazurOfLifting hGA1.p2 hCoh) h g s u w
  exact ⟨f.1, (BundledImplications.V.P2.vanishing_fontaineMazurZero hGA1.p2 hCoh) h g s u w, (BundledImplications.V.P2.vanishing_modularityLiftingZero hGA1.p2) s, f.2.1, f.2.2, (BundledImplications.V.P2.fontaineMazurGL2CMUnramOfLifting hGA1.p2 hCoh) h g u w⟩
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.ResultsFromVanishing.freeOfVan (v : MiddleDegreeVanishing.Van) : FontaineMazurOrdinaryCMNoGenericity ∧ ModularityLiftingOrdinaryNoGenericity ∧ WeightZeroGaloisRepCM ∧ (U.FontaineLaffailleInertialCharsUnram → WithoutGenericity.FontaineMazurCrystallineCMNoGenericity) := by
  obtain ⟨h, g, s, -, u, w, f⟩ := (BundledImplications.V.LiftingLocalGlobalAtP.allV hGA1 hCRe htwistedSpectral) v
  have t := U.torElOf TotallyRealModularity.inertia_preserves_SL2_holds
  obtain ⟨a, b, c⟩ := (U.freeOf RamanujanSelberg.up).2 (U.genFreeOf t TotallyRealModularity.mdlEx)
  exact ⟨a ((BundledImplications.V.P2.vanishing_fontaineMazurZero hGA1.p2 hCoh) h g s u w), b ((BundledImplications.V.P2.vanishing_modularityLiftingZero hGA1.p2) s), c ((BundledImplications.V.P2.vanishing_galoisCMOf hGA1.p2) f),
    fun x => (U.freeOf RamanujanSelberg.up).1 (U.genAutoOf t) ((BundledImplications.V.P2.fontaineMazurUnramOfLifting hGA1.p2 hCoh) False h g (U.liftOf.2.2.2 u) w x)⟩
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.ResultsFromVanishing.surfOfVan (v : MiddleDegreeVanishing.Van) : PotentialRMSurfaceModularity ∧ AbelianSurfaceModularityStatement.Main ∧ DerivedPatching.CompatibleSystemModularity.RankTwoCompatibleSystemModularityCM := by
  obtain ⟨h, g, s, -, u, w, -⟩ := (BundledImplications.V.LiftingLocalGlobalAtP.allV hGA1 hCRe htwistedSpectral) v
  have f := S.surfOf (S.deltaOf (S.gl2KOf S.ordinaryFullOrReducible_holds S.muO S.membersPotentiallyAbelian_holds
    (S.full_ordinary_modular_reduction RamanujanSelberg.up ((BundledImplications.V.P2.fontaineMazurCrystallineOfLifting hGA1.p2 hCoh) h g s u w) (U.genAutoOf (U.torElOf TotallyRealModularity.inertia_preserves_SL2_holds)) TotallyRealModularity.FontaineLaffaille.ordBox) AbelianSurfaceModularity.pac)
    AbelianSurfaceModularity.endomorphismActionPieces_holds AbelianSurfaceModularity.ordinaryDistinguishedPrimes_holds AbelianSurfaceModularity.ord (BundledImplications.V.P2.modularityClauseOne hGA1.p2) (AbelianSurfaceModularity.pord AbelianSurfaceModularity.endomorphismActionPieces_holds) AbelianSurfaceModularity.pac (BundledImplications.V.P2.modularSumInduction₂ hGA1.p2)) (BundledImplications.V.FontaineMazurGLTwoImplications.i4T hGA1 hCoh hSBg) AbelianSurfaceModularity.ok2 AbelianSurfaceModularity.endomorphismActionPieces_holds AbelianSurfaceModularity.L.sys AbelianSurfaceModularity.L.nilpotentGivesRealProjector_holds
  exact ⟨f, S.abelianSurfaceModularity_of_surf f, DerivedPatching.sysOf' ((BundledImplications.V.P2.fontaineMazurOfLifting hGA1.p2 hCoh) h g s u w).1⟩
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.ResultsFromVanishing.surfLOfVan (v : MiddleDegreeVanishing.Van) : PotentialRMSurfaceLFunction := by
  obtain ⟨h, g, s, -, u, w, -⟩ := (BundledImplications.V.LiftingLocalGlobalAtP.allV hGA1 hCRe htwistedSpectral) v
  exact S.surfLOf (S.deltacOf (S.gl2Type_modular_cmField_variant_reduction S.ordinaryFullOrReducible_holds S.muO S.membersPotentiallyAbelian_holds
    (S.full_ordinary_modular_variant_reduction RamanujanSelberg.up ((BundledImplications.V.P2.fontaineMazurCrystallineOfLifting hGA1.p2 hCoh) h g s u w) (U.genAutoOf (U.torElOf TotallyRealModularity.inertia_preserves_SL2_holds)) TotallyRealModularity.FontaineLaffaille.ordBox) AbelianSurfaceModularity.pac)
    AbelianSurfaceModularity.endomorphismActionPieces_holds AbelianSurfaceModularity.ordinaryDistinguishedPrimes_holds AbelianSurfaceModularity.ord (BundledImplications.V.P2.modularityClauseTwo hGA1.p2) (AbelianSurfaceModularity.pord AbelianSurfaceModularity.endomorphismActionPieces_holds) AbelianSurfaceModularity.pac (BundledImplications.V.P2.modularSumInductionExact₂ hGA1.p2))
    ((BundledImplications.V.P2.modularityClauseFour hGA1.p2) 0 (AbelianSurfaceModularity.fontaineMazur_ordinary_exact_zero ((BundledImplications.V.FontaineMazurGLTwoImplications.fontaineMazurOrdinary_of_shape_bundled hGA1 hCoh hSBg) (BundledImplications.V.DescentFontaineMazur.fontaineMazur_ordinary_unramified hGA1 hCoh hSBg) TotallyRealModularity.shapeO TotallyRealModularity.FontaineLaffaille.ordBox))) AbelianSurfaceModularity.ok2 AbelianSurfaceModularity.endomorphismActionPieces_holds AbelianSurfaceModularity.L.sys AbelianSurfaceModularity.L.nilpotentGivesRealProjector_holds AbelianSurfaceModularity.ent
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.V.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.BundledImplications.V.ResultsFromVanishing.endsOfVan (v : MiddleDegreeVanishing.Van) : Ends := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := (BundledImplications.V.ResultsFromVanishing.main_results_of_degreeShifting hGA1 hCoh hCRe htwistedSpectral) ((BundledImplications.V.P2.degreeShifting hGA1.p2 htwistedSpectral) v)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := (BundledImplications.V.ResultsFromVanishing.fontaineMazur_of_vanishing hGA1 hCoh hCRe htwistedSpectral) v
  obtain ⟨c1, c2, c3, c4⟩ := (BundledImplications.V.ResultsFromVanishing.freeOfVan hGA1 hCoh hCRe htwistedSpectral) v
  obtain ⟨d1, d2, d3⟩ := (BundledImplications.V.ResultsFromVanishing.surfOfVan hGA1 hCoh hSBg hCRe htwistedSpectral) v
  exact ⟨a1, a2, a4, a5, a6, a7, b3, c2, a8, c3, b2, c1, b1, b6 DerivedPatching.boxFlU, c4 DerivedPatching.boxFlU, d3, d1, (BundledImplications.V.ResultsFromVanishing.surfLOfVan hGA1 hCoh hSBg hCRe htwistedSpectral) v, a3, b5, b4, d2⟩
end ModularityOverCMFields
end
