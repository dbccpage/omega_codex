import Gln.ArtinConjecture.GaloisFields.Families.OperatorsBaseChange.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.Invariance
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.OperatorExistence
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LevelStability
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.PermutationIntertwines
import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.Main
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OperatorsCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)
open ArtinGaloisProofs.GaloisNebentypusLocal

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}

set_option maxHeartbeats 800000 in
theorem invNebentypusAtPoint_gal (hfin : IsOfFinOrder χ.μ) (hE : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) :
    ∃ c0, ∀ cc ≥ c0, ∀ (γ : AbsGaloisRat) (hγ : GalK D γ) a, AdExt D γ hγ a → (∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc) →
      ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (gA D a γ v) = invNebentypusAtPoint f v := by
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.NebentypusLocalLevels.ker_open χ hfin
  have hLN := ArtinGalois.Fam.locNorm_holds
  have hm : ∀ w : RamanujanSelberg.Pl D.K, ∃ m : ℕ, ∀ (h : ∃ v : D.P, PlaceLiesAbove w v.1) (x : (w.adicCompletionIntegers D.K)ˣ)
      (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) →
      (QuotientGroup.mk (atv h.choose y) : WeightGroup D) ∈ U := by
    intro w
    by_cases h : ∃ v : D.P, PlaceLiesAbove w v.1
    · obtain ⟨k, hk⟩ := ArtinGaloisProofs.NebentypusWeightPart.weightGroup_mem_nhds_of_congr_one U h.choose
      obtain ⟨_, _, hc3⟩ := hLN B D h.choose.1 w h.choose.2 h.choose_spec
      obtain ⟨m, hm⟩ := hc3 k
      exact ⟨m, fun _ x y h1 h2 => hk y (hm x y h1 h2)⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose mf hmf using hm
  obtain ⟨M, hM⟩ := ((ArtinGaloisProofs.NebentypusWeightPart.finite_In (D := D)).image mf).bddAbove
  refine ⟨M + 1, fun cc hcc γ hγ a ha hstab v hv => ?_⟩
  have hcc1 : 1 ≤ cc := by omega
  have hset := (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc).1
  have hvS : v ∈ LevelSubgroupConditions D n cc := by rw [← hset]; exact hv
  have hviS : v⁻¹ ∈ LevelSubgroupConditions D n cc := by rw [← hset]; exact inv_mem hv
  have hgv : gA D a γ v ∈ LevelSubgroup D n cc := hstab v hv
  have hgS : gA D a γ v ∈ LevelSubgroupConditions D n cc := by rw [← hset]; exact hgv
  have hgiS : (gA D a γ v)⁻¹ ∈ LevelSubgroupConditions D n cc := by rw [← hset]; exact inv_mem hgv
  have haK := ha.1
  choose src ψ hψ using fun w' => ArtinGaloisProofs.LevelGaloisStability.places a w'
  have hK : ∀ w', ∀ x : D.K, ψ w' (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x) :=
    fun w' => completion_equiv_algebraMap_eq_galois a haK (ψ w') (hψ w')
  have hr : ∀ w', ArtinGaloisProofs.LevelGaloisStability.Rel hγ (src w') w' := fun w' => ArtinGaloisProofs.LevelGaloisStability.rel_of (ψ w') (hK w')
  have hinj : ∀ (S : Set (RamanujanSelberg.Pl D.K)), Set.InjOn src S := fun S w1 _ w2 _ he =>
    src_inj' a (ψ w1) (ψ w2) (hψ w1) (hψ w2) he
  have hmaps : ∀ Z : Set (RamanujanSelberg.Pl D.F), Set.MapsTo src {w | D.LiesAbovePlaceSet₂ Z w} {w | D.LiesAbovePlaceSet₂ Z w} :=
    fun Z w' hw' => (ArtinGaloisProofs.LevelGaloisStability.In_iff (hr w') Z).1 hw'
  have hq : normDetCharacter D (gA D a γ v) * (normDetCharacter D v)⁻¹ ∈ U := by
    rw [ArtinGaloisProofs.NebentypusWeightPart.normDetCharacter_eq, ArtinGaloisProofs.NebentypusWeightPart.normDetCharacter_eq]
    have e2 : (∏ᶠ (w : RamanujanSelberg.Pl D.K) (_ : D.LiesAbovePlaceSet₂ D.P w),
        (if h : ∃ v' : D.P, PlaceLiesAbove w v'.1 then ArtinGaloisProofs.NebentypusWeightPart.NebentypusLocalFactor h (atW D w v) else 1)) =
        ∏ᶠ (w' : RamanujanSelberg.Pl D.K) (_ : D.LiesAbovePlaceSet₂ D.P w'),
        (if h : ∃ v' : D.P, PlaceLiesAbove (src w') v'.1 then ArtinGaloisProofs.NebentypusWeightPart.NebentypusLocalFactor h (atW D (src w') v) else 1) :=
      (reindex {w | D.LiesAbovePlaceSet₂ D.P w} ArtinGaloisProofs.NebentypusWeightPart.finite_In src (hinj _) (hmaps _)
        (fun w => if h : ∃ v' : D.P, PlaceLiesAbove w v'.1 then ArtinGaloisProofs.NebentypusWeightPart.NebentypusLocalFactor h (atW D w v) else 1)).symm
    rw [e2, fp_div _ ArtinGaloisProofs.NebentypusWeightPart.finite_In]
    apply ArtinGaloisProofs.NebentypusWeightPart.fp_mem U.toSubgroup
    intro w' hw'
    have hws : D.LiesAbovePlaceSet₂ D.P (src w') := hmaps _ hw'
    have h : ∃ v' : D.P, PlaceLiesAbove (src w') v'.1 := by
      obtain ⟨v', hv', hov⟩ := hws
      exact ⟨⟨v', hv'⟩, hov⟩
    have h' : ∃ v' : D.P, PlaceLiesAbove w' v'.1 := by
      obtain ⟨v', hv', hov⟩ := hw'
      exact ⟨⟨v', hv'⟩, hov⟩
    rw [dif_pos h, dif_pos h']
    have hle : mf (src w') ≤ cc := by
      have := hM ⟨src w', hws, rfl⟩
      omega
    refine loc_W hLN hγ a haK (ψ w') (hψ w') hws h h' hcc1 v ((hvS (src w')).2.1 hws) ?_ ((hgS w').2.1 hw') ?_
      U.toSubgroup (mf (src w')) hle (hmf (src w') h)
    · rw [← map_inv]; exact (hviS (src w')).2.1 hws
    · rw [← map_inv]; exact (hgiS w').2.1 hw'
  have hL : logLowerBlockDet D n (gA D a γ v) = logLowerBlockDet D n v := by
    rw [ArtinGaloisProofs.NebentypusDeterminant.logDet_eq_finprod_local_factors, ArtinGaloisProofs.NebentypusDeterminant.logDet_eq_finprod_local_factors]
    have e3 : (∏ᶠ w ∈ {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, ArtinGaloisProofs.NebentypusDeterminant.fac n w v) =
        ∏ᶠ w' ∈ {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, ArtinGaloisProofs.NebentypusDeterminant.fac n (src w') v :=
      (reindex _ (ArtinGaloisProofs.NebentypusDeterminant.in_finite n) src (hinj _) (hmaps _) (fun w => ArtinGaloisProofs.NebentypusDeterminant.fac n w v)).symm
    rw [e3]
    apply finprod_mem_congr rfl
    intro w' hw'
    have hws : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) (src w') := hmaps _ hw'
    refine loc_L hγ a haK (ψ w') (hψ w') hws v ((hvS (src w')).2.2.1 hws) ?_
    rw [← map_inv]; exact (hviS (src w')).2.2.1 hws
  have h1 := hU _ hq
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  rw [ArtinGaloisProofs.ProductLevelExistence.invNebentypusAtPoint_eq hE, ArtinGaloisProofs.ProductLevelExistence.invNebentypusAtPoint_eq hE, hL, map_inv χ.μ, h1, map_inv χ.μ]

variable {W0 : BasicWeightData D} {cc : ℕ}

set_option maxHeartbeats 800000 in
theorem Lev.gal_ex (L : Lev W0 f cc) (hAd : AdUniqEx) (hPerm : PermUniqEx) (hRestrictionMapsStabilizers : GalStabIn)
    (hneb : ∀ (γ : AbsGaloisRat) (hγ : GalK D γ) a, AdExt D γ hγ a → (∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc) →
      ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (gA D a γ v) = invNebentypusAtPoint f v) (γ : AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹) :
    letI := imageRingAlgebra f
    ∃ φA : Rep.res (gK D γ⁻¹ hγ') (TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)) ⟶
        TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f),
      FiniteModelHeckeGalois.IsGalOpW W0 cc (epsA f) γ hγ hγ' φA ∧
      ∀ (R : Type) [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
        (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)
        (ε : FiniteAdelicGL₁₁ D → Rˣ) (φ' : Rep.res (gK D γ⁻¹ hγ') (TwistedWeightCochains c W0 n cc ε) ⟶ TwistedWeightCochains c W0 n cc ε),
        FiniteModelHeckeGalois.IsGalOpW W0 cc ε γ hγ hγ' φ' →
        ∀ y' y, IsCoefficientChange W0 f cc φR hφ ε y' y → IsCoefficientChange W0 f cc φR hφ ε (φ'.hom.toLinearMap y') (φA.hom.toLinearMap y) := by
  letI := imageRingAlgebra f
  obtain ⟨⟨a, ha⟩, auniq⟩ := hAd B D γ hγ
  obtain ⟨⟨P, hPm, hP⟩, puniq⟩ := hPerm B D c W0 γ hγ
  have hsub : ∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc := fun u hu => hRestrictionMapsStabilizers B D n cc γ hγ L.hcc u hu a ha.1
  have hiff := ArtinGalois.Fam.galStab_holds B D n cc γ hγ a ha hsub
  have hUs : ∀ u ∈ LevelSubgroup D n cc, (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGaloisMulEquiv a γ).symm u ∈ LevelSubgroup D n cc := fun u hu =>
    (hiff _).2 (by
      show gA D a γ (gA D a.symm γ u) ∈ LevelSubgroup D n cc
      rw [ArtinGaloisProofs.GaloisOperatorOnForms.gA_gA_symm_apply]; exact hu)
  have H := L.twA
  have eA : ∀ u : LevelSubgroup D n cc, twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f) u =
      ((epsA f u.1 : (chS f).rangeˣ) : (chS f).range) •
        LinearMap.baseChange (chS f).range (((WeylModulePadicRepresentation (WFb W0) (pPart D u.1)).restrictScalars c.O).restrict (H.1 u)) := by
    intro u
    unfold twistedWeightModuleRep twRep
    rw [dif_pos ⟨H.2.1, H.2.2⟩]
    show twAct (DescendedBasicLattice c W0) (chS f).range (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => epsA f u.1) u = _
    unfold twAct
    rw [dif_pos (H.1 u)]
  have hQ : ∀ (v u : LevelSubgroup D n cc), gA D a γ v.1 = u.1 → ∀ x,
      LinearMap.baseChange (chS f).range ((P.restrictScalars c.O).restrict hP)
        (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f) v x) =
        twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f) u
          (LinearMap.baseChange (chS f).range ((P.restrictScalars c.O).restrict hP) x) := by
    intro v u huv x
    rw [eA, eA]
    have hcomp : ((P.restrictScalars c.O).restrict hP) ∘ₗ
        (((WeylModulePadicRepresentation (WFb W0) (pPart D v.1)).restrictScalars c.O).restrict (H.1 v)) =
        (((WeylModulePadicRepresentation (WFb W0) (pPart D u.1)).restrictScalars c.O).restrict (H.1 u)) ∘ₗ
          ((P.restrictScalars c.O).restrict hP) :=
      LinearMap.ext fun y => Subtype.ext (by
        show P (WeylModulePadicRepresentation (WFb W0) (pPart D v.1) y.1) = WeylModulePadicRepresentation (WFb W0) (pPart D u.1) (P y.1)
        rw [ArtinGalois.Fam.galVRep_holds B D W0 γ hγ a P v.1 ha hPm y.1, huv])
    have hn0 : invNebentypusAtPoint f u.1 = invNebentypusAtPoint f v.1 := by rw [← huv]; exact hneb γ hγ a ha hsub v.1 v.2
    have hn : epsA f u.1 = epsA f v.1 := Units.ext (Subtype.ext (congrArg Units.val hn0))
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul, hn, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_comp, LinearMap.comp_apply]
  refine ⟨ArtinGaloisProofs.GaloisOperatorOnForms.phiHom D (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGaloisMulEquiv a γ) (gK D γ⁻¹ hγ')
    (LinearMap.baseChange (chS f).range ((P.restrictScalars c.O).restrict hP)) hUs hQ
    (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGalois_rationalEmbedding_galois_inv a γ hγ hγ' ha.1), fun a' P' hP' ha' hac hPm' F g => ?_,
    fun R _ _ φR hφ ε φ' h' y' y hy g => ?_⟩
  · obtain rfl : a' = a := auniq a' a ⟨ha', hac⟩ ha
    obtain rfl : P' = P := puniq P' P hPm' hPm
    exact ArtinGaloisProofs.GaloisOperatorOnForms.phiHom_apply D _ _ _ _ _ _ F g
  · obtain ⟨g0, rfl⟩ : ∃ g0, gA D a γ g0 = g := ⟨gA D a.symm γ g, ArtinGaloisProofs.GaloisOperatorOnForms.gA_gA_symm_apply a γ g⟩
    rw [h' a P hP ha.1 ha.2 hPm y' g0, hy g0]
    refine Eq.trans ?_ (congrArg (coefficientChangeMap₂ W0 f φR hφ) (ArtinGaloisProofs.GaloisOperatorOnForms.phiHom_apply D _ _ _ _ _ _ y g0).symm)
    exact (coefficientChangeMap_baseChange _ _).symm

end ArtinGaloisProofs.OperatorsCoefficientChange
