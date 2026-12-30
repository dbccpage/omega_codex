import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.AdelicGaloisExtension
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.Invariance
import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.Main
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusGaloisInvariance
open ArtinGalois.Fam ArtinGaloisProofs.GaloisNebentypusLocal
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}

set_option maxHeartbeats 800000 in
theorem invNebentypusAtPoint_inv (hfin : IsOfFinOrder χ.μ) (hE : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) :
    ∃ c0, ∀ cc ≥ c0, ∀ γ (hγ : GalK D γ) (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K),
      AdExt D γ hγ a → (∀ v ∈ LevelSubgroup D n cc, gA D a γ v ∈ LevelSubgroup D n cc) →
      ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (gA D a γ v) = invNebentypusAtPoint f v := by
  have hLN := ArtinGalois.Fam.locNorm_holds
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.NebentypusLocalLevels.ker_open χ hfin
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
  choose src φ hφ using fun w' => ArtinGaloisProofs.LevelGaloisStability.places a w'
  have hK : ∀ w', ∀ x : D.K, φ w' (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x) :=
    fun w' => completion_equiv_algebraMap_eq_galois a haK (φ w') (hφ w')
  have hr : ∀ w', ArtinGaloisProofs.LevelGaloisStability.Rel hγ (src w') w' := fun w' => ArtinGaloisProofs.LevelGaloisStability.rel_of (φ w') (hK w')
  have hinj : ∀ (S : Set (RamanujanSelberg.Pl D.K)), Set.InjOn src S := fun S w1 _ w2 _ he =>
    src_inj' a (φ w1) (φ w2) (hφ w1) (hφ w2) he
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
    refine loc_W hLN hγ a haK (φ w') (hφ w') hws h h' hcc1 v ((hvS (src w')).2.1 hws) ?_ ((hgS w').2.1 hw') ?_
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
    refine loc_L hγ a haK (φ w') (hφ w') hws v ((hvS (src w')).2.2.1 hws) ?_
    rw [← map_inv]; exact (hviS (src w')).2.2.1 hws
  have h1 := hU _ hq
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  rw [ArtinGaloisProofs.ProductLevelExistence.invNebentypusAtPoint_eq hE, ArtinGaloisProofs.ProductLevelExistence.invNebentypusAtPoint_eq hE, hL, map_inv χ.μ, map_inv χ.μ, h1]

theorem level_map (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) {cc : ℕ} (hcc : 1 ≤ cc) {γ : AbsGaloisRat}
    (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (hstab : ∀ v ∈ LevelSubgroup D n cc, gA D a γ v ∈ LevelSubgroup D n cc)
    (hneb : ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (gA D a γ v) = invNebentypusAtPoint f v)
    {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hP : ArtinGalois.CohomologicalHeckeSystems.IsProd D U' Uw)
    (hw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
    (hle : U' ≤ LevelSubgroup D n cc) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ U') : gA D a γ u ∈ U' := by
  rw [hP.1]
  intro w'
  have hgU : gA D a γ u ∈ LevelSubgroup D n cc := hstab u (hle hu)
  have hgS : gA D a γ u ∈ LevelSubgroupConditions D n cc := by rw [← (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc).1]; exact hgU
  refine ⟨atW D w' (gA D a γ u), ?_, rfl⟩
  rw [← SetLike.mem_coe, hw w']
  refine ⟨hgS w', fun x' hx' => ?_⟩
  choose src φ hφ using fun w' => ArtinGaloisProofs.LevelGaloisStability.places a w'
  obtain ⟨h, hh, he⟩ := (hP.1 u).1 hu (src w')
  have hh' : atW D (src w') u = h := Units.ext he.symm
  rw [← SetLike.mem_coe, hw (src w'), ← hh'] at hh
  have hxU : ArtinGaloisProofs.DoubleCosetLeftReps.loc (src w') D.N (atW D (src w') u) ∈ LevelSubgroup D n cc :=
    (ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc _ _).2 hh.1
  have hx1 := hh.2 _ ((ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff _ _ _).2 rfl)
  have e : x' = gA D a γ (ArtinGaloisProofs.DoubleCosetLeftReps.loc (src w') D.N (atW D (src w') u)) := by
    refine ArtinGaloisProofs.DoubleCosetLeftReps.adelicGroup_ext_localComponent fun v => Units.ext ?_
    ext i j
    rw [(ArtinGaloisProofs.LevelGaloisStability.atW_gA_val_apply (γ := γ) a (φ v) (hφ v) _ i j).1]
    by_cases hv : v = w'
    · subst hv
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, hx'.1]
      exact congrArg _ (ArtinGaloisProofs.LevelGaloisStability.atW_gA_val_apply (γ := γ) a (φ v) (hφ v) u i j).1
    · have hne : src v ≠ src w' := fun he' => hv (src_inj' a (φ v) (φ w') (hφ v) (hφ w') he')
      rw [hx'.2 v hv, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hne]
      simp [Matrix.one_apply, apply_ite (φ v), eq_comm]
  rw [e, hneb _ hxU, hx1]

end ArtinGaloisProofs.NebentypusGaloisInvariance
