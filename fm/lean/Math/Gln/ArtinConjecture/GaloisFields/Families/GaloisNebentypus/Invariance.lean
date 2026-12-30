import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.LevelPart
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisNebentypusLocal
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

theorem src_inj' {B : Base} {D : Datum B} (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    {s1 s2 w1 w2 : RamanujanSelberg.Pl D.K}
    (φ1 : s1.adicCompletion D.K ≃+* w1.adicCompletion D.K) (φ2 : s2.adicCompletion D.K ≃+* w2.adicCompletion D.K)
    (h1 : ∀ g, a g w1 = φ1 (g s1)) (h2 : ∀ g, a g w2 = φ2 (g s2)) (he : s1 = s2) : w1 = w2 := by
  subst he
  exact src_inj a φ1 φ2 h1 h2

theorem fp_div {α G : Type} [CommGroup G] (P : α → Prop) (hs : {a | P a}.Finite) (f g : α → G) :
    (∏ᶠ (a) (_ : P a), f a) * (∏ᶠ (a) (_ : P a), g a)⁻¹ = ∏ᶠ (a) (_ : P a), f a * (g a)⁻¹ := by
  have e1 : (∏ᶠ (a) (_ : P a), f a * (g a)⁻¹) = (∏ᶠ (a) (_ : P a), f a) * ∏ᶠ (a) (_ : P a), (g a)⁻¹ :=
    finprod_mem_mul_distrib (s := {a | P a}) hs
  have e2 : (∏ᶠ (a) (_ : P a), (g a)⁻¹) = (∏ᶠ (a) (_ : P a), g a)⁻¹ :=
    finprod_mem_inv_distrib (s := {a | P a}) _ hs
  rw [e1, e2]

set_option maxHeartbeats 800000 in
theorem main (hLN : LocNorm) : GaloisInvariantInverseNebentypus := by
  intro B D c n 𝔞 h𝔞
  obtain ⟨_, U, _, hU⟩ := h𝔞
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
  have hq2 : (normDetCharacter D (gA D a γ v))⁻¹ * ((normDetCharacter D v)⁻¹)⁻¹ ∈ U := by
    have := U.inv_mem hq
    rw [mul_inv_rev, inv_inv] at this
    rw [inv_inv, mul_comm]
    exact this
  have hP : ArtinGaloisProofs.NebentypusWeightPart.Phi D c n 𝔞 (normDetCharacter D (gA D a γ v))⁻¹ = ArtinGaloisProofs.NebentypusWeightPart.Phi D c n 𝔞 (normDetCharacter D v)⁻¹ := by
    calc ArtinGaloisProofs.NebentypusWeightPart.Phi D c n 𝔞 (normDetCharacter D (gA D a γ v))⁻¹
        = ArtinGaloisProofs.NebentypusWeightPart.Phi D c n 𝔞 ((normDetCharacter D (gA D a γ v))⁻¹ * ((normDetCharacter D v)⁻¹)⁻¹ * (normDetCharacter D v)⁻¹) := by
          rw [inv_mul_cancel_right]
      _ = ArtinGaloisProofs.NebentypusWeightPart.Phi D c n 𝔞 ((normDetCharacter D (gA D a γ v))⁻¹ * ((normDetCharacter D v)⁻¹)⁻¹) *
            ArtinGaloisProofs.NebentypusWeightPart.Phi D c n 𝔞 (normDetCharacter D v)⁻¹ := ArtinGaloisProofs.NebentypusWeightPart.Phi_mul D c n 𝔞 _ _
      _ = ArtinGaloisProofs.NebentypusWeightPart.Phi D c n 𝔞 (normDetCharacter D v)⁻¹ := by rw [ArtinGaloisProofs.NebentypusWeightPart.Phi_one_of_mem hU hq2, one_mul]
  unfold inverseNebentypus
  rw [hL, map_mul, map_mul]
  congr 1
  apply Units.ext
  exact hP

end ArtinGaloisProofs.GaloisNebentypusLocal

theorem ArtinGalois.Fam.galoisNebentypusOfLocalNorm_holds : ArtinGalois.Fam.GaloisNebentypusOfLocalNorm := by
  unfold ArtinGalois.Fam.GaloisNebentypusOfLocalNorm
  intro _ _ hLN
  exact ArtinGaloisProofs.GaloisNebentypusLocal.main hLN
