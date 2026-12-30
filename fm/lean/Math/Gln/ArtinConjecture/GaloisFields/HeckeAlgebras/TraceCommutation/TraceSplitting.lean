import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.TraceCommutation.TrivialCoefficients
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceMapHeckeCommute
open ArtinGalois.Fam ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44 ArtinGaloisProofs.OperatorSupportExpansion ArtinGaloisProofs.ResCorCochainOperators
open DworkFamily.St (Ql)

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

theorem localComponent_mem_maximalCompact (hcc : 1 ≤ cc) (w : AuxiliaryLevelPlace D n) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D 0 cc) :
    tau D w.1 (atW D w.1 u) ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w.1).v D.N := by
  have hs : ((LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) = LevelSubgroupConditions D 0 cc := (ArtinGalois.Fam.levelSubgroupOpenCompact_holds D 0 cc hcc).1
  have hu' : u ∈ LevelSubgroupConditions D 0 cc := by rw [← hs]; exact hu
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above w.2
  obtain ⟨-, -, -, d⟩ := hu' w.1
  have h : atW D w.1 u ∈ IntegralGeneralLinear₃ D w.1 := d fun ⟨v, hv, hov⟩ => by
    rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hj] at hv
    rcases hv with (hv | hv) | hv
    all_goals first
      | exact D.qS j n hv
      | exact D.qS j n (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv)
      | (rw [rn0] at hv; exact Set.notMem_empty _ hv)
  refine mem_integralGL_iff_entries.2 ?_
  unfold tau
  split_ifs
  · exact h
  · refine ⟨fun p q => ?_, fun p q => ?_⟩
    · rw [ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val]; exact h.2 q p
    · rw [← map_inv, ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val, inv_inv]; exact h.1 q p

theorem localEmbedding_mem_levelSubgroup_zero (hcc : 1 ≤ cc) (w : AuxiliaryLevelPlace D n) {a : G (LocalCorrespondence.lf w.1) D.N} (ha : a ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w.1).v D.N) :
    transportedLocalEmbedding₂ D w.1 a ∈ LevelSubgroup D 0 cc := by
  have hs : ((LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) = LevelSubgroupConditions D 0 cc := (ArtinGalois.Fam.levelSubgroupOpenCompact_holds D 0 cc hcc).1
  show _ ∈ (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))
  rw [hs]
  intro w'
  by_cases e : w' = w.1
  · subst e
    rw [localComponent_localEmbedding₂]
    obtain ⟨j, hj⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above w.2
    refine ⟨fun hi => ?_, fun hi => (ArtinGaloisProofs.AuxiliaryPlaceOperator.not_P hj hi).elim, fun hi => ?_, fun _ => ?_⟩
    · exfalso
      obtain ⟨v, hv, hov⟩ := hi
      rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hj] at hv
      exact D.qS j n hv.1
    · rw [rn0] at hi; obtain ⟨_, h, _⟩ := hi; exact h.elim
    · have h := mem_integralGL_iff_entries.1 ha
      unfold tau
      split_ifs
      · exact h
      · refine ⟨fun p q => ?_, fun p q => ?_⟩
        · rw [ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val]; exact h.2 q p
        · rw [← map_inv, ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val, inv_inv]; exact h.1 q p
  · rw [localComponent_localEmbedding_of_ne₄ e]
    exact ⟨fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup (D := D), fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _,
      fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _, fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints (D := D)⟩

theorem finite_parahoric_cosets_maximalCompact (w : AuxiliaryLevelPlace D n) :
    {a : G (LocalCorrespondence.lf w.1) D.N ⧸ J1g (x := LocalCorrespondence.lf w.1) (n := D.N) (B.b + 1) | a.out ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w.1).v D.N}.Finite := by
  have h := finiteSupport_maximalCompactIndicator (B := ℤ) (isOpen_parahoricSubgroup (x := LocalCorrespondence.lf w.1) (n := D.N) (B.b + 1))
  refine h.subset fun a ha => ?_
  show maximalCompactIndicator₂ (LocalCorrespondence.lf w.1) D.N ℤ a.out ≠ 0
  unfold maximalCompactIndicator₂
  rw [if_pos (show a.out ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w.1).v D.N from ha)]
  exact one_ne_zero

section ups
variable (hcc : 1 ≤ cc)
  (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
  (Hn : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
    (fun u => inverseNebentypus D c n (bI D c n 𝔞) u.1))
  (w : AuxiliaryLevelPlace D n)
  (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc))
include hcc H0 Hn

theorem trace_eq_sum_localHeckeAction (hψ : IsResCorOperator D c W0 n (bI D c n 𝔞) cc ψ) :
    ∃ Y : Finset (FiniteAdelicGL₁₁ D), (∀ y ∈ Y, ∀ a, Commute (transportedLocalEmbedding₂ D w.1 a) y) ∧ ∀ F g,
      (ArtinGalois.Fam.Rep.fn D ψ F).1 g = ∑ y ∈ Y,
        actF (locR hcc H0 Hn w) (maximalCompactIndicator₂ (LocalCorrespondence.lf w.1) D.N (Rb D c n 𝔞)) F.1 (g * y) := by
  obtain ⟨Y0, hY0, hsup⟩ := exists_Y (D := D) (n := n) hcc
  let J := J1g (x := LocalCorrespondence.lf w.1) (n := D.N) (B.b + 1)
  let h : FiniteAdelicGL₁₁ D → G (LocalCorrespondence.lf w.1) D.N := fun u => tau D w.1 (atW D w.1 u)
  have hmul : ∀ u u', h (u * u') = h u * h u' := fun u u' => by simp only [h, map_mul]
  have hjw : ∀ a, h (transportedLocalEmbedding₂ D w.1 a) = a := fun a => by simp only [h, localComponent_localEmbedding₂, tau_tau]
  have hn : ∀ u ∈ LevelSubgroup D n cc, h u ∈ J := fun u hu =>
    (tau_mem _).1 (by simp only [h, tau_tau]; exact ArtinGaloisProofs.AuxiliaryPlaceOperator.localComponent_mem_parahoric_at_auxiliary_place hcc ⟨u, hu⟩ w.2)
  let φ : FiniteAdelicGL₁₁ D → FiniteAdelicGL₁₁ D := fun y => (transportedLocalEmbedding₂ D w.1 (h y))⁻¹ * y
  have hφ1 : ∀ y, atW D w.1 (φ y) = 1 := fun y => by
    simp only [φ, h, map_mul, map_inv, localComponent_localEmbedding₂, tau_tau, inv_mul_cancel]
  let Y : Finset (FiniteAdelicGL₁₁ D) := (Y0.filter fun y => h y ∈ J).image φ
  have hYc : ∀ y ∈ Y, ∀ a, Commute (transportedLocalEmbedding₂ D w.1 a) y := fun y hy a => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
    exact commute_localEmbedding₂ a (hφ1 z)
  have hrel : ∀ y, h y ∈ J → y⁻¹ * φ y ∈ LevelSubgroup D n cc := fun y hy => by
    have e : φ y = y * (transportedLocalEmbedding₂ D w.1 (h y))⁻¹ := by
      have := (commute_localEmbedding₂ (h y) (hφ1 y)).inv_left.eq
      simp only [φ] at this ⊢
      rw [← mul_assoc] at this
      calc (transportedLocalEmbedding₂ D w.1 (h y))⁻¹ * y = transportedLocalEmbedding₂ D w.1 (h y) * ((transportedLocalEmbedding₂ D w.1 (h y))⁻¹ * ((transportedLocalEmbedding₂ D w.1 (h y))⁻¹ * y)) := by group
        _ = y * (transportedLocalEmbedding₂ D w.1 (h y))⁻¹ := by rw [← mul_assoc ((transportedLocalEmbedding₂ D w.1 (h y))⁻¹), this]; group
    rw [e, inv_mul_cancel_left]
    exact (LevelSubgroup D n cc).inv_mem ((localEmbedding_mem_levelSubgroup_iff hcc w _).2 hy)
  let T := (finite_parahoric_cosets_maximalCompact w).toFinset
  let Φ : (G (LocalCorrespondence.lf w.1) D.N ⧸ J) × FiniteAdelicGL₁₁ D → FiniteAdelicGL₁₁ D := fun p => transportedLocalEmbedding₂ D w.1 p.1.out * p.2
  have hT : ∀ a ∈ T, a.out ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w.1).v D.N := fun a ha => (finite_parahoric_cosets_maximalCompact w).mem_toFinset.1 ha
  have hY0m : ∀ y ∈ Y, y ∈ LevelSubgroup D 0 cc ∧ IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) y := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hz, hzJ⟩ := Finset.mem_filter.1 hz
    refine ⟨(LevelSubgroup D 0 cc).mul_mem ((LevelSubgroup D 0 cc).inv_mem (localEmbedding_mem_levelSubgroup_zero hcc w (localComponent_mem_maximalCompact hcc w (hY0.1 z hz)))) (hY0.1 z hz),
      fun w' hw' => ?_⟩
    simp only [φ, map_mul, map_inv, supported_localEmbedding w _ w' hw', hsup z hz w' hw', inv_one, mul_one]
  have hex : ∀ u ∈ LevelSubgroup D 0 cc, ∃ p ∈ T ×ˢ Y, (Φ p)⁻¹ * u ∈ LevelSubgroup D n cc ∧
      ∀ q ∈ T ×ˢ Y, (Φ q)⁻¹ * u ∈ LevelSubgroup D n cc → q = p := fun u hu => by
    let a : G (LocalCorrespondence.lf w.1) D.N ⧸ J := QuotientGroup.mk (h u)
    have haK : a.out ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w.1).v D.N := by
      have := (RamanujanSelberg.KO (LocalCorrespondence.lf w.1).v D.N).mul_mem (localComponent_mem_maximalCompact hcc w hu) (parahoricSubgroup_le _ (out_mem J (h u)))
      rwa [mul_inv_cancel_left] at this
    set u1 := (transportedLocalEmbedding₂ D w.1 a.out)⁻¹ * u with hu1
    have hu1m : u1 ∈ LevelSubgroup D 0 cc := (LevelSubgroup D 0 cc).mul_mem ((LevelSubgroup D 0 cc).inv_mem (localEmbedding_mem_levelSubgroup_zero hcc w haK)) hu
    have hu1J : h u1 ∈ J := by
      rw [hu1, hmul, ← map_inv, hjw]
      have := J.inv_mem (out_mem J (h u))
      rwa [_root_.mul_inv_rev, inv_inv] at this
    obtain ⟨y, ⟨hy, hyu⟩, huniq⟩ := hY0.2 u1 hu1m
    have hyJ : h y ∈ J := by
      have e1 : h y = h u1 * (h (y⁻¹ * u1))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, ← hmul, mul_inv_cancel_left]
      rw [e1]; exact J.mul_mem hu1J (J.inv_mem (hn _ hyu))
    refine ⟨(a, φ y), Finset.mem_product.2 ⟨(finite_parahoric_cosets_maximalCompact w).mem_toFinset.2 haK,
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hy, hyJ⟩)⟩, ?_, ?_⟩
    · have e : (Φ (a, φ y))⁻¹ * u = (y⁻¹ * φ y)⁻¹ * (y⁻¹ * u1) := by simp only [Φ, hu1]; group
      rw [e]; exact (LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem (hrel y hyJ)) hyu
    · rintro ⟨a', y'⟩ hq hqu
      obtain ⟨ha', hy'⟩ := Finset.mem_product.1 hq
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 hy'
      obtain ⟨hz, hzJ⟩ := Finset.mem_filter.1 hz
      subst hzy
      have ea : a' = a := by
        have hm := hn _ hqu
        have hz1 : h (φ z) = 1 := by simp only [h, hφ1 z, map_one]
        simp only [Φ, _root_.mul_inv_rev, hmul, ← map_inv, hjw] at hm
        have hzi : h ((φ z)⁻¹) = 1 := by simp only [h, map_inv, hφ1 z, inv_one, map_one]
        rw [hzi, one_mul] at hm
        conv_lhs => rw [← QuotientGroup.out_eq' a']
        exact QuotientGroup.eq.2 hm
      subst ea
      have e : z⁻¹ * u1 = (z⁻¹ * φ z) * ((Φ (a, φ z))⁻¹ * u) := by simp only [Φ, hu1]; group
      have := huniq z ⟨hz, by rw [e]; exact (LevelSubgroup D n cc).mul_mem (hrel z hzJ) hqu⟩
      rw [this]
  have hK0 : ∀ p ∈ T ×ˢ Y, Φ p ∈ LevelSubgroup D 0 cc := fun p hp => by
    obtain ⟨ha, hy⟩ := Finset.mem_product.1 hp
    exact (LevelSubgroup D 0 cc).mul_mem (localEmbedding_mem_levelSubgroup_zero hcc w (hT _ ha)) (hY0m _ hy).1
  have hinj : Set.InjOn Φ (T ×ˢ Y : Finset _) := fun p hp q hq e => by
    obtain ⟨r, -, -, hr⟩ := hex (Φ p) (hK0 p hp)
    rw [hr p hp (by rw [inv_mul_cancel]; exact (LevelSubgroup D n cc).one_mem),
      hr q hq (by rw [← e, inv_mul_cancel]; exact (LevelSubgroup D n cc).one_mem)]
  refine ⟨Y, hYc, fun F g => ?_⟩
  rw [hψ ((T ×ˢ Y).image Φ) (fun x hx => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx; exact hK0 p hp)
    (fun u hu => by
      obtain ⟨p, hp, hpu, hu'⟩ := hex u hu
      refine ⟨Φ p, ⟨Finset.mem_image_of_mem _ hp, hpu⟩, fun x hx => ?_⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx.1
      rw [hu' q hq hx.2])]
  rw [Finset.sum_image hinj, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  unfold actF
  rw [finsum_eq_sum_of_support_subset _ (s := T) fun a ha => ?_]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have hs : IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) (Φ (a, y)) := fun w' hw' => by
      simp only [Φ, map_mul, supported_localEmbedding w _ w' hw', (hY0m y hy).2 w' hw', mul_one]
    rw [positiveMonoidAction_eq_self_of_supG H0 hs]
    unfold maximalCompactIndicator₂
    rw [if_pos (hT a ha), one_smul]
    simp only [Φ]
    show F.1 (g * (transportedLocalEmbedding₂ D w.1 a.out * y)) = F.1 (g * y * transportedLocalEmbedding₂ D w.1 a.out)
    rw [(hYc y hy a.out).eq, mul_assoc]
  · refine Finset.mem_coe.2 ((finite_parahoric_cosets_maximalCompact w).mem_toFinset.2 ?_)
    by_contra hne
    exact ha (by simp only [maximalCompactIndicator₂]; split_ifs with hk; exacts [(hne hk).elim, zero_smul _ _])

theorem localHeckeAction_comp_trace_comm (hψ : IsResCorOperator D c W0 n (bI D c n 𝔞) cc ψ) {f : G (LocalCorrespondence.lf w.1) D.N → Rb D c n 𝔞}
    (hf : BiInv (J1g (B.b + 1)) (J1g (B.b + 1)) f) (hfin : HasFiniteCosetSupport (J1g (B.b + 1)) f)
    (hc : conv (J1g (B.b + 1)) f (maximalCompactIndicator₂ _ D.N _) = conv (J1g (B.b + 1)) (maximalCompactIndicator₂ _ D.N _) f) :
    act (locR hcc H0 Hn w) f ≫ ψ = ψ ≫ act (locR hcc H0 Hn w) f := by
  obtain ⟨Y, hYc, hY⟩ := trace_eq_sum_localHeckeAction hcc H0 Hn w ψ hψ
  let L := locR hcc H0 Hn w
  have ho : BiInv (J1g (B.b + 1)) (J1g (B.b + 1)) (maximalCompactIndicator₂ (LocalCorrespondence.lf w.1) D.N (Rb D c n 𝔞)) := biInvariant_maximalCompactIndicator (parahoricSubgroup_le _) (parahoricSubgroup_le _)
  have hof : HasFiniteCosetSupport (J1g (B.b + 1)) (maximalCompactIndicator₂ (LocalCorrespondence.lf w.1) D.N (Rb D c n 𝔞)) := finiteSupport_maximalCompactIndicator (isOpen_parahoricSubgroup _)
  refine morph_ext fun F g => ?_
  show (ArtinGalois.Fam.Rep.fn D ψ (ArtinGalois.Fam.Rep.fn D (act L f) F)).1 g = (ArtinGalois.Fam.Rep.fn D (act L f) (ArtinGalois.Fam.Rep.fn D ψ F)).1 g
  rw [hY, act_val L hf hfin]
  have e1 : ∀ y, actF L (maximalCompactIndicator₂ _ D.N _) (ArtinGalois.Fam.Rep.fn D (act L f) F).1 (g * y) =
      (ArtinGalois.Fam.Rep.fn D (act L f ≫ act L (maximalCompactIndicator₂ _ D.N _)) F).1 (g * y) := fun y => (act_val L ho hof _ _).symm
  refine (Finset.sum_congr rfl fun y _ => e1 y).trans ?_
  rw [act_conv L ho hof hf hfin, ← hc, ← act_conv L hf hfin ho hof]
  unfold actF
  rw [finsum_congr fun a => by rw [hY, Finset.smul_sum]]
  rw [finsum_sum_comm _ _ fun y _ => by
    refine hfin.subset fun a ha h0 => ha ?_
    simp [h0]]
  refine Finset.sum_congr rfl fun y hy => ?_
  refine (act_val L hf hfin _ (g * y)).trans (finsum_congr fun a => ?_)
  show f a.out • (ArtinGalois.Fam.Rep.fn D (act L (maximalCompactIndicator₂ _ D.N _)) F).1 (g * y * L.jw a.out) = _
  rw [act_val L ho hof, mul_assoc g y, mul_assoc g (L.jw a.out)]
  exact congrArg (fun z => f a.out • actF L (maximalCompactIndicator₂ _ D.N _) F.1 (g * z)) (hYc y hy a.out).eq.symm

end ups
end ArtinGaloisProofs.TraceMapHeckeCommute
