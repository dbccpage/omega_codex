import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.RamificationAtCusps.GeneratorPowers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.ProPGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Places


namespace AbsoluteGrothendieck.CrossedProductTowers.LA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.GA

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {T : Pre0AtEveryPrime A}

theorem lb_inv_atEveryPrime {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d⁻¹ (T.a d z) = z := by
  rw [← towerAction_mul₂_atEveryPrime T (inv_mem hd) hd, inv_mul_cancel, towerAction_one₃_atEveryPrime]

theorem lb_inv2_atEveryPrime {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d (T.a d⁻¹ z) = z := by
  rw [← towerAction_mul₂_atEveryPrime T hd (inv_mem hd), mul_inv_cancel, towerAction_one₃_atEveryPrime]

theorem lb_ex_atEveryPrime {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) : ∃ O', T.MapsPlaceTo₃ d O O' := by
  have hm : ∀ z, z ∈ O.1.comap (towerRingEquivAtEveryPrime T (inv_mem hd)).toRingHom ↔ T.a d⁻¹ z ∈ O.1 := fun z => by
    rw [← towerRingEquiv_apply_atEveryPrime T (inv_mem hd)]; rfl
  refine ⟨⟨O.1.comap (towerRingEquivAtEveryPrime T (inv_mem hd)).toRingHom, fun c => ?_, fun h => O.2.2 (eq_top_iff.2 fun z _ => ?_)⟩,
    hd, fun z => ?_⟩
  · rw [hm, towerAction_algebraMap_const₂_atEveryPrime T (inv_mem hd)]; exact O.2.1 c
  · rw [← lb_inv_atEveryPrime hd z, ← hm, h]; exact ValuationSubring.mem_top _
  · rw [hm, lb_inv_atEveryPrime hd]
variable {O O' O'' : Place (Qb p) T.KK} {d d' : X.F}

theorem lb_mv_inv_atEveryPrime (h : T.MapsPlaceTo₃ d O O') : T.MapsPlaceTo₃ d⁻¹ O' O := ⟨inv_mem h.1, fun z => by rw [h.2, lb_inv2_atEveryPrime h.1]⟩

theorem lb_mv_mul_atEveryPrime (h : T.MapsPlaceTo₃ d O O') (h' : T.MapsPlaceTo₃ d' O' O'') : T.MapsPlaceTo₃ (d' * d) O O'' :=
  ⟨mul_mem h'.1 h.1, fun z => by rw [h.2, h'.2, towerAction_mul₂_atEveryPrime T h'.1 h.1]⟩

theorem lb_mv_one_atEveryPrime (O : Place (Qb p) T.KK) : T.MapsPlaceTo₃ 1 O O := ⟨one_mem _, fun z => by rw [towerAction_one₃_atEveryPrime]⟩

theorem lb_comap_atEveryPrime (h : T.MapsPlaceTo₃ d O O') : O'.1.comap (towerRingEquivAtEveryPrime T h.1).toRingHom = O.1 :=
  SetLike.ext fun z => by rw [h.2, ← towerRingEquiv_apply_atEveryPrime T h.1]; rfl

theorem lb_lt_atEveryPrime (h : T.MapsPlaceTo₃ d O O') (z : T.KK) : O.1.valuation z < 1 ↔ O'.1.valuation (T.a d z) < 1 := by
  rw [← lb_comap_atEveryPrime h, comap_valuation_lt_one_iff₆, ← towerRingEquiv_apply_atEveryPrime T h.1]; rfl

theorem lb_le_atEveryPrime (h : T.MapsPlaceTo₃ d O O') (z : T.KK) {t : T.KK} (ht : t ≠ 0) :
    O.1.valuation z ≤ O.1.valuation t ↔ O'.1.valuation (T.a d z) ≤ O'.1.valuation (T.a d t) := by
  rw [← lb_comap_atEveryPrime h, comap_valuation_le_iff₅ _ _ ht, ← towerRingEquiv_apply_atEveryPrime T h.1, ← towerRingEquiv_apply_atEveryPrime T h.1]; rfl

theorem lb_gen_atEveryPrime {V : Subgroup X.F} {ν : X.F} (h : T.MapsPlaceTo₃ d O O') (hd : d ∈ V) (hν : T.Gen V O ν) :
    T.Gen V O' (d * ν * d⁻¹) := by
  have hνD : ν ∈ T.D := ((hν.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))).2.1
  refine ⟨fun g => ?_, fun t s k ht hs => ?_⟩
  · rw [AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.mem_cyc_conj_iff_conj_mem, hν.1]
    refine ⟨fun h1 => ⟨?_, ?_⟩, fun h1 => ⟨mul_mem (mul_mem (inv_mem hd) h1.1) hd, ?_⟩⟩
    · simpa [mul_assoc] using mul_mem (mul_mem hd h1.1) (inv_mem hd)
    · simpa [mul_assoc] using lb_mv_mul_atEveryPrime (lb_mv_mul_atEveryPrime (lb_mv_inv_atEveryPrime h) h1.2) h
    · simpa [mul_assoc] using lb_mv_mul_atEveryPrime (lb_mv_mul_atEveryPrime h h1.2) (lb_mv_inv_atEveryPrime h)
  · have hfix : ∀ z ∈ T.M V, T.a d z = z := fun z hz => hz d ⟨h.1, hd⟩
    have ht' : T.Par V O t := ⟨ht.1, ht.2.1, by rw [lb_lt_atEveryPrime h, hfix t ht.1]; exact ht.2.2.1, fun z hz h1 => by
      rw [lb_lt_atEveryPrime h, hfix z hz] at h1
      rw [lb_le_atEveryPrime h _ ht.2.1, hfix z hz, hfix t ht.1]
      exact ht.2.2.2 z hz h1⟩
    have hs0 : s ^ p ^ k ≠ 0 := fun h0 => by
      rw [← map_pow, h0, map_zero] at hs
      exact ht.2.1 ((Valuation.zero_iff _).1 hs.symm)
    have hp : T.a d (T.a d⁻¹ s ^ p ^ k) = s ^ p ^ k := by
      rw [← towerRingEquiv_apply_atEveryPrime T h.1, map_pow, towerRingEquiv_apply_atEveryPrime, lb_inv2_atEveryPrime h.1]
    have h0 : T.a d⁻¹ s ^ p ^ k ≠ 0 := fun h0 => hs0 (by rw [← hp, h0, ← towerRingEquiv_apply_atEveryPrime T h.1, map_zero])
    have h1 := hν.2 t (T.a d⁻¹ s) k ht' (by
      rw [← map_pow] at hs ⊢
      refine le_antisymm ?_ ?_
      · rw [lb_le_atEveryPrime h _ ht.2.1, hp, hfix t ht.1, hs]
      · rw [lb_le_atEveryPrime h _ h0, hp, hfix t ht.1, hs])
    rw [lb_lt_atEveryPrime h, ← towerRingEquiv_apply_atEveryPrime T h.1, map_sub, map_div₀, towerRingEquiv_apply_atEveryPrime, towerRingEquiv_apply_atEveryPrime, towerRingEquiv_apply_atEveryPrime, lb_inv2_atEveryPrime h.1,
      towerAction_algebraMap_const₂_atEveryPrime T h.1] at h1
    rwa [towerAction_mul₂_atEveryPrime T (mul_mem h.1 hνD) (inv_mem h.1), towerAction_mul₂_atEveryPrime T h.1 hνD]

theorem lb_normal_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F))
    [V'.Normal] : IsGalois (T.M V) (fixedIntermediateField₆AtEveryPrime T h) := by
  haveI := isGalois_fixedField_tower_atEveryPrime T V
  rw [← InfiniteGalois.normal_iff_isGalois]
  refine ⟨fun σ hσ τ => ?_⟩
  obtain ⟨a, rfl⟩ := towerGaloisHom_surjective_atEveryPrime T V hV σ
  obtain ⟨b, rfl⟩ := towerGaloisHom_surjective_atEveryPrime T V hV τ
  rw [← map_inv, ← map_mul, ← map_mul, towerGaloisHom_mem_fixingSubgroup_iff_atEveryPrime T h hV']
  exact Subgroup.Normal.conj_mem inferInstance _ ((towerGaloisHom_mem_fixingSubgroup_iff_atEveryPrime T h hV' a).1 hσ) _

theorem lb_pow_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F))
    [V'.Normal] {e : Multiplicative ℤ_[p] →* X.F} (he : Continuous e)
    (hν : T.Gen V O (e (Multiplicative.ofAdd 1))) :
    T.Gen V' O (e (Multiplicative.ofAdd 1) ^ V'.relIndex (Cyc (e (Multiplicative.ofAdd 1)))) := by
  have hp : p.Prime := Fact.out
  haveI := isGalois_fixedField_tower_atEveryPrime T V
  haveI := lb_normal_atEveryPrime (T := T) h hV hV'
  haveI := finiteDimensional_ratFunc_fixedField₃_atEveryPrime T hV
  haveI : Finite (X.F ⧸ V') := V'.quotient_finite_of_isOpen hV'
  haveI : V'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : FiniteDimensional (T.M V) (fixedIntermediateField₆AtEveryPrime T h) := Module.finite_of_finrank_pos (by
    rw [finrank_fixedIntermediateField_eq_relIndex₃_atEveryPrime T h hV hV']; exact Nat.pos_of_ne_zero (relIndex_inf_ne_zero_of_isOpen₃_atEveryPrime T h hV'))
  obtain ⟨k, k1, k2, k3⟩ := exists_procyclic_pow_eq_inf_open he (V := V')
  set ν := e (Multiplicative.ofAdd 1) with hνe
  obtain ⟨t, ht, ht'⟩ := exists_isUnif_fixedFieldPlace_and_par_atEveryPrime T V hV O
  obtain ⟨s, r, s1, s2, s3, s4, s5, s6, -, -, s9, -⟩ := stabiliser_action_finite_level (fixedFieldPlace_val_atEveryPrime T V O).symm ht (fixedIntermediateField₆AtEveryPrime T h)
  obtain ⟨j, rfl⟩ : ∃ j, r = p ^ j := by
    obtain ⟨n, hn⟩ := ga_proPGroup_atEveryPrime (X := X) V' hV' inferInstance
    rw [finrank_fixedIntermediateField_eq_relIndex₃_atEveryPrime T h hV hV', inf_comm T.D V', ← Subgroup.inf_relIndex_right, inf_assoc, ← inf_assoc T.D, inf_idem,
      Subgroup.inf_relIndex_right] at s4
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (s4.trans (hn ▸ V'.relIndex_dvd_index_of_normal _))
    exact ⟨j, hj⟩
  have hν1 := (hν.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
  let ν0 : ↥(T.D ⊓ V) := ⟨ν, hν1.2.1, hν1.1⟩
  have hst : stabilisesValuationRing O.1 (towerGaloisHomAtEveryPrime T V ν0) := fun z => by rw [towerGaloisHom_apply_atEveryPrime]; exact hν1.2.2 z
  have hact : ∀ (s' : T.KK) (m : ℕ), O.1.valuation s' ^ p ^ m = O.1.valuation (t : T.KK) → ∀ n : ℕ,
      actsByConstant O.1 (towerGaloisHomAtEveryPrime T V (ν0 ^ n)) s' (algClosureRootOfUnity p m ^ n) := fun s' m h1 n => by
    have h0 : s' ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)] at h1
      exact ht'.2.1 ((Valuation.zero_iff _).1 h1.symm)
    rw [map_pow]
    refine acts_npow O.2.1 hst h0 ?_ n
    unfold actsByConstant congruentToConstant
    rw [towerGaloisHom_apply_atEveryPrime]
    exact hν.2 t s' m ht' h1
  have hkj : k = j := by
    have h1 := hact s j s5.symm
    have h2 : ν ^ p ^ j ∈ V' := by
      refine (towerGaloisHom_mem_fixingSubgroup_iff_atEveryPrime T h hV' (ν0 ^ p ^ j)).1 ((IntermediateField.mem_fixingSubgroup_iff _ _).2
        (s9 _ ?_ ?_))
      · rw [map_pow]; exact (valuationRingStabiliser O.1).pow_mem hst _
      · rw [← (epsK_isPrimitiveRoot p j).pow_eq_one]; exact h1 _
    have h3 : (ν0 ^ p ^ k : ↥(T.D ⊓ V)).1 ∈ V' :=
      ((k3 _).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))).1
    have h4 := h1 (p ^ k)
    unfold actsByConstant at h4
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 ((towerGaloisHom_mem_fixingSubgroup_iff_atEveryPrime T h hV' _).2 h3) s s1, div_self s2,
      ← map_one (algebraMap (Qb p) T.KK)] at h4
    have h5 := (epsK_isPrimitiveRoot p j).dvd_of_pow_eq_one _ (eq_of_congruentToConstant_algebraMap O.2.1 h4).symm
    rw [hνe, ← padicHom_natCast, k2, Nat.cast_pow, pow_dvd_pow_iff (Nat.cast_ne_zero.2 hp.ne_zero)
      PadicInt.prime_p.not_unit] at h2
    exact le_antisymm h2 ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h5)
  subst hkj
  rw [k1]
  refine ⟨fun g => ?_, fun t' s' m h1 h2 => ?_⟩
  · rw [k3, hν.1]
    exact ⟨fun h1 => ⟨h1.1, h1.2.2⟩, fun h1 => ⟨h1.1, h h1.1, h1.2⟩⟩
  have hs1 : O.1.valuation s < 1 := by
    by_contra hn
    exact absurd ht'.2.2.1 (not_lt.2 (by
      rw [show O.1.valuation (t : T.KK) = _ from s5]; exact one_le_pow₀ (not_lt.1 hn)))
  have hs0 : 0 < O.1.valuation s := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 s2)
  have h3 : O.1.valuation t' = O.1.valuation s := by
    refine le_antisymm ?_ (h1.2.2.2 s s1 hs1)
    obtain ⟨i, hi⟩ := s6 t' h1.1 h1.2.1
    have h4 := h1.2.2.1
    rw [hi] at h4 ⊢
    have h5 := (zpow_lt_one_iff_right_of_lt_one₀ hs0 hs1).1 h4
    exact (zpow_le_zpow_right_of_le_one₀ hs0 hs1.le (show (1 : ℤ) ≤ i by omega)).trans_eq (zpow_one _)
  have h6 := hact s' (m + k) (by rw [pow_add, pow_mul, h2, h3]; exact s5.symm) (p ^ k)
  rw [compatible_roots_pow_pow p (algClosureRootOfUnity p) (epsK_succ_pow p)] at h6
  unfold actsByConstant congruentToConstant at h6
  rwa [towerGaloisHom_apply_atEveryPrime] at h6

end

end AbsoluteGrothendieck.CrossedProductTowers.LA
