import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part16

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.M Multiplicative Finset
open AbsoluteGrothendieck.L0 (Qb)
theorem l3_of (lu : CurveTowers.T.K.SmoothLayersFormModPower) (_w2 : W.W2) (_w3 : W.W3) (w5 : W.W5) (_sw : W.BestShiftCoordinate) (_pe : W.EllipticPeriodsLemma) (_sd : W.SizesBecomeSmall) (_sp : W.OneStepIsFrobenius) (l1 : W.L1) (uc : N.ConstantsAndShiftsAreRoots) (l2 : U.M.L2) : U.M.L3 := by
  intro p hp Ω _ _ _ v p2 na hv Y T t t' e ζ α L ι ab ok z hα k
  obtain ⟨C, F⟩ := exists_limitFieldProperties_of l1 uc l2 p Ω v p2 na hv Y T t t' e ζ α L ι ab ok z hα
  obtain ⟨G, l2⟩ := l2 p Ω v p2 na hv Y T t t' e ζ α L ι ab ok z hα
  replace G := G ι hα
  obtain ⟨nw, hw⟩ := isNonarchimedean_comp_and_apply_algebraMap na hv ι
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have sp : ∀ (j : T.KK →ₐ[Qb p] Ω) x, v (j x) ≤ 3 / 2 → j (p * x) ∈ l3S p na := fun j x h => mem_of_abs_mul_le_three_halves na p2 (by
    rwa [map_mul, map_mul, show v (j p) = _ from l3_wp (isNonarchimedean_comp_and_apply_algebraMap na hv j).2, mul_comm, mul_inv_cancel_left₀ p0])
  have zs : ∀ j, U.M.IsGenericPointOfLimitCurve t t' e α L j 0 → ∀ᶠ a in L.F, ∀ x ∈ towerFieldAddSubgroup t t' e α a k, j a x ∈ l3S p na := fun j o => by
    obtain ⟨-, B, h⟩ := l2 j k o
    filter_upwards [h, l3_ev (L := L) B] with a h b
    refine (AddSubgroup.closure_le ((l3S p na).comap (j a).toRingHom.toAddMonoidHom)).2 ?_
    rintro _ ⟨V, m, rfl⟩
    refine sp _ _ ?_
    by_cases q : PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) e.O V
    · simp only [fs, El.φ, l3c, if_pos q, smul_zero, map_zero, sub_zero]; norm_num
    · obtain ⟨c, u, w⟩ := h.2 V m
      rw [l3c, if_neg q, ← w.resolve_left q]
      exact b _ u
  have nl : ∀ f b, (∀ᶠ a in L.F, f a ∈ towerFieldAuxAddSubgroup t t' e α a k) → IsTowerLimit L (fun _ => ι) f b → FamilyLimitCondition t t' e α L f b := fun f b h o => by
    obtain ⟨c, hc⟩ := Filter.skolem.1 (h.mono fun a => exists_sub_algebraMap_mem_towerFieldAddSubgroup)
    have n : ∀ j, U.M.IsGenericPointOfLimitCurve t t' e α L j 0 → IsTowerLimit L j (f - fun a => algebraMap _ _ (c a)) 0 := fun j g => l3_null na p2 ((hc.and (zs j g)).mono fun a q => q.2 _ q.1)
    have q : L.Lc c b := isTowerLimit_algebraMap_iff.1 (by simpa only [sub_sub_cancel, sub_zero] using o.sub (n _ G))
    exact ⟨⟨c, q⟩, fun j g => by simpa only [sub_add_cancel, zero_add] using (n j g).add (isTowerLimit_algebraMap_iff.2 q)⟩
  have un : ∀ (τ : Y.Q →* Multiplicative ℤ_[p]) m (y : ℕ → T.KK) a, t.ker ⊓ t'.ker ≤ τ.ker → (∀ d ∈ TowerLevelSubgroup t t' a k, (p : ℤ_[p]) ^ m ∣ (τ d).toAdd) → Km T ζ (τ.comp (⊤ : Subgroup _).subtype) (m + 1) (y a) →
      lf e α y a ∈ towerFieldAuxAddSubgroup t t' e α a k := fun τ m y a u w h => by
    obtain ⟨_, -, -, o⟩ := logDeriv_sub_sum_mem_towerFieldAuxAddSubgroup (α := α) w5 z ab ok (I := Fin 0) Fin.elim0 (by simp) (by simp) h.1 (tower_mem_fixedField_iff₂.2 fun d o => action_pow_eq_of_dvd z h (w d o)) fun V m => .inl fun d o => l3_k1 z h (u (l3_st ab m o))
    simpa only [lf, univ_eq_empty, sum_empty, sub_zero] using o
  have P1 : ∀ y : ℕ → T.KK, (∀ a, Km T ζ (t.comp (⊤ : Subgroup _).subtype) (a + 1) (y a)) → FamilyLimitCondition t t' e α L (lf e α y) 1 ∧ ∀ j, U.M.IsGenericPointOfLimitCurve t t' e α L j 0 → ∀ᶠ a in L.F, j a (lf e α y a - 1) ∈ l3S p na := fun y h => by
    obtain ⟨M, hM⟩ := l3_t1 hw z hα lu nw
    have b := l3_big (L := L) na p2 (g := fun a => ι (lf e α y a - 1)) fun a => hM a _ (h a)
    have u := fun a => un t a y a inf_le_left (fun d o => (mem_lv_iff_pow_dvd.1 o).1) (h a)
    refine ⟨nl _ _ (.of_forall u) (.of (by simpa only [zero_add] using (l3_null na p2 b).add LimitField₂.hasLimitInField_one)), fun j g => ?_⟩
    filter_upwards [b, zs j g, zs _ G] with a b c d
    obtain ⟨x, o⟩ := exists_sub_algebraMap_mem_towerFieldAddSubgroup (u a)
    convert add_mem (c _ o) (sub_mem b (d _ o)) using 1
    simp
  have P2 : ∀ y : ℕ → T.KK, (∀ a, Km T ζ (t'.comp (⊤ : Subgroup _).subtype) (k + 1) (y a)) → FamilyLimitCondition t t' e α L (lf e α y) 0 := fun y h => by
    obtain ⟨M, hM⟩ := l3_t2 (τ := t') (k := k) hw z hα
    exact nl _ _ (.of_forall fun a => un t' k y a inf_le_right (fun d o => (mem_lv_iff_pow_dvd.1 o).2) (h a)) (l3_null na p2 (l3_big na p2 fun a => hM a _ (h a)))
  refine fun y => ⟨P1 y, P2 y, fun n V ap lg => ?_⟩
  obtain ⟨⟨-, sm⟩, B, hB⟩ := l2 _ k G
  replace hB : ∀ᶠ a in L.F, ∀ x ≠ 0, ∀ n : ℕ, x ^ n ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a k) → v (ι ((α a)⁻¹ • (n * e.D x / x))) ^ p ^ a ≤ B := (sm.and hB).mono fun a ⟨⟨s, u⟩, w, _⟩ x x0 n m =>
    le_trans (pow_le_pow_left₀ (v.nonneg _) ((absoluteValue_inv_smul_eq_div_norm hw _ _).trans_le (div_le_div_of_nonneg_right (abv_natCast_mul_logDeriv_le u x0 m) (norm_nonneg _))) _) (w s u)
  obtain ⟨b, hb, -⟩ := LimitField₂.exists_hasLimitInField_norm_le (L := L) (a := fun a => ι (lf e α y a)) ((lg.and hB).mono fun a o => o.2 _ o.1.1 _ o.1.2.1)
  replace hb : IsTowerLimit L (fun _ => ι) (lf e α y) b := hb
  have ev : ∀ᶠ a in L.F, ∃ m : Fin n → Fin p, lf e α y a - ∑ i, (m i : ℤ) • fs t t' e α k (V i) a ∈ towerFieldAuxAddSubgroup t t' e α a k ∧ ((p : ℤ) ∣ ∑ i, (m i : ℤ) ↔ IsUnramifiedAtPlace T (y a) e.O) ∧ ∀ i, (p : ℤ) ∣ m i ↔ IsUnramifiedAtPlace T (y a) (V i) := by
    filter_upwards [lg, (eventually_all.2 fun i => (ap i).1.2.2).filter_mono L.le, (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun q : PLift (j ≠ i) => ((ap i).2 j q.1).2.2).filter_mono L.le] with a g n1 n2
    obtain ⟨m, m1, m2, m3⟩ := logDeriv_sub_sum_mem_towerFieldAuxAddSubgroup (α := α) w5 z ab ok (fun o : Option (Fin n) => o.elim e.O V) (by rintro (_ | i); exacts [ok.1, (ap i).1.2.1]) (by
      rintro (_ | i) (_ | j) c
      exacts [rfl, (n1 j c).elim, (n1 i (l3_cs c)).elim, congrArg _ (by_contra fun q => n2 i j ⟨Ne.symm q⟩ c)]) g.1 g.2.1 fun W w => (g.2.2 W w).imp_right (by
        rintro ⟨_, rfl | ⟨i, rfl⟩, c⟩
        exacts [⟨none, c⟩, ⟨some i, c⟩])
    choose r r1 r2 using fun i => Int.existsUnique_equiv_nat (m (some i)) (Nat.cast_pos.2 hp.out.pos)
    replace r2 := fun i => (r2 i).dvd
    rw [Fintype.sum_option] at m1 m3
    refine ⟨fun i => ⟨r i, by exact_mod_cast r1 i⟩, ?_, Iff.trans ?_ (m2 none), fun i => (dvd_iff_dvd_of_dvd_sub (r2 i)).symm.trans (m2 (some i))⟩
    · convert add_mem m3 (sum_mem (t := univ) fun i _ => l3_y (ap i).1.2.1 (r2 i)) using 1
      simp only [lf, Option.elim, sub_smul, sum_sub_distrib, show fs t t' e α k e.O a = 0 by rw [fs, El.φ, if_pos ⟨1, one_mem _, w2_m1⟩, smul_zero], smul_zero]
      abel
    · have := dvd_sub m1 (dvd_sum (s := univ) fun i _ => r2 i)
      rw [sum_sub_distrib, add_sub_assoc, sub_sub_cancel] at this
      exact ⟨fun o => (dvd_add_left o).1 this, fun o => (dvd_add_right o).1 this⟩
  obtain ⟨m, hm⟩ := Ultrafilter.eventually_exists_iff.1 ev
  refine ⟨fun i => m i, _, nl _ _ (hm.mono fun a o => by simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply] using o.1) (hb.sub (isTowerLimit_sum univ fun i _ => (F.fs G (ap i).1).zsmul (m i))), hm.mono fun a o => o.2, fun m0 => ?_⟩
  rw [sum_eq_zero fun i _ => by rw [(CharP.intCast_eq_zero_iff L.K p _).2 (m0 i), zero_mul], sub_zero]
  obtain ⟨⟨s, hs⟩, -⟩ := hα
  have ex := fun (τ : Y.Q →* Multiplicative ℤ_[p]) (c : Continuous τ) m => ((lu p Y T _ e.D ζ ⊤ s nw hw z hs).2.2.2 (τ.comp (⊤ : Subgroup _).subtype) (m + 1) (c.comp continuous_subtype_val)).1
  choose x hx using ex t ab.2.1
  obtain ⟨x', hx'⟩ := ex t' ab.2.2.1 k
  have ev : ∀ᶠ a in L.F, ∃ j : Fin p × Fin p, y a / (x a ^ j.1.1 * x' ^ j.2.1) ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a k) := by
    filter_upwards [lg, hm] with a g o
    have u := action_eq_self_of_unramified_everywhere ab fun W w => (g.2.2 W w).elim id (by
      rintro ⟨_, rfl | ⟨i, rfl⟩, c⟩
      exacts [unramified_of_conjugatePlaces z g.1 g.2.1 c (o.2.1.1 (dvd_sum fun i _ => m0 i)), unramified_of_conjugatePlaces z g.1 g.2.1 c ((o.2.2 i).1 (m0 i))])
    obtain ⟨ε, e0⟩ := ab.2.2.2.1 (ofAdd ((p : ℤ_[p]) ^ a), 1)
    obtain ⟨σ, s0⟩ := ab.2.2.2.1 (1, ofAdd ((p : ℤ_[p]) ^ k))
    obtain ⟨e1 : t ε = ofAdd _, e2 : t' ε = 1⟩ := Prod.ext_iff.1 e0
    obtain ⟨s1 : t σ = 1, s2 : t' σ = ofAdd _⟩ := Prod.ext_iff.1 s0
    obtain ⟨i, i1, i2⟩ := exists_action_eq_rootOfUnity_pow_smul z g.1 (tower_mem_fixedField_iff₂.1 g.2.1 ε (mem_lv_iff_pow_dvd.2 (by simp [e1, e2])))
    obtain ⟨j, j1, j2⟩ := exists_action_eq_rootOfUnity_pow_smul z g.1 (tower_mem_fixedField_iff₂.1 g.2.1 σ (mem_lv_iff_pow_dvd.2 (by simp [s1, s2])))
    have z0 : algebraMap (Qb p) T.KK (ζ 1) ≠ 0 := by simpa using (z 1).1.ne_zero (pow_ne_zero _ hp.out.ne_zero)
    refine ⟨(⟨i, i1⟩, ⟨j, j1⟩), l3_fix z ab.2.2.2.1 (div_ne_zero g.1 (mul_ne_zero (pow_ne_zero _ (hx a).1) (pow_ne_zero _ hx'.1))) ?_ (fun d m => ?_) e1 e2 s1 s2 ?_ ?_⟩
    · rw [div_pow, mul_pow, pow_right_comm, pow_right_comm x']
      exact div_mem g.2.1 (mul_mem (pow_mem (tower_mem_fixedField_iff₂.2 fun d o => action_pow_eq_of_dvd z (hx a) (mem_lv_iff_pow_dvd.1 o).1) _) (pow_mem (tower_mem_fixedField_iff₂.2 fun d o => action_pow_eq_of_dvd z hx' (mem_lv_iff_pow_dvd.1 o).2) _))
    · rw [map_div₀, map_mul, map_pow, map_pow, u d m, l3_k1 z (hx a) m.1, l3_k1 z hx' m.2]
    · rw [map_div₀, map_mul, map_pow, map_pow, i2, action_eq_rootOfUnity_pow_smul_of_dvd z (hx a) (n := 1) (by simp [e1]), l3_k1 z hx' e2]
      simp only [Algebra.smul_def, map_pow, pow_one, mul_pow, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ z0)]
    · rw [map_div₀, map_mul, map_pow, map_pow, j2, action_eq_rootOfUnity_pow_smul_of_dvd z hx' (n := 1) (by simp [s2]), l3_k1 z (hx a) s1]
      simp only [Algebra.smul_def, map_pow, pow_one, mul_pow, mul_left_comm (x a ^ i), mul_div_mul_left _ _ (pow_ne_zero _ z0)]
  obtain ⟨⟨i, j⟩, hj⟩ := Ultrafilter.eventually_exists_iff.1 ev
  have bi : b = ((i : ℕ) : ℤ) := by
    have o := (hb.sub (((P1 x hx).1.2 _ G).zsmul (i : ℕ))).sub (((P2 (fun _ => x') fun _ => hx').2 _ G).zsmul (j : ℕ))
    rw [mul_one, mul_zero, sub_zero] at o
    refine sub_eq_zero.1 (o.uq (l3_null na p2 ?_))
    filter_upwards [lg, hj, hB, l3_ev (L := L) B] with a g h u w
    have x1 := (hx a).1
    have x2 := hx'.1
    have y0 := g.1
    convert sp ι _ (w _ (u _ (div_ne_zero g.1 (mul_ne_zero (pow_ne_zero _ x1) (pow_ne_zero _ x2))) 1 (by rwa [pow_one]))) using 2
    simp only [lf, Pi.sub_apply, Pi.mul_apply, Pi.natCast_apply, Derivation.leibniz_div, Derivation.leibniz, (div_eq_iff (pow_ne_zero _ x1)).1 (logDeriv_pow_eq_mul e.D x1 i), (div_eq_iff (pow_ne_zero _ x2)).1 (logDeriv_pow_eq_mul e.D x2 j),
      smul_eq_mul, zsmul_eq_mul, Algebra.smul_def (α a)⁻¹, Int.cast_natCast, Nat.cast_one]
    field_simp
    ring
  refine ⟨_, bi, fun b0 => hj.mono fun a h d m o => ?_⟩
  have i0 : (i : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ((CharP.intCast_eq_zero_iff L.K p _).1 (bi.symm.trans b0))) i.2
  have := tower_mem_fixedField_iff₂.1 h d m
  rwa [i0, pow_zero, one_mul, map_div₀, map_pow, l3_k1 z hx' o, div_left_inj' (pow_ne_zero _ hx'.1)] at this
end ProPGrothendieck.CurveTowers.U
