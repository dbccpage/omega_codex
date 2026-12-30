import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part17

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers Polynomial Filter
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] (Y : Fr p) {w : AbsoluteValue Y.T.KK ℝ}
theorem af_map_smul (d : Y.P) (c : Qb p) (a : Y.T.KK) : Y.T.af d (c • a) = c • Y.T.af d a := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, Y.T.lin.1]
theorem exists_near_one_small_at_conjugates (nv : NormalizedValueCondition p w) (V : OpenSubgroup Y.P) : ∃ e ∈ fx (Qb p) Y.T.af V, w (e - 1) < 1 ∧ ∀ d, (∀ z ∈ fx (Qb p) Y.T.af V, w (Y.T.af d z) = w z) ∨ w (Y.T.af d e) < 1 := by
  classical
  let S : Set (AbsoluteValue (fx (Qb p) Y.T.af V) ℝ) := Set.range (translatedValueOnLayer Y (fx (Qb p) Y.T.af V) w)
  have : Finite S := (isLocallyConstant_translatedValueOnLayer Y V w).range_finite
  have hc : ∀ (i : S) (c : Qb p), i.1 (algebraMap _ _ c) = ‖c‖ := by
    rintro ⟨_, d, rfl⟩ c
    show w (Y.T.af d (algebraMap _ _ c)) = _
    rw [Y.T.lin.1, nv.2]
  have hp1 : ‖(p : Qb p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hp0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hnt : ∀ i : S, (i.1).IsNontrivial := fun i => ⟨algebraMap _ _ (p : Qb p), (_root_.map_ne_zero _).2 hp0, by rw [hc i]; exact hp1.ne⟩
  have hpw : Pairwise fun i j : S => ¬ (i.1).IsEquiv j.1 := by
    intro i j ij he
    obtain ⟨c, c0, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 he
    have e1 := congrFun e (algebraMap _ _ (p : Qb p))
    simp only [hc] at e1
    have c1 : c = 1 := (Real.rpow_right_inj (norm_pos_iff.2 hp0) hp1.ne).1 (by rw [e1, Real.rpow_one])
    exact ij (Subtype.ext (AbsoluteValue.ext fun z => by rw [← congrFun e z, c1, Real.rpow_one]))
  obtain ⟨a, ha1, ha2⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv (v := fun i : S => i.1) hnt hpw ⟨translatedValueOnLayer Y _ w 1, 1, rfl⟩
  have a1 : 1 < w a.1 := by
    have : translatedValueOnLayer Y (fx (Qb p) Y.T.af V) w 1 a = w a.1 := by rw [translatedValueOnLayer_apply, map_one]; rfl
    rw [← this]; exact ha1
  have b1 : w (1 + a.1) = w a.1 := by rw [add_comm]; exact nonarchimedean_add_eq_left_of_lt nv.1 (by rw [map_one]; exact a1)
  have n0 : 1 + a.1 ≠ 0 := fun h => by rw [h, map_zero] at b1; linarith
  refine ⟨a.1 / (1 + a.1), div_mem a.2 (add_mem (one_mem _) a.2), ?_, fun d => ?_⟩
  · rw [div_sub_one n0, show a.1 - (1 + a.1) = -1 by ring, map_div₀, w.map_neg, map_one, b1]
    exact (div_lt_one (by linarith)).2 a1
  · by_cases e : translatedValueOnLayer Y (fx (Qb p) Y.T.af V) w d = translatedValueOnLayer Y (fx (Qb p) Y.T.af V) w 1
    · refine .inl fun z hz => ?_
      have := congrArg (fun v : AbsoluteValue (fx (Qb p) Y.T.af V) ℝ => v ⟨z, hz⟩) e
      simp only [translatedValueOnLayer_apply, map_one] at this
      exact this
    · have h3 : w (Y.T.af d a.1) < 1 := ha2 ⟨_, d, rfl⟩ fun q => e (congrArg Subtype.val q)
      refine .inr ?_
      rw [map_div₀, map_div₀, map_add, map_one, nonarchimedean_add_eq_left_of_lt nv.1 (by rw [map_one]; exact h3), map_one, div_one]
      exact h3
theorem exists_pow_mul_val_action_le_one (e : Y.T.KK) (B : Finset Y.T.KK) : ∃ k : ℕ, 1 ≤ k ∧ ∀ b ∈ B, ∀ d, w (Y.T.af d e) < 1 → w (Y.T.af d e) ^ k * w (Y.T.af d b) ≤ 1 := by
  have a : ∀ r C : ℝ, 0 ≤ r → r < 1 → ∀ᶠ k : ℕ in atTop, r ^ k * C ≤ 1 := fun r C r0 r1 => by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).mul_const C
    rw [zero_mul] at this
    exact this.eventually_le_const zero_lt_one
  have b : ∀ᶠ k : ℕ in atTop, ∀ b ∈ B, ∀ q ∈ (Set.range fun d => Y.T.af d e) ×ˢ (Set.range fun d => Y.T.af d b), w q.1 < 1 → w q.1 ^ k * w q.2 ≤ 1 :=
    (eventually_all_finset B).2 fun b _ => (eventually_all_finite ((isLocallyConstant_orbit_map₃ Y.T.lin e).range_finite.prod (isLocallyConstant_orbit_map₃ Y.T.lin b).range_finite)).2 fun q _ => by
      by_cases h : w q.1 < 1
      · exact (a _ _ (w.nonneg _) h).mono fun k hk _ => hk
      · exact Eventually.of_forall fun k c => absurd c h
  obtain ⟨k, hk, k1⟩ := (b.and (eventually_ge_atTop 1)).exists
  exact ⟨k, k1, fun b hb d => hk b hb (Y.T.af d e, Y.T.af d b) ⟨⟨d, rfl⟩, ⟨d, rfl⟩⟩⟩
theorem exists_mem_val_action_mul_sub_lt_one (nv : NormalizedValueCondition p w) (O : OpenSubgroup Y.P) (g : Y.P) (h : ∀ a ∈ fx (Qb p) Y.T.af O, (∀ d, w (Y.T.af d a) ≤ 1) → w (Y.T.af g a - a) < 1)
    {ι : Type} [Fintype ι] (b : ι → Y.T.KK) (hb : ∀ i d, w (Y.T.af d (b i)) ≤ 1) : ∃ o ∈ O, ∀ i, w (Y.T.af (g * o) (b i) - b i) < 1 := by
  classical
  let A : Set (ι → Y.T.KK) := {t | (∃ o ∈ O, t = fun i => Y.T.af (g * o) (b i) - b i) ∧ ∃ i, 1 ≤ w (t i)}
  have fin : A.Finite := (Set.Finite.pi fun i => ((isLocallyConstant_orbit_map₃ Y.T.lin (b i)).comp (· - b i)).range_finite).subset (by
    rintro _ ⟨⟨o, -, rfl⟩, -⟩ i -
    exact ⟨g * o, rfl⟩)
  obtain ⟨c, c1, hc⟩ := exists_integral_combination_one_le_abs nv fin fun t m => m.2
  obtain ⟨β, hβ⟩ : ∃ β, β = ∑ i, c i • b i := ⟨_, rfl⟩
  have dβ : ∀ d, Y.T.af d β = ∑ i, c i • Y.T.af d (b i) := fun d => by rw [hβ, map_sum]; exact Finset.sum_congr rfl fun i _ => af_map_smul Y d _ _
  have wβ : ∀ d, w (Y.T.af d β) ≤ 1 := fun d => by
    rw [dβ]
    exact nonarchimedean_finset_sum_le₂ nv.1 zero_le_one fun i _ => by rw [Algebra.smul_def, map_mul, nv.2]; exact mul_le_one₀ (c1 i) (w.nonneg _) (hb i d)
  obtain ⟨Ω, hΩ, im⟩ := exists_finset_orbit_subgroup Y O.toSubgroup β
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial Y.T.KK, Q = ∏ y ∈ Ω, (X - C y) := ⟨_, rfl⟩
  have mp : ∀ d, Q.map (RingEquiv.toRingHom (Y.T.af d)) = ∏ y ∈ Ω.image (Y.T.af d), (X - C y) := fun d => hQ ▸ map_prod_X_sub_C_eq_prod_image _ Ω
  have cf : ∀ i, w (Y.T.af g (Q.coeff i) - Q.coeff i) < 1 := fun i => h _ (hQ ▸ coeff_prod_X_sub_C_mem_fx Y _ (fun d hd => im d hd) i) fun d => by
    have := congrArg (fun P : Polynomial Y.T.KK => P.coeff i) (mp d)
    simp only [coeff_map] at this
    refine (congrArg w this).trans_le (val_coeff_prod_X_sub_C_le_one nv.1 (fun y m => ?_) i)
    obtain ⟨y', m', rfl⟩ := Finset.mem_image.1 m
    obtain ⟨o, -, rfl⟩ := (hΩ _).1 m'
    rw [← RingAut.mul_apply, ← map_mul]; exact wβ _
  have w1 : w β ≤ 1 := by simpa using wβ 1
  have z : Q.eval β = 0 := by
    rw [hQ, eval_prod]; exact Finset.prod_eq_zero ((hΩ β).2 ⟨1, one_mem _, by simp⟩) (by simp)
  have lt : w ((Q.map (RingEquiv.toRingHom (Y.T.af g))).eval β) < 1 := by
    have e : (Q.map (RingEquiv.toRingHom (Y.T.af g))).eval β = ∑ i ∈ Finset.range (Q.natDegree + 1), (Y.T.af g (Q.coeff i) - Q.coeff i) * β ^ i := by
      rw [← sub_zero ((Q.map _).eval β), ← z, eval_eq_sum_range' (n := Q.natDegree + 1) (Nat.lt_succ_of_le natDegree_map_le), eval_eq_sum_range' (n := Q.natDegree + 1) (Nat.lt_succ_self _), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [coeff_map, sub_mul]; rfl
    rw [e]
    exact nonarchimedean_finset_sum_lt nv.1 zero_lt_one fun i _ => by
      rw [map_mul, map_pow]
      exact mul_lt_one_of_nonneg_of_lt_one_left (w.nonneg _) (cf i) (pow_le_one₀ (w.nonneg _) w1)
  rw [mp, eval_prod, map_prod] at lt
  obtain ⟨y, my, ly⟩ : ∃ y ∈ Ω.image (Y.T.af g), w (β - y) < 1 := by
    by_contra hn
    exact absurd lt (not_lt.2 (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun y m => by
      simp only [eval_sub, eval_X, eval_C]
      exact not_lt.1 fun q => hn ⟨y, m, q⟩))
  obtain ⟨y', m', rfl⟩ := Finset.mem_image.1 my
  obtain ⟨o, ho, rfl⟩ := (hΩ _).1 m'
  refine ⟨o, ho, fun i => not_le.1 fun q => ?_⟩
  have this : 1 ≤ w (∑ i, c i • (Y.T.af (g * o) (b i) - b i)) := hc _ ⟨⟨o, ho, rfl⟩, i, q⟩
  rw [show ∑ i, c i • (Y.T.af (g * o) (b i) - b i) = Y.T.af (g * o) β - β by
    rw [dβ, hβ, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => smul_sub _ _ _, map_mul, RingAut.mul_apply, ← w.map_neg, neg_sub] at this
  exact absurd ly (not_lt.2 this)
theorem exists_mul_mem_inertia (nv : NormalizedValueCondition p w) (O : OpenSubgroup Y.P) (g : Y.P) (h : ∀ a ∈ fx (Qb p) Y.T.af O, (∀ d, w (Y.T.af d a) ≤ 1) → w (Y.T.af g a - a) < 1) : ∃ o ∈ O, g * o ∈ Y.TowerInertiaSet w := by
  classical
  by_contra hn
  have cov : (O : Set Y.P) ⊆ ⋃ b : Y.T.KK, {o | w b ≤ 1 ∧ 1 ≤ w (Y.T.af (g * o) b - b)} := fun o ho => by
    have : ∃ b, w b ≤ 1 ∧ 1 ≤ w (Y.T.af (g * o) b - b) := by
      by_contra q
      exact hn ⟨o, ho, fun a a1 => not_le.1 fun c => q ⟨a, a1, c⟩⟩
    exact Set.mem_iUnion.2 this
  have op : ∀ b : Y.T.KK, IsOpen {o | w b ≤ 1 ∧ 1 ≤ w (Y.T.af (g * o) b - b)} := fun b =>
    ((isLocallyConstant_orbit_map₃ Y.T.lin b).comp_continuous (continuous_const_mul g)) {y | w b ≤ 1 ∧ 1 ≤ w (y - b)}
  obtain ⟨B, hB⟩ := O.isClosed.isCompact.elim_finite_subcover _ op cov
  obtain ⟨V, hV⟩ : ∃ V : OpenSubgroup Y.P, ∀ d, d ∈ V ↔ ∀ b ∈ B, Y.T.af d b = b := ⟨⟨{
    carrier := {d | ∀ b ∈ B, Y.T.af d b = b}
    mul_mem' := fun {x y} hx hy b m => (by rw [map_mul, RingAut.mul_apply, hy b m, hx b m])
    one_mem' := fun b _ => (by simp)
    inv_mem' := fun {x} hx b m => (by
      have := congrArg (Y.T.af x⁻¹) (hx b m)
      rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
      exact this.symm) }, (by
    have : {d | ∀ b ∈ B, Y.T.af d b = b} = ⋂ b ∈ B, {d | Y.T.af d b = b} := by ext; simp
    show IsOpen {d | ∀ b ∈ B, Y.T.af d b = b}
    rw [this]; exact isOpen_biInter_finset fun b _ => Y.T.lin.2 b)⟩, fun d => Iff.rfl⟩
  have BV : ∀ b ∈ B, b ∈ fx (Qb p) Y.T.af V := fun b m => (T.B.mem_fixedField_iff_forall_action Y.T.lin _ b).2 fun d hd => (hV d).1 hd b m
  obtain ⟨e, eV, e1, he⟩ := exists_near_one_small_at_conjugates Y nv V
  obtain ⟨k, k1, hk⟩ := exists_pow_mul_val_action_le_one Y (w := w) e B
  have we : w e = 1 := by
    have := nonarchimedean_add_eq_left_of_lt nv.1 (x := 1) (y := e - 1) (by rw [map_one]; exact e1)
    rwa [add_sub_cancel, map_one] at this
  have ek : w (e ^ k - 1) < 1 := by
    rw [← mul_geom_sum, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (w.nonneg _) e1 (nonarchimedean_finset_sum_le₂ nv.1 zero_le_one fun i _ => by rw [map_pow, we, one_pow])
  let b' : Option (B.filter fun b => w b ≤ 1) → Y.T.KK := fun i => i.elim (e ^ k) fun b => b.1 * e ^ k
  have bB : ∀ b : (B.filter fun b => w b ≤ 1), b.1 ∈ B ∧ w b.1 ≤ 1 := fun b => Finset.mem_filter.1 b.2
  have bV : ∀ i, b' i ∈ fx (Qb p) Y.T.af V := by
    rintro (_ | b)
    · exact pow_mem eV k
    · exact mul_mem (BV _ (bB b).1) (pow_mem eV k)
  have bw : ∀ i, w (b' i) ≤ 1 := by
    rintro (_ | b)
    · show w (e ^ k) ≤ 1
      rw [map_pow, we, one_pow]
    · show w (b.1 * e ^ k) ≤ 1
      rw [map_mul, map_pow, we, one_pow, mul_one]; exact (bB b).2
  have hb : ∀ i d, w (Y.T.af d (b' i)) ≤ 1 := fun i d => (he d).elim (fun q => (q _ (bV i)).trans_le (bw i)) fun q => by
    rcases i with _ | b
    · show w (Y.T.af d (e ^ k)) ≤ 1
      rw [map_pow, map_pow]; exact pow_le_one₀ (w.nonneg _) q.le
    · show w (Y.T.af d (b.1 * e ^ k)) ≤ 1
      rw [map_mul, map_mul, map_pow, map_pow, mul_comm]; exact hk _ (bB b).1 d q
  obtain ⟨o, ho, lo⟩ := exists_mem_val_action_mul_sub_lt_one Y nv O g h b' hb
  have kp : ∀ z ∈ fx (Qb p) Y.T.af V, w (Y.T.af (g * o) z) = w z := (he (g * o)).resolve_right fun q => by
    have l0 : w (Y.T.af (g * o) (e ^ k) - e ^ k) < 1 := lo none
    have l1 : w (Y.T.af (g * o) (e ^ k)) < 1 := by rw [map_pow, map_pow]; exact pow_lt_one₀ (w.nonneg _) q (by omega)
    have c : w (Y.T.af (g * o) (e ^ k) + -(Y.T.af (g * o) (e ^ k) - e ^ k)) < 1 := (nv.1 _ _).trans_lt (max_lt l1 (by rw [w.map_neg]; exact l0))
    rw [show Y.T.af (g * o) (e ^ k) + -(Y.T.af (g * o) (e ^ k) - e ^ k) = e ^ k by ring, map_pow, we, one_pow] at c
    exact lt_irrefl _ c
  obtain ⟨b, mb, b1, b2⟩ : ∃ b ∈ B, w b ≤ 1 ∧ 1 ≤ w (Y.T.af (g * o) b - b) := by
    obtain ⟨b, mb, q⟩ := Set.mem_iUnion₂.1 (hB ho)
    exact ⟨b, mb, q⟩
  have l1 : w (Y.T.af (g * o) (b * e ^ k) - b * e ^ k) < 1 := lo (some ⟨b, Finset.mem_filter.2 ⟨mb, b1⟩⟩)
  have l2 : w (b - b * e ^ k) < 1 := by
    rw [show b - b * e ^ k = -((e ^ k - 1) * b) by ring, w.map_neg, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (w.nonneg _) ek b1
  have l3 : w (Y.T.af (g * o) (b - b * e ^ k)) < 1 := (kp _ (sub_mem (BV b mb) (mul_mem (BV b mb) (pow_mem eV k)))).trans_lt l2
  have e3 : Y.T.af (g * o) b - b = Y.T.af (g * o) (b - b * e ^ k) + ((Y.T.af (g * o) (b * e ^ k) - b * e ^ k) + -(b - b * e ^ k)) := by rw [map_sub]; ring
  rw [e3] at b2
  exact absurd b2 (not_le.2 ((nv.1 _ _).trans_lt (max_lt l3 ((nv.1 _ _).trans_lt (max_lt l1 (by rw [w.map_neg]; exact l2))))))
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
