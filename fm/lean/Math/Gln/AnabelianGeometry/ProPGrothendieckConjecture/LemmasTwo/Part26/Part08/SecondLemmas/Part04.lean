import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem h4_ind {k : Type} [Field k] [IsAlgClosed k] (Φ : k[X] → Prop) (hC : ∀ a, Φ (C a)) (hm : ∀ z Q, Φ Q → Φ ((X - C z) * Q)) (P : k[X]) : Φ P := by
  induction h : P.natDegree generalizing P with
  | zero => rw [eq_C_of_natDegree_eq_zero h]; exact hC _
  | succ n ih =>
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hz
    have q : Q ≠ 0 := by rintro rfl; simp at h
    rw [natDegree_mul (X_sub_C_ne_zero z) q, natDegree_X_sub_C] at h
    exact hm z Q (ih Q (by omega))
theorem h4_one {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {u : F} {L : IntermediateField k F} (tr : Transcendental k u) (al : Algebra.IsAlgebraic k⟮u⟯ F) (uL : u ∈ L) (fg : L.FG) :
    ∃ y ∈ L, Transcendental k y ∧ ∀ V V', IsPlaceTrivialOnConstants k V → IsPlaceTrivialOnConstants k V' → V.valuation y < 1 → V'.valuation y < 1 → ∀ a ∈ L, a ∈ V ↔ a ∈ V' := by
  have t1 : Algebra.trdeg k F = 1 := by
    have := ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => u)).2 tr).isTranscendenceBasis_iff_isAlgebraic.2 (by
      rw [Set.range_const]
      exact ⟨fun x => isAlgebraic_adjoin_iff.1 (al.1 x)⟩)
    rw [← this.cardinalMk_eq_trdeg, Cardinal.mk_unit]
  have td : Algebra.trdeg k L = 1 := le_antisymm (t1 ▸ trdeg_le_of_injective L.val L.val.injective)
    (Cardinal.one_le_iff_ne_zero.2 (trdeg_ne_zero_iff.2 ⟨⟨⟨u, uL⟩, fun h => tr (IntermediateField.isAlgebraic_iff.1 h)⟩⟩))
  obtain ⟨I, v, pd⟩ := MarkedExtensions₂.riemannInequality_of_subspaceExtensionStatement MarkedExtensions₂.subspaceExtensionStatement_holds k L (fg_top_iff.2 (essFiniteType_iff.2 fg)) td
  obtain ⟨-, r, N, n⟩ := MarkedExtensions₂.r2_holds k L I v pd
  obtain ⟨⟨x⟩, vc, -, vO, -⟩ := pd
  obtain ⟨a, ha, ea⟩ := n (.single x (max N 1)) (by simp) x
  rw [(r _).2.1] at ha
  have a1 : 1 < v x a := by
    rw [ea, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp
  have a0 : (a : F) ≠ 0 := fun e => by
    rw [show a = 0 from Subtype.ext e] at a1; simp at a1
  have key : ∀ V, IsPlaceTrivialOnConstants k V → V.valuation (a : F)⁻¹ < 1 → V.comap (algebraMap L F) = (v x).valuationSubring := fun V hV h => by
    have na : a ∉ V.comap (algebraMap L F) := fun m => by
      have m1 : V.valuation (a : F) ≤ 1 := (V.valuation_le_one_iff _).2 m
      have := mul_lt_one_of_nonneg_of_lt_one_left zero_le h m1
      rw [← map_mul, inv_mul_cancel₀ a0, map_one] at this
      exact lt_irrefl _ this
    obtain ⟨z, hz⟩ := vO (V.comap (algebraMap L F)) (fun e => na (e ▸ ValuationSubring.mem_top _)) fun c => hV.2 _ (isAlgebraic_algebraMap c)
    by_cases e : x = z
    · rw [hz, e]
    · exact (na (hz ▸ (Valuation.mem_valuationSubring_iff _ _).2 (by simpa [Finsupp.single_apply, e] using ha z))).elim
  refine ⟨(a : F)⁻¹, inv_mem a.2, fun h => ?_, fun V V' hV hV' h h' b hb => ?_⟩
  · have h2 : IsIntegral k a := (IntermediateField.isAlgebraic_iff.2 (IsAlgebraic.inv_iff.1 h)).isIntegral
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h2))
    exact (vc x c).not_gt (hc ▸ a1)
  · change (⟨b, hb⟩ : L) ∈ V.comap (algebraMap L F) ↔ (⟨b, hb⟩ : L) ∈ V'.comap (algebraMap L F)
    rw [key V hV h, key V' hV' h']
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ} {u : F}
theorem h4_sub (na : IsNonarchimedean w) (a b : F) : w (a - b) ≤ max (w a) (w b) := by
  simpa [sub_eq_add_neg] using na a (-b)
theorem secondLemmas_lemma3 (na : IsNonarchimedean w) {e : F} (h : w (e - 1) < 1) : w e = 1 := by
  simpa using na.add_eq_right_of_lt (a := e - 1) (b := 1) (map_neg_eq_map w) (by simpa using h)
theorem h4_co {y : F} (g : LiesOverDiscBoundary p w y) (P : (Qb p)[X]) : ∀ i, ‖P.coeff i‖ ≤ w (aeval y P) := by
  induction P using h4_ind with
  | hC a =>
    intro i
    rw [aeval_C, g.1.2, coeff_C]
    split_ifs <;> simp
  | hm z Q ih =>
    intro i
    have x : ‖(X * Q).coeff i‖ ≤ w (aeval y Q) := by
      cases i with
      | zero => simp
      | succ i => rw [coeff_X_mul]; exact ih i
    rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, g.2, sub_mul, coeff_sub, coeff_C_mul, ← g.1.2, map_sub]
    refine (h4_sub g.1.1 _ _).trans (max_le ?_ ?_)
    · rw [g.1.2]
      exact x.trans (le_mul_of_one_le_left (w.nonneg _) (le_max_left _ _))
    · rw [g.1.2, norm_mul]
      exact mul_le_mul (le_max_right _ _) (ih i) (norm_nonneg _) (by positivity)
theorem secondLemmas_lemma1 (nv : NormalizedValueCondition p w) (tr : Transcendental (Qb p) u) (no : ∀ a b : Qb p, ¬ LiesOverDiscBoundary p w (a • u - algebraMap _ F b)) :
    ∃ t : F, t ≠ 0 ∧ (∀ (n : ℤ) (d : Qb p), w (algebraMap _ F d * t ^ n) = 1 → t ^ n = 1) ∧
      ∀ c : Qb p, ∃ (d : Qb p) (n : ℤ) (e : F), w (e - 1) < 1 ∧ u - algebraMap _ F c = algebraMap _ F d * t ^ n * e := by
  have u0 : ∀ c : Qb p, u - algebraMap _ F c ≠ 0 := fun c e => tr (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c)
  have st : ∀ (t : F) (b c : Qb p), w (u - algebraMap _ F b) < ‖b - c‖ → ∃ (d : Qb p) (n : ℤ) (e : F), w (e - 1) < 1 ∧ u - algebraMap _ F c = algebraMap _ F d * t ^ n * e := fun t b c h => by
    have po : 0 < w (algebraMap _ F (b - c)) := by rw [nv.2]; exact (w.nonneg _).trans_lt h
    have n0 := w.pos_iff.1 po
    refine ⟨b - c, 0, (u - algebraMap _ F b) / algebraMap _ F (b - c) + 1, ?_, ?_⟩
    · rw [add_sub_cancel_right, map_div₀, div_lt_one po, nv.2]; exact h
    · rw [zpow_zero, mul_one, mul_add, mul_div_cancel₀ _ n0, map_sub]; ring
  by_cases h : ∃ b : Qb p, ∀ c : Qb p, w (u - algebraMap _ F b) ≤ w (u - algebraMap _ F c)
  · obtain ⟨b, hb⟩ := h
    have po := w.pos (u0 b)
    have ir : ∀ a : Qb p, ‖a‖ ≠ w (u - algebraMap _ F b) := fun a ha => by
      have a0 : a ≠ 0 := norm_pos_iff.1 (ha ▸ po)
      have a1 : algebraMap _ F a ≠ 0 := by simpa using a0
      refine no a⁻¹ (a⁻¹ * b) ⟨nv, fun c => ?_⟩
      have e1 : w (a⁻¹ • u - algebraMap _ F (a⁻¹ * b)) = 1 := by
        rw [Algebra.smul_def, map_mul, ← mul_sub, map_mul, nv.2, ← ha, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 a0)]
      have e2 : 1 ≤ w (a⁻¹ • u - algebraMap _ F (a⁻¹ * b) - algebraMap _ F c) := by
        rw [show a⁻¹ • u - algebraMap _ F (a⁻¹ * b) - algebraMap _ F c = algebraMap _ F a⁻¹ * (u - algebraMap _ F (b + a * c)) by
          simp only [Algebra.smul_def, map_mul, map_add, map_inv₀]; field_simp; ring, map_mul, nv.2, norm_inv, ha, ← div_eq_inv_mul, one_le_div po]
        exact hb _
      refine le_antisymm ((h4_sub nv.1 _ _).trans_eq (by rw [e1, nv.2])) (max_le e2 ?_)
      have := h4_sub nv.1 (a⁻¹ • u - algebraMap _ F (a⁻¹ * b)) (a⁻¹ • u - algebraMap _ F (a⁻¹ * b) - algebraMap _ F c)
      rwa [sub_sub_cancel, nv.2, e1, max_eq_right e2] at this
    refine ⟨_, u0 b, fun n d hd => ?_, fun c => ?_⟩
    · have ir2 : ∀ (m : ℕ) (a : Qb p), w (u - algebraMap _ F b) ^ m = ‖a‖ → m = 0 := fun m a h => by_contra fun m0 => by
        obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (Nat.pos_of_ne_zero m0)
        rw [norm_pow, pow_left_inj₀ po.le (norm_nonneg _) m0] at h
        exact ir z h.symm
      rw [map_mul, map_zpow₀, nv.2] at hd
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · rw [ir2 m d⁻¹ (by rw [norm_inv, ← zpow_natCast]; exact eq_inv_of_mul_eq_one_right hd)]; simp
      · rw [ir2 m d (by rw [zpow_neg, mul_inv_eq_one₀ (by positivity), zpow_natCast] at hd; exact hd.symm)]; simp
    · rcases (ir (b - c)).lt_or_gt with l | l
      · refine ⟨1, 1, algebraMap _ F (b - c) / (u - algebraMap _ F b) + 1, ?_, ?_⟩
        · rw [add_sub_cancel_right, map_div₀, div_lt_one po, nv.2]; exact l
        · rw [zpow_one, map_one, one_mul, mul_add, mul_div_cancel₀ _ (u0 b), map_sub]; ring
      · exact st _ b c l
  · push Not at h
    refine ⟨1, one_ne_zero, fun n _ _ => one_zpow n, fun c => ?_⟩
    obtain ⟨b, hb⟩ := h c
    refine st 1 b c (lt_of_not_ge fun l => hb.not_ge ?_)
    have := nv.1 (u - algebraMap _ F b) (algebraMap _ F (b - c))
    rwa [nv.2, max_eq_left l, map_sub, sub_add_sub_cancel] at this
theorem h4_re (nv : NormalizedValueCondition p w) (tr : Transcendental (Qb p) u) (no : ∀ a b : Qb p, ¬ LiesOverDiscBoundary p w (a • u - algebraMap _ F b)) {f : F} (hf : f ∈ (Qb p)⟮u⟯) (f1 : w f ≤ 1) :
    ∃ c : Qb p, w (f - algebraMap _ F c) < 1 := by
  rcases f1.lt_or_eq with f1 | f1
  · exact ⟨0, by simpa using f1⟩
  obtain ⟨t, t0, tn, hc⟩ := secondLemmas_lemma1 nv tr no
  have hP : ∀ P : (Qb p)[X], ∃ (d : Qb p) (n : ℤ) (e : F), w (e - 1) < 1 ∧ aeval u P = algebraMap _ F d * t ^ n * e := fun P => by
    induction P using h4_ind with
    | hC a => exact ⟨a, 0, 1, by simp, by simp⟩
    | hm z Q ih =>
      obtain ⟨d, n, e, h, q⟩ := ih
      obtain ⟨d', n', e', h', q'⟩ := hc z
      refine ⟨d' * d, n' + n, e' * e, ?_, ?_⟩
      · rw [show e' * e - 1 = (e' - 1) * e + (e - 1) by ring]
        exact (nv.1 _ _).trans_lt (max_lt (by rwa [map_mul, secondLemmas_lemma3 nv.1 h, mul_one]) h)
      · rw [map_mul, map_sub, aeval_X, aeval_C, q, q', map_mul, zpow_add₀ t0]; ring
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff _ _).1 hf
  obtain ⟨d, n, e, h, q⟩ := hP P
  obtain ⟨d', n', e', h', q'⟩ := hP Q
  have e1 := secondLemmas_lemma3 nv.1 h'
  have e0 : e' ≠ 0 := fun o => by simp [o] at e1
  have h2 : w (e / e' - 1) < 1 := by
    rw [div_sub_one e0, map_div₀, e1, div_one, show e - e' = (e - 1) - (e' - 1) by ring]
    exact (h4_sub nv.1 _ _).trans_lt (max_lt h h')
  have q2 : aeval u P / aeval u Q = algebraMap _ F (d / d') * t ^ (n - n') * (e / e') := by
    rw [q, q', map_div₀, zpow_sub₀ t0]; ring
  rw [q2] at f1 ⊢
  rw [map_mul, secondLemmas_lemma3 nv.1 h2, mul_one] at f1
  have := tn _ _ f1
  rw [this, mul_one] at f1 ⊢
  exact ⟨d / d', by rwa [← mul_sub_one, map_mul, f1, one_mul]⟩
theorem secondLemmas_lemma2 (tr : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) {y : F} (g : LiesOverDiscBoundary p w y) : ∃ a b : Qb p, LiesOverDiscBoundary p w (a • u - algebraMap _ F b) := by
  by_contra! no
  obtain ⟨Q, q0, hQ⟩ := al.1 y
  have ne : Q.support.Nonempty := support_nonempty.2 q0
  obtain ⟨j, hj, mx⟩ := Q.support.exists_max_image (fun i => w (Q.coeff i)) ne
  have j0 : (Q.coeff j : F) ≠ 0 := by simpa using hj
  have ex : ∀ i, ∃ c : Qb p, i ∈ Q.support → w (Q.coeff i / Q.coeff j - algebraMap _ F c) < 1 := fun i => by
    by_cases hi : i ∈ Q.support
    · obtain ⟨c, hc⟩ := h4_re g.1 tr no (div_mem (Q.coeff i).2 (Q.coeff j).2) (by rw [map_div₀, div_le_one (w.pos j0)]; exact mx i hi)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose c hc using ex
  have y1 : w y = 1 := by simpa using g.2 0
  have c1 : ‖c j‖ = 1 := by
    have := hc j hj
    rw [div_self j0, w.map_sub] at this
    rw [← g.1.2, secondLemmas_lemma3 g.1.1 this]
  have k := h4_co g (∑ i ∈ Q.support, monomial i (c i)) j
  have e : aeval y (∑ i ∈ Q.support, monomial i (c i)) = ∑ i ∈ Q.support, (algebraMap _ F (c i) - Q.coeff i / Q.coeff j) * y ^ i := by
    rw [aeval_def, eval₂_eq_sum, sum_def] at hQ
    have : ∑ i ∈ Q.support, (Q.coeff i / Q.coeff j : F) * y ^ i = 0 := by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_eq_zero_iff.2 (.inl hQ)
    simp only [map_sum, aeval_monomial, sub_mul, Finset.sum_sub_distrib, this, sub_zero]
  obtain ⟨i, hi, le⟩ := g.1.1.finset_image_add_of_nonempty (fun i => (algebraMap _ F (c i) - Q.coeff i / Q.coeff j) * y ^ i) ne
  rw [map_mul, map_pow, y1, one_pow, mul_one, w.map_sub] at le
  rw [e, finsetSum_coeff] at k
  simp only [coeff_monomial, Finset.sum_ite_eq', hj, if_true, c1] at k
  exact ((k.trans le).trans_lt (hc i hi)).false
theorem h4_fin {K L : IntermediateField (Qb p) F} (al : Algebra.IsAlgebraic K F) (le : K ≤ L) (fg : L.FG) :
    ∃ S, SubfieldValuesCondition w L K S ∧ ∀ w' ∈ S, NormalizedValueCondition p w' := by
  classical
  let r : AbsoluteValue F ℝ → AbsoluteValue L ℝ := fun v => v.comp (algebraMap L F).injective
  have hr : ∀ v (a : L), r v a = v a := fun _ _ => rfl
  let E : Set (AbsoluteValue F ℝ) := {v | NormalizedValueCondition p v ∧ ∀ a ∈ K, v a = w a}
  have fin : (r '' E).Finite := by
    obtain ⟨s, hs⟩ := fg
    have fd : FiniteDimensional K (adjoin K (s : Set F)) := finiteDimensional_adjoin fun x _ => (al.1 x).isIntegral
    have lm : L ≤ (adjoin K (s : Set F)).restrictScalars (Qb p) := hs ▸ adjoin_le_iff.2 (subset_adjoin K (s : Set F))
    by_contra inf
    obtain ⟨T, hT, cT⟩ := Set.Infinite.exists_subset_card_eq inf (Module.finrank K (adjoin K (s : Set F)) + 1)
    choose v hv ev using fun i : T => hT i.2
    obtain ⟨c, c1⟩ := NormedField.exists_one_lt_norm (Qb p)
    have vc : ∀ i : T, i.1 (algebraMap _ L c) = ‖c‖ := fun i => by rw [← ev, hr]; exact (hv i).1.2 c
    have nt : ∀ i : T, i.1.IsNontrivial := fun i => ⟨algebraMap _ L c, i.1.pos_iff.1 (by rw [vc]; linarith), by rw [vc]; exact c1.ne'⟩
    have pw : Pairwise fun i j : T => ¬ i.1.IsEquiv j.1 := fun i j ne h => by
      obtain ⟨t, -, ht⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 h
      have t1 : t = 1 := by
        have := congrFun ht (algebraMap _ L c)
        simp only [vc] at this
        exact (Real.rpow_right_inj (by linarith) c1.ne').1 (this.trans (Real.rpow_one _).symm)
      refine ne (Subtype.ext (AbsoluteValue.ext fun a => ?_))
      simpa [t1] using congrFun ht a
    choose x x1 x2 using AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv (v := fun i : T => i.1) nt pw
    have li : LinearIndependent K fun i : T => (⟨x i, lm (x i).2⟩ : adjoin K (s : Set F)) := by
      refine Fintype.linearIndependent_iff.2 fun g hg i₀ => ?_
      obtain ⟨j, -, mx⟩ := Finset.univ.exists_max_image (fun i => w (g i)) ⟨i₀, Finset.mem_univ _⟩
      have e : ∑ i, (g i : F) * x i = 0 := by simpa [IntermediateField.smul_def] using congrArg Subtype.val hg
      by_contra n
      have po : 0 < w (g j) := (w.pos (by simpa using n)).trans_le (mx i₀ (Finset.mem_univ _))
      have ea : ∀ i, v j (g i * x i) = w (g i) * j.1 (x i) := fun i => by rw [map_mul, (hv j).2 _ (g i).2, ← ev, hr]
      have l : w (g j) < v j (g j * x j) := by rw [ea]; exact lt_mul_of_one_lt_right po (x1 j)
      have := (hv j).1.1.apply_sum_eq_of_lt (by simp) (g := fun i => (g i : F) * x i) (Finset.mem_univ j) fun i hi ne => by
        refine lt_of_le_of_lt ?_ l
        rw [ea]
        exact (mul_le_of_le_one_right (w.nonneg _) (x2 i j ne.symm).le).trans (mx i hi)
      rw [e, map_zero] at this
      linarith
    have := li.fintype_card_le_finrank
    rw [Fintype.card_coe] at this
    omega
  obtain ⟨S, SE, Sf, eS⟩ := (Set.exists_subset_image_finite_and (f := r) (s := E) (p := fun t => t = r '' E)).1 ⟨_, le_rfl, fin, rfl⟩
  refine ⟨Sf.toFinset, fun w' nv => ⟨fun h => ?_, ?_⟩, fun w' h => (SE (Sf.mem_toFinset.1 h)).1⟩
  · obtain ⟨v, hv, e⟩ : r w' ∈ r '' S := eS ▸ ⟨w', ⟨nv, h⟩, rfl⟩
    exact ⟨v, Sf.mem_toFinset.2 hv, fun a ha => (hr w' ⟨a, ha⟩).symm.trans (e ▸ hr v ⟨a, ha⟩)⟩
  · rintro ⟨v, hv, e⟩ a ha
    exact (e a (le ha)).trans ((SE (Sf.mem_toFinset.1 hv)).2 a ha)
theorem h4_holds : H4 := fun _ _ _ _ _ _ _ tr al uL fg =>
  ⟨h4_one tr al uL fg, fun _ _ g => secondLemmas_lemma2 tr al g, fun _ _ => h4_fin al (adjoin_simple_le_iff.2 uL) fg⟩
theorem t1h_h4 : H4 := h4_holds
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
