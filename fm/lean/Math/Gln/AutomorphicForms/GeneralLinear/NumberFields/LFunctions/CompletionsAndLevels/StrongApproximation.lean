import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Steps

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.Main.Top

theorem idele (z : (Ad ℚ)ˣ) : ∃ r : ℚ, 0 < r ∧ ∀ v, ‖pv v (algebraMap ℚ (Ad ℚ) r)‖ = ‖pv v z.val‖ := by
  have B := adelic_analysis_basis_statement ℚ
  choose p hp hq using s_ClassicalHecke_St_q3a.2.1
  have ex : ∀ v : Pl ℚ, ∃ j : ℤ, ‖(p v : v.adicCompletion ℚ)‖ ^ j = ‖pv v z.val‖ := fun v => by
    obtain ⟨ϖ, e, h⟩ := (s_ClassicalHecke_St_q3 v _ (hp v) (hq v)).1
    have n : Valued.v (pv v z.val) ≠ 0 := (Valuation.ne_zero_iff _).2 (z.isUnit.map (pv v)).ne_zero
    refine ⟨-WithZero.log (Valued.v (pv v z.val)), ?_⟩
    rw [← e, ((B.nrm v _).2.1 1).1 h, ((B.nrm v _).2.1 (-WithZero.log (Valued.v (pv v z.val)))).1 (by rw [neg_neg, WithZero.exp_log n]), ← _root_.zpow_mul, neg_one_mul]
  choose j hj using ex
  have f := eventually_cofinite.1 ((B.ae z.val).and (B.ae z⁻¹.val))
  refine ⟨∏ w ∈ f.toFinset, (p w : ℚ) ^ j w, Finset.prod_pos fun w _ => zpow_pos (Nat.cast_pos.2 (hp w).pos) _, fun v => ?_⟩
  rw [(B.alg _).2.1, map_prod, norm_prod, Finset.prod_eq_single v]
  · rw [map_zpow₀, norm_zpow, map_natCast, hj]
  · intro w _ n
    rw [map_zpow₀, norm_zpow, map_natCast, (s_ClassicalHecke_St_q3 w _ (hp w) (hq w)).2.1 v n.symm, _root_.one_zpow]
  · intro n
    obtain ⟨a, b⟩ := not_not.1 (mt f.mem_toFinset.2 n)
    have : ‖pv v z.val‖ * ‖pv v z⁻¹.val‖ = 1 := by rw [← norm_mul, ← map_mul, z.mul_inv, map_one, norm_one]
    rw [map_zpow₀, norm_zpow, map_natCast, hj]
    nlinarith [norm_nonneg (pv v z.val)]

def el {R : Type} [CommRing R] (i : Bool) (x : R) : GL (Fin 2) R :=
  ⟨!![1, if i then x else 0; if i then 0 else x, 1], !![1, if i then -x else 0; if i then 0 else -x, 1], by cases i <;> simp [one_fin_two], by cases i <;> simp [one_fin_two]⟩

theorem map_elementaryMatrix₂ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i x) : GeneralLinearGroup.map f (el i x) = el i (f x) :=
  Units.ext (Matrix.ext fun a b => by cases i <;> fin_cases a <;> fin_cases b <;> simp [el])

theorem elementaryMatrix_add₂ {R : Type} [CommRing R] (i) (x y : R) : el i (x + y) = el i x * el i y := Units.ext (by cases i <;> simp [el, add_comm])

theorem eq_prod_four_elementary {R : Type} [CommRing R] (s : GL (Fin 2) R) {x y : R} (h : s.val 0 0 * s.val 1 1 - s.val 0 1 * s.val 1 0 = 1) (k : (s.val 1 0 + x * s.val 0 0) * y = 1) :
    el false (-x) * (el true ((s.val 0 0 - 1) * y) * el false (s.val 1 0 + x * s.val 0 0) * el true ((s.val 1 1 + x * s.val 0 1 - 1) * y)) = s :=
  Units.ext (Matrix.ext fun a b => by fin_cases a <;> fin_cases b <;> simp [el] <;> grind)

theorem unit {a b c d : Ad ℚ} (h : a * d - b * c = 1) (ha : pinf a = 1) (hc : pinf c = 0) : ∃ x y, (c + x * a) * y = 1 := by
  have B := adelic_analysis_basis_statement ℚ
  obtain ⟨x, x1, x2⟩ := B.ex 1 (fun v => if ‖pv v a‖ ≤ ‖pv v c‖ then 0 else 1) (.of_forall fun v => by split_ifs <;> simp)
  have le : ∀ v, ‖pv v a‖ ≤ ‖pv v (c + x * a)‖ := fun v => by
    rw [map_add, map_mul, x2]
    split_ifs with k
    · simpa using k
    · have := ((B.nrm v (pv v c + 1 * pv v a)).2.2 (-pv v c)).2
      rw [norm_neg, show pv v c + 1 * pv v a + -pv v c = pv v a by ring] at this
      exact (le_max_iff.1 this).resolve_right k
  have m : ∀ v, 1 ≤ max ‖pv v (d + x * b)‖ ‖pv v b‖ * ‖pv v (c + x * a)‖ := fun v => by
    have := ((B.nrm v (pv v ((d + x * b) * a))).2.2 (-pv v (b * (c + x * a)))).2
    rw [← sub_eq_add_neg, ← map_sub, show (d + x * b) * a - b * (c + x * a) = 1 by linear_combination h, map_one, norm_one, norm_neg, map_mul, map_mul _ b, norm_mul, norm_mul] at this
    exact this.trans (max_le (mul_le_mul (le_max_left ..) (le v) (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
  obtain ⟨y, y1, y2⟩ := B.ex 1 (fun v => (pv v (c + x * a))⁻¹) (((B.ae (d + x * b)).and (B.ae b)).mono fun v k => by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ ((m v).trans (mul_le_of_le_one_left (norm_nonneg _) (max_le k.1 k.2))))
  refine ⟨x, y, B.ext _ _ (by simp [ha, hc, x1, y1]) fun v => ?_⟩
  rw [map_mul, y2, map_one, mul_inv_cancel₀ fun z => by simpa [z, not_le.2 one_pos] using m v]

theorem s_sa : St_sa := fun τ e D cD inv z dg => by
  have B := adelic_analysis_basis_statement ℚ
  obtain ⟨q1, -, q3, q4, -, q6, -⟩ := s_ClassicalMaassForms_St_q0 2 τ e
  let N : Subgroup (G ℚ 2) := (⨅ v, (gv v).ker) ⊓ (Units.posSubgroup ℝ).comap (GeneralLinearGroup.det.comp (gr τ))
  have hN : ∀ g, g ∈ N ↔ (∀ v, gv v g = 1) ∧ 0 < (gr τ g).val.det := fun g => and_congr (Subgroup.mem_iInf) .rfl
  have : (⨅ v, (gv (k := ℚ) (n := 2) v).ker).Normal := Subgroup.normal_iInf_normal fun _ => inferInstance
  let C := (rat.range ⊔ N).topologicalClosure
  have cR : ∀ γ, rat γ ∈ C := fun γ => Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨γ, rfl⟩)
  have cN : N ≤ C := le_sup_right.trans (Subgroup.le_topologicalClosure _)
  have zC : ∀ g ∈ C, D g = 0 := closure_minimal (t := {g | D g = 0}) (fun g hg => by
    rw [Subgroup.mul_normal] at hg
    obtain ⟨_, ⟨γ, rfl⟩, y, hy, rfl⟩ := hg
    exact (inv γ y).trans (q3 y ((hN y).1 hy).1 ▸ z _ ((hN y).1 hy).2)) (isClosed_eq cD continuous_const)
  have cE : ∀ i x, el i x ∈ C := fun i x => (adelic_analysis_strong_approximation ℚ).2.2.2.2.1.induction_on (p := fun x => el i x ∈ C) x
    ((Subgroup.isClosed_topologicalClosure _).preimage (Units.continuous_iff.2 ⟨continuous_matrix fun a b => by cases i <;> fin_cases a <;> fin_cases b <;> simp [el] <;> fun_prop,
      continuous_matrix fun a b => by cases i <;> fin_cases a <;> fin_cases b <;> simp [el, -Matrix.coe_units_inv] <;> fun_prop⟩)) fun y => by
      rw [show el i (algebraMap ℚ (Ad ℚ) y.1 + infiniteInclusion y.2) = rat (el i y.1) * el i (infiniteInclusion y.2) by rw [rat, map_elementaryMatrix₂, elementaryMatrix_add₂]]
      refine mul_mem (cR _) (cN ((hN _).2 ⟨fun v => ?_, ?_⟩))
      · rw [gv, map_elementaryMatrix₂, (B.infiniteEmbeddingComponents _).2]; exact Units.ext (by simp [el, one_fin_two])
      · rw [gr, map_elementaryMatrix₂]; cases i <;> simp [el]
  have cS : ∀ s : G ℚ 2, s.val.det = 1 → glInfiniteComponent s = 1 → s ∈ C := fun s h h1 => by
    rw [det_fin_two] at h
    obtain ⟨x, y, k⟩ := unit h (congrArg (·.val 0 0) h1) (congrArg (·.val 1 0) h1)
    rw [← eq_prod_four_elementary s h k]
    exact mul_mem (cE _ _) (mul_mem (mul_mem (cE _ _) (cE _ _)) (cE _ _))
  have dd : ∀ {R : Type} [CommRing R] (u : Rˣ), (blockScalarDiagonal 1 u : GL (Fin 2) R).val.det = u := fun u => by simp [blockScalarDiagonal]
  have key : ∀ g : G ℚ 2, 0 < (gr τ g).val.det → (∀ v, ‖pv v g.val.det‖ = 1) → D g = 0 := fun g p n => by
    obtain ⟨k, hk⟩ : ∃ k, g = infinitePlaceEmbedding _ e (gr τ g) * k := ⟨_, (mul_inv_cancel_left _ _).symm⟩
    have k1 : glInfiniteComponent k = 1 := (q4 k).1 (by have := congrArg (gr τ) hk; rwa [map_mul, (q1 _).1, left_eq_mul] at this)
    have u1 : pinf k.val.det = 1 := by rw [RingHom.map_det]; exact (congrArg (·.val.det) k1).trans det_one
    rw [hk, ← inv_mul_cancel_right k (blockScalarDiagonal 1 (GeneralLinearGroup.det k)), ← mul_assoc, dg _ u1 fun v => ?_]
    · refine zC _ (mul_mem (cN ((hN _).2 ⟨(q1 _).2, by rwa [(q1 _).1]⟩)) (cS _ ?_ ?_))
      · exact (det_mul ..).trans (by rw [show (blockScalarDiagonal 1 (GeneralLinearGroup.det k) : G ℚ 2)⁻¹ = blockScalarDiagonal 1 (GeneralLinearGroup.det k)⁻¹ from Units.ext rfl, dd]; exact Units.mul_inv (GeneralLinearGroup.det k))
      · rw [map_mul, k1, one_mul, map_inv, inv_eq_one]
        exact Units.ext (Matrix.ext fun a b => by fin_cases a <;> fin_cases b <;> simp [glInfiniteComponent, blockScalarDiagonal, u1])
    · have := congrArg (fun x => (gv v x).val.det) hk
      simp only [map_mul, (q1 _).2, one_mul] at this
      rw [← n v, RingHom.map_det]
      exact congrArg _ ((RingHom.map_det ..).trans this.symm)
  funext g
  obtain ⟨r, r0, hr⟩ := idele (GeneralLinearGroup.det g)⁻¹
  have step : ∀ r' : ℚˣ, r'.val = r ∨ r'.val = -r → 0 < r'.val * (gr τ g).val.det → D g = 0 := fun r' h p => by
    rw [← inv (blockScalarDiagonal 1 r')]
    refine key _ ?_ fun v => ?_
    · rw [map_mul, q6, Units.val_mul, det_mul]
      convert p
      exact (RingHom.map_det ..).symm.trans (by rw [dd]; rfl)
    · rw [Units.val_mul, det_mul, show (rat (blockScalarDiagonal 1 r') : G ℚ 2).val.det = algebraMap ℚ _ r'.val from (RingHom.map_det ..).symm.trans (by rw [dd]), map_mul, norm_mul,
        show ‖pv v (algebraMap ℚ (Ad ℚ) r'.val)‖ = _ from h.elim (fun h => h ▸ hr v) fun h => by rw [h, map_neg, map_neg, norm_neg, hr], ← norm_mul, ← map_mul]
      exact (congrArg (‖pv v ·‖) (Units.inv_mul (GeneralLinearGroup.det g))).trans (by simp)
  rcases (GeneralLinearGroup.det (gr τ g)).ne_zero.lt_or_gt with h | h
  · exact step (-Units.mk0 r r0.ne') (.inr rfl) (mul_pos_of_neg_of_neg (by simpa using r0) h)
  · exact step (Units.mk0 r r0.ne') (.inl rfl) (mul_pos (by simpa using r0) h)

end GeneralLinearForms.MainTheorems₃.MaassForms₂
