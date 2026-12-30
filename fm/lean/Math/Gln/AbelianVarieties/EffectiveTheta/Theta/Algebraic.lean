import Gln.AbelianVarieties.EffectiveTheta.Torsion.Rational

namespace ThetaBound

open AnalyticThetaSeries.K AnalyticThetaSeries.K.ThetaTorsionValues Matrix

theorem isAlgebraic_of_pow_four {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a, c a * y (r a)) (i : ι) :
    IsAlgebraic ℚ (y i) := by
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure ℚ ℂ).toSubring) (x := y i) fun h => hi (IsIntegral.isAlgebraic h)
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (y j)
  have lt : 1 < W.valuation (y j) := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  obtain ⟨c, r, hc, e⟩ := h j
  have le : W.valuation (y j ^ 4) ≤ W.valuation (y j) := by
    rw [e]
    refine Valuation.map_sum_le _ fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem exists_pow_four (h : InSiegelHalfSpace₂ Ω) : ∃ c : ThetaIndex ν 2 → ℂ,
    (∀ x, Fintype.card (ThetaIndex ν 2) * ThetaSeriesValue Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * point 2 Ω x b) ∧
      ∀ b, c b * ThetaSeriesValue Ω (pt b) = ∑ d : ThetaIndex ν 2,
        ex (-2 * sym (pt b) (lat (up d))) * (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * ThetaSeriesValue Ω (pt d) ^ 4) := by
  have hol : Hol Ω 1 fun x => ThetaSeriesValue Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using hol_thetaSeriesValue_prod_four h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using P_eq (m := 2) h even_two hol fun l => funext fun x => by
    rw [tr, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, thetaSeriesValue_add_lat h, ← ex_int,
      ← ex_add, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← ex_int_mul, ← ex_add,
      ex_congr (t := 0) (2 * (l.1 ⬝ᵥ l.2)), ex_zero, one_mul]
    rw [sym_smul_left, sym_smul_right]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (sum_P (m := 2) (F := fun x => ThetaSeriesValue Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => point_eq_tr h x b ▸ congrFun (hc b) x))
  · simpa [P, S, tr, sym_zero_right₂, ex_zero, pt_eq] using (congrFun (hc b) 0).symm

theorem isAlgebraic_nulls (h : InSiegelHalfSpace₂ Ω) {κ : ℂ} (κ₀ : κ ≠ 0) (alg : ∀ d : ThetaIndex ν 2, IsAlgebraic ℚ (ThetaSeriesValue Ω (pt d) / κ))
    (odd : ∀ b : ThetaIndex ν 2, ThetaSeriesValue Ω (pt b) = 0 → ∀ x, point 2 Ω (-x) b = -point 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : ThetaIndex ν M) : IsAlgebraic ℚ (nulls M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := exists_pow_four h
  have card : (Fintype.card (ThetaIndex ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * ThetaSeriesValue Ω (pt b) / κ ^ 4 / (ThetaSeriesValue Ω (pt b) / κ) / ((2 * Fintype.card (ThetaIndex ν 2) : ℕ) : ℂ)
  have alg' : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * ex (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by simpa using alg_sym (rat_pt b) (rat_lat (up d)) (-2))
        (IsAlgebraic.mul (by simpa using ex_alg ((up d).1 ⬝ᵥ (up d).2 : ℤ)) ((alg d).pow 4))
    · rw [← ex_int_mul]
      simpa using ex_alg (n * (1 / M ^ (2 : ℕ)))
  refine isAlgebraic_of_pow_four (α := ThetaIndex ν 2 ⊕ ThetaIndex ν 2) (y := fun r => nulls M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using point_torsion h M₀ hM ((2 : ℤ) • up r)
  choose n₂ r₂ h₂ using point_torsion h M₀ hM ((-2 : ℤ) • up r)
  rw [torsion, lat_smul, smul_comm, ← pt_eq] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • pt r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • pt r))
  rw [smul_neg, Th_neg] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * ex (1 / M ^ 2) ^ n₁ b) fun b => c' b * ex (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => alg' b _) fun b => alg' b _, ?_⟩
  have e : (nulls M Ω r / κ) ^ 4 = (Fintype.card (ThetaIndex ν 2) * ThetaSeriesValue Ω (pt r) ^ 4 + Fintype.card (ThetaIndex ν 2) * ThetaSeriesValue Ω (pt r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (ThetaIndex ν 2))) := by
    rw [nulls]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : ThetaSeriesValue Ω (pt b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem siegel_diagonal [Finite ν] {τ : ℂ} (h : 0 < τ.im) : InSiegelHalfSpace₂ (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem exists_prod_eq {τ : ℂ} (h : 0 < τ.im) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : V ν, ThetaSeriesValue (diagonal fun _ => τ) a =
    c * ∏ i, ThetaSeriesValue (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := siegel_diagonal (ν := Unit) h
  have h₂ := siegel_diagonal (ν := ν) h
  let T : ν → V ν →ₗ[ℝ] V Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, sym (T i a) (T i b) = sym a b := fun a b => by simp [T, sym, dotProduct]
  obtain ⟨c, hc⟩ := h₂.unique (Hol.prod h₂ (k := 1) (fun _ => h₁) (fun _ => h₁.hol) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by ext; simp [T, per, cx, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (lat l) = lat (fun _ => l.1 i, fun _ => l.2 i) := fun i => rfl
      simp only [tr, map_add, e, thetaSeriesValue_add_lat h₁, ← ex_int, ← ex_add, Finset.prod_mul_distrib, ← ex_sum₂,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (lat l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.Th_ne
  have c₀ : c ≠ 0 := left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end ThetaBound
