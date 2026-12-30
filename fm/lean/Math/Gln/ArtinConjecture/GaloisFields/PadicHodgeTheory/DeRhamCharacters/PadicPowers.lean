import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamCharacters.PadicLogarithm

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArtinGaloisProofs.p82
noncomputable section
open Filter Topology
open scoped Nat
open ArtinSoluble.P (padicLogarithm)
open PadicHodge

variable {p : ℕ} [Fact p.Prime]

theorem plog_inv {x : Qp p} (hx : ‖x‖ = 1) : padicLogarithm x⁻¹ = -padicLogarithm x := by
  have h := padicLog_mul₄ hx (show ‖x⁻¹‖ = 1 by rw [norm_inv, hx, inv_one])
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)), padicLog_one₅] at h
  linear_combination -h

theorem padicLog_zpow₄ {x : Qp p} (hx : ‖x‖ = 1) (n : ℤ) : padicLogarithm (x ^ n) = n * padicLogarithm x := by
  cases n with
  | ofNat n => simpa using padicLog_pow₂ hx n
  | negSucc n =>
    rw [zpow_negSucc, plog_inv (by rw [norm_pow, hx, one_pow]), padicLog_pow₂ hx]
    push_cast; ring

theorem norm_padicLog_sub_padicLog₃ {x y : Qp p} (hx : ‖x‖ = 1) (h : ‖y - x‖ < 1 / 2) :
    ‖padicLogarithm y - padicLogarithm x‖ = ‖y - x‖ := by
  have x0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  have e : ‖y / x - 1‖ = ‖y - x‖ := by
    rw [show y / x - 1 = (y - x) / x by field_simp, norm_div, hx, div_one]
  have n : ‖y / x‖ = 1 := norm_near (by rw [e]; linarith)
  have := padicLog_mul₄ hx n
  rw [mul_div_cancel₀ _ x0] at this
  rw [this, add_sub_cancel_left, (norm_plog_eq_norm_sub_one (by rw [e]; exact h)).1, e]

theorem adj_fin (x : Qp p) : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({x} : Set (Qp p))) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)

theorem log_small {c : Qp p} (hc : ‖c‖ < 1 / 4) : ∃ y : Qp p, ‖y - 1‖ < 1 / 4 ∧ padicLogarithm y = c := by
  have := adj_fin c
  let E := IntermediateField.adjoin ℚ_[p] ({c} : Set (Qp p))
  let y : ℕ → Qp p := fun n => Nat.rec 1 (fun _ y => y * (1 + (c - padicLogarithm y))) n
  have ys : ∀ n, y (n + 1) = y n * (1 + (c - padicLogarithm (y n))) := fun _ => rfl
  have inv : ∀ n, y n ∈ E ∧ ‖y n - 1‖ ≤ ‖c‖ ∧ ‖c - padicLogarithm (y n)‖ ≤ ‖c‖ * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => exact ⟨one_mem E, by simp [y], by simp [y, padicLog_one₅]⟩
    | succ n ih =>
      obtain ⟨a, b, d⟩ := ih
      have ny : ‖y n‖ = 1 := norm_near (b.trans_lt (by linarith))
      set e := c - padicLogarithm (y n) with he
      have d' : ‖e‖ ≤ ‖c‖ := d.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))
      have h1 : ‖(1 + e) - 1‖ < 1 / 2 := by rw [add_sub_cancel_left]; linarith
      have n1 : ‖1 + e‖ = 1 := norm_near (h1.trans (by norm_num))
      obtain ⟨-, h2⟩ := norm_plog_eq_norm_sub_one h1
      rw [add_sub_cancel_left] at h2
      refine ⟨?_, ?_, ?_⟩
      · rw [ys]
        exact mul_mem a (add_mem (one_mem E) (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] c) (padicLog_mem_intermediateField ny a)))
      · rw [ys, show y n * (1 + e) - 1 = (y n - 1) + y n * e by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le b (by rw [norm_mul, ny, one_mul]; exact d'))
      · rw [ys, padicLog_mul₄ ny n1, show c - (padicLogarithm (y n) + padicLogarithm (1 + e)) = -(padicLogarithm (1 + e) - e) by rw [he]; ring, norm_neg]
        refine h2.trans ?_
        rw [pow_two, pow_succ]
        have q : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
        nlinarith [mul_le_mul d' d (norm_nonneg e) (norm_nonneg c), norm_nonneg c, mul_nonneg (norm_nonneg c) q]
  have hs : ∀ n, ‖y (n + 1) - y n‖ ≤ ‖c‖ * (1 / 2) ^ n := fun n => by
    rw [ys, show y n * (1 + (c - padicLogarithm (y n))) - y n = y n * (c - padicLogarithm (y n)) by ring, norm_mul,
      norm_near ((inv n).2.1.trans_lt (by linarith)), one_mul]
    exact (inv n).2.2
  have cy : CauchySeq y := cauchySeq_of_le_geometric (1 / 2) ‖c‖ (by norm_num) fun n => by
    rw [dist_eq_norm', ]; exact hs n
  obtain ⟨L, -, t⟩ := cauchySeq_tendsto_of_isComplete
    (Submodule.complete_of_finiteDimensional E.toSubmodule) (fun n => (inv n).1) cy
  have bL : ‖L - 1‖ ≤ ‖c‖ := le_of_tendsto' (t.sub_const 1).norm fun n => (inv n).2.1
  have nL : ‖L‖ = 1 := norm_near (bL.trans_lt (by linarith))
  refine ⟨L, bL.trans_lt hc, ?_⟩
  have t1 : Tendsto (fun n => padicLogarithm (y n)) atTop (𝓝 (padicLogarithm L)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (tendsto_iff_norm_sub_tendsto_zero.1 t).congr' ?_
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 t).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
      with n hn
    exact (norm_padicLog_sub_padicLog₃ nL hn).symm
  have t2 : Tendsto (fun n => padicLogarithm (y n)) atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => ‖c‖ * (1 / 2) ^ n) (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact (inv n).2.2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_mul ‖c‖
  exact tendsto_nhds_unique t1 t2

theorem sub_max (a b : Qp p) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

theorem near_root_p {y : Qp p} (h : ‖y ^ p - 1‖ < 1) : ‖y - 1‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  have ny : ‖y‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 (by rw [← norm_pow]; exact norm_near h)
  by_contra hn
  have le : ‖y - 1‖ ≤ 1 := (sub_max _ _).trans (by rw [ny, norm_one, max_self])
  have e : (y - 1) ^ p = (y ^ p - 1) - ∑ k ∈ Finset.Ico 1 p, (y - 1) ^ k * (p.choose k : Qp p) := by
    have := add_pow (y - 1) 1 p
    simp only [sub_add_cancel, one_pow, mul_one] at this
    rw [this, Finset.sum_range_succ, Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico hp.pos,
      Finset.sum_insert (by simp)]
    simp
    ring
  have lt : ‖(y - 1) ^ p‖ < 1 := by
    rw [e]
    refine (sub_max _ _).trans_lt (max_lt h (lt_of_le_of_lt
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (C := ‖(p : Qp p)‖) (norm_nonneg _) fun k hk => ?_) ?_))
    · obtain ⟨k1, k2⟩ := Finset.mem_Ico.1 hk
      obtain ⟨c, hc⟩ := hp.dvd_choose_self (by omega) k2
      rw [norm_mul, norm_pow, hc, Nat.cast_mul, norm_mul]
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) le)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))
    · rw [norm_natCast_algClosure_eq_padic_norm]; exact Padic.norm_p_lt_one
  rw [norm_pow, le_antisymm le (not_lt.1 hn), one_pow] at lt
  exact lt_irrefl _ lt

theorem log_surj (c : Qp p) : ∃ y : Qp p, ‖y - 1‖ < 1 ∧ padicLogarithm y = c := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / 4 / (‖c‖ + 1) by positivity)
    (show ‖(p : Qp p)‖ < 1 by rw [norm_natCast_algClosure_eq_padic_norm]; exact Padic.norm_p_lt_one)
  obtain ⟨y0, h0, e0⟩ := log_small (c := ((p ^ k : ℕ) : Qp p) * c) (by
    rw [norm_mul, Nat.cast_pow, norm_pow]
    rw [lt_div_iff₀ (by positivity)] at hk
    nlinarith [norm_nonneg c, pow_nonneg (norm_nonneg (p : Qp p)) k])
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq y0 (pow_pos hp.pos k)
  have step : ∀ i (z : Qp p), ‖z ^ p ^ i - 1‖ < 1 → ‖z - 1‖ < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => exact fun z hz => near_root_p (ih (z ^ p) (by rwa [← pow_mul, ← pow_succ']))
  have ny : ‖y - 1‖ < 1 := step k y (by rw [hy]; linarith)
  refine ⟨y, ny, mul_left_cancel₀ (Nat.cast_ne_zero.2 (pow_pos hp.pos k).ne') ?_⟩
  rw [← padicLog_pow₂ (norm_near ny), hy, e0]

theorem exists_continuous_padicInt_pow {y : Qp p} (hy : ‖y - 1‖ < 1) : ∃ F : ℤ_[p] → Qp p, Continuous F ∧ F 0 = 1 ∧ F 1 = y ∧
    (∀ a b, F (a + b) = F a * F b) ∧ (∀ a, ‖F a - 1‖ ≤ ‖y - 1‖) ∧
    ∀ a : ℤ_[p], padicLogarithm (F a) = algebraMap ℚ_[p] (Qp p) (a : ℚ_[p]) * padicLogarithm y := by
  let E := IntermediateField.adjoin ℚ_[p] ({y} : Set (Qp p))
  have := adj_fin y
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] E
  have : IsBoundedSMul ℤ_[p] E := IsBoundedSMul.of_norm_smul_le (α := ℤ_[p]) (β := E) fun a x => by
    show ‖((a • x : E) : Qp p)‖ ≤ ‖a‖ * ‖(x : Qp p)‖
    rw [IntermediateField.coe_smul, Algebra.smul_def, norm_mul, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p),
      norm_algebraMap']
    rfl
  let r : E := ⟨y - 1, sub_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] y) (one_mem E)⟩
  have hr : Tendsto (r ^ ·) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy
  let κ : AddChar ℤ_[p] E := PadicInt.addChar_of_value_at_one r hr
  let F : ℤ_[p] → Qp p := fun a => ((κ a : E) : Qp p)
  have cF : Continuous F := continuous_subtype_val.comp (PadicInt.continuous_addChar_of_value_at_one hr)
  have F1 : F 1 = y := by simp [F, κ, r]
  have Fm : ∀ a b, F (a + b) = F a * F b := fun a b => by simp [F, AddChar.map_add_eq_mul]
  have F0 : F 0 = 1 := by simp [F]
  have Fn : ∀ n : ℕ, F n = y ^ n := fun n => by
    induction n with
    | zero => simpa using F0
    | succ n ih => rw [Nat.cast_succ, Fm, ih, F1, pow_succ]
  have bd : ∀ a, ‖F a - 1‖ ≤ ‖y - 1‖ := fun a => by
    refine PadicInt.denseRange_natCast.induction_on a (isClosed_le (by fun_prop) continuous_const) fun n => ?_
    rw [Fn]; exact PeriodModule.IntegralUnitCharacter.nrm_pow (norm_near hy).le n
  have nF : ∀ a, ‖F a‖ = 1 := fun a => norm_near ((bd a).trans_lt hy)
  refine ⟨F, cF, F0, F1, Fm, bd, fun a => ?_⟩
  have cl : Continuous fun a => padicLogarithm (F a) := continuous_iff_continuousAt.2 fun a => by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have t := tendsto_iff_norm_sub_tendsto_zero.1 (cF.tendsto a)
    refine t.congr' ?_
    filter_upwards [t.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with b hb
    exact (norm_padicLog_sub_padicLog₃ (nF a) hb).symm
  exact congrFun (PadicInt.denseRange_natCast.equalizer cl
    (((continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val).mul continuous_const)
    (funext fun n => by
      show padicLogarithm (F n) = algebraMap ℚ_[p] (Qp p) (((n : ℤ_[p]) : ℚ_[p])) * padicLogarithm y
      rw [Fn, padicLog_pow₂ (norm_near hy), PadicInt.coe_natCast, map_natCast])) a

end
end ArtinGaloisProofs.p82
