import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Polydisc
set_option autoImplicit false
open Filter Topology
open scoped Nat

namespace ArtinGaloisProofs.ctr
variable {p : ℕ} [hp : Fact p.Prime]

lemma nat_le_two_pow (i : ℕ) : i + 2 ≤ 2 * p ^ i := by
  have h2 : 2 ≤ p := hp.out.two_le
  induction i with
  | zero => simp
  | succ i ih =>
    have : 2 * p ^ i ≤ 2 * p ^ i * (p - 1) := Nat.le_mul_of_pos_right _ (by omega)
    calc i + 1 + 2 ≤ 2 * p ^ i + 2 * p ^ i := by
          have : 1 ≤ p ^ i := Nat.one_le_pow _ _ (by omega)
          omega
      _ ≤ 2 * p ^ (i + 1) := by rw [pow_succ]; nlinarith

lemma inv_norm_nat (j : ℕ) (hj : j ≠ 0) : ‖(j : ℚ_[p])‖⁻¹ ≤ p * j := by
  set v := padicValNat p j
  have h1 : ¬ ((p : ℤ) ^ (v + 1) ∣ (j : ℤ)) := by
    intro h; exact pow_succ_padicValNat_not_dvd hj (by exact_mod_cast h)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h2 : (p : ℝ) ^ (-((v + 1 : ℕ) : ℤ)) < ‖((j : ℤ) : ℚ_[p])‖ :=
    not_le.1 fun h => h1 ((Padic.norm_int_le_pow_iff_dvd (p := p) (j : ℤ) (v + 1)).1 h)
  rw [Int.cast_natCast, zpow_neg, zpow_natCast] at h2
  have h3 : (p : ℝ) ^ v ≤ j := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj) pow_padicValNat_dvd
  have h4 : ‖(j : ℚ_[p])‖⁻¹ ≤ (p : ℝ) ^ (v + 1) := by
    rw [inv_le_comm₀ (lt_trans (by positivity) h2) (by positivity)]; exact h2.le
  calc ‖(j : ℚ_[p])‖⁻¹ ≤ (p : ℝ) ^ (v + 1) := h4
    _ = p * p ^ v := by ring
    _ ≤ p * j := by gcongr

lemma term_bd (w : ℚ_[p]) (hw : ‖w‖ ≤ (p : ℝ)⁻¹) (i : ℕ) :
    ‖w‖ ^ (i + 2) * ‖((i + 2 : ℕ) : ℚ_[p])‖⁻¹ ≤ 2 * p * ‖w‖ ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have a := inv_norm_nat (p := p) (i + 2) (by omega)
  have b : ((i + 2 : ℕ) : ℝ) ≤ 2 * (p : ℝ) ^ i := by exact_mod_cast nat_le_two_pow (p := p) i
  have c : ‖w‖ ^ i * (p : ℝ) ^ i ≤ 1 := by
    rw [← mul_pow]; apply pow_le_one₀ (by positivity)
    calc ‖w‖ * p ≤ (p : ℝ)⁻¹ * p := by gcongr
      _ = 1 := inv_mul_cancel₀ hp0.ne'
  calc ‖w‖ ^ (i + 2) * ‖((i + 2 : ℕ) : ℚ_[p])‖⁻¹ ≤ ‖w‖ ^ (i + 2) * (p * (2 * (p : ℝ) ^ i)) := by
        gcongr; exact a.trans (by gcongr)
    _ = 2 * p * ‖w‖ ^ 2 * (‖w‖ ^ i * (p : ℝ) ^ i) := by ring
    _ ≤ 2 * p * ‖w‖ ^ 2 * 1 := by gcongr
    _ = 2 * p * ‖w‖ ^ 2 := mul_one _

lemma binom_bd (w : ℚ_[p]) (hw : ‖w‖ ≤ (p : ℝ)⁻¹) (m : ℕ) (hm : 0 < m) :
    ‖((1 + w) ^ m - 1) / m - w‖ ≤ 2 * p * ‖w‖ ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set T : ℚ_[p] := ∑ i ∈ Finset.range k, w ^ (i + 2) * ((k + 1).choose (i + 2) : ℚ_[p]) with hT
  have e1 : (1 + w) ^ (k + 1) = T + w * (k + 1 : ℕ) + 1 := by
    rw [add_comm, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_one_right, zero_add,
      pow_one, Nat.cast_one, hT]
  have hk : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e2 : ((1 + w) ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℚ_[p]) - w = T / ((k + 1 : ℕ) : ℚ_[p]) := by
    rw [e1]; field_simp; ring
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hn : 0 < ‖((k + 1 : ℕ) : ℚ_[p])‖ := norm_pos_iff.2 hk
  have bT : ‖T‖ ≤ ‖((k + 1 : ℕ) : ℚ_[p])‖ * (2 * p * ‖w‖ ^ 2) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    have hi : ((i + 2 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have e3 : w ^ (i + 2) * ((k + 1).choose (i + 2) : ℚ_[p]) =
        ((k + 1 : ℕ) : ℚ_[p]) * (k.choose (i + 1) : ℚ_[p]) * w ^ (i + 2) / ((i + 2 : ℕ) : ℚ_[p]) := by
      have := Nat.add_one_mul_choose_eq k (i + 1)
      have c : ((k + 1 : ℕ) : ℚ_[p]) * (k.choose (i + 1) : ℚ_[p]) =
          ((k + 1).choose (i + 2) : ℚ_[p]) * ((i + 2 : ℕ) : ℚ_[p]) := by
        have := congrArg (fun n : ℕ => (n : ℚ_[p])) this; push_cast at this ⊢; rw [this]; ring
      rw [c]; field_simp
    rw [e3, norm_div, norm_mul, norm_mul, norm_pow, div_eq_mul_inv]
    have c1 : ‖(k.choose (i + 1) : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
    calc ‖((k + 1 : ℕ) : ℚ_[p])‖ * ‖(k.choose (i + 1) : ℚ_[p])‖ * ‖w‖ ^ (i + 2) * ‖((i + 2 : ℕ) : ℚ_[p])‖⁻¹
        ≤ ‖((k + 1 : ℕ) : ℚ_[p])‖ * 1 * ‖w‖ ^ (i + 2) * ‖((i + 2 : ℕ) : ℚ_[p])‖⁻¹ := by gcongr
      _ = ‖((k + 1 : ℕ) : ℚ_[p])‖ * (‖w‖ ^ (i + 2) * ‖((i + 2 : ℕ) : ℚ_[p])‖⁻¹) := by ring
      _ ≤ ‖((k + 1 : ℕ) : ℚ_[p])‖ * (2 * p * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left (term_bd w hw i) (norm_nonneg _)
  rw [e2, norm_div, div_le_iff₀ hn, mul_comm]; exact bT

lemma fact_norm_tendsto : Tendsto (fun n : ℕ => ‖((n ! : ℕ) : ℚ_[p])‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp1
  refine ⟨p ^ k, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_norm]
  have hd0 : p ^ k ∣ n ! := (Nat.dvd_factorial (pow_pos hp.out.pos k) le_rfl).trans (Nat.factorial_dvd_factorial hn)
  have hd : (p : ℤ) ^ k ∣ ((n ! : ℕ) : ℤ) := by exact_mod_cast hd0
  have := (Padic.norm_int_le_pow_iff_dvd (p := p) ((n ! : ℕ) : ℤ) k).2 hd
  rw [Int.cast_natCast] at this
  refine this.trans_lt ?_
  rwa [zpow_neg, zpow_natCast, ← inv_pow]

lemma eq_one_of_plog_eq_zero (x : ℚ_[p]) (hr : 2 * p * ‖x - 1‖ < 1) (h : ArtinSoluble.P.padicLogarithm x = 0) : x = 1 := by
  obtain ⟨u, hu⟩ : ∃ u, u = x - 1 := ⟨_, rfl⟩
  obtain ⟨r, hrr⟩ : ∃ r, r = ‖u‖ := ⟨_, rfl⟩
  rw [← hu, ← hrr] at hr
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have r0 : 0 ≤ r := hrr ▸ norm_nonneg _
  have rp : r ≤ (p : ℝ)⁻¹ := by
    calc r = (r * p) * (p : ℝ)⁻¹ := by field_simp
      _ ≤ 1 * (p : ℝ)⁻¹ := by gcongr; nlinarith
      _ = (p : ℝ)⁻¹ := one_mul _
  have up : ‖u‖ ≤ (p : ℝ)⁻¹ := hrr ▸ rp
  have x1 : x = 1 + u := by rw [hu]; ring
  set a : ℕ → ℚ_[p] := fun n => (x ^ (n !) - 1) / ((n ! : ℕ) : ℚ_[p]) with ha
  have f1 : ∀ n, ‖a n - u‖ ≤ 2 * p * r ^ 2 := fun n => by
    have := binom_bd u up (n !) (Nat.factorial_pos n); rw [← x1, ← hrr] at this; exact this
  have c2 : 2 * p * r ^ 2 ≤ r := by nlinarith
  have f2 : ∀ n, ‖x ^ (n !) - 1‖ ≤ ‖((n ! : ℕ) : ℚ_[p])‖ * r := fun n => by
    have hn : ((n ! : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    have han : ‖a n‖ ≤ r := by
      have : a n = (a n - u) + u := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((f1 n).trans c2) hrr.ge)
    have : x ^ (n !) - 1 = ((n ! : ℕ) : ℚ_[p]) * a n := by simp only [ha]; field_simp
    rw [this, norm_mul]; gcongr
  have f3 : ∀ n, ‖a (n + 1) - a n‖ ≤ 2 * p * r ^ 2 * ‖((n ! : ℕ) : ℚ_[p])‖ := fun n => by
    obtain ⟨w, hw⟩ : ∃ w, w = x ^ (n !) - 1 := ⟨_, rfl⟩
    have hN : ((n ! : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    have hN' : 0 < ‖((n ! : ℕ) : ℚ_[p])‖ := norm_pos_iff.2 hN
    have wle : ‖w‖ ≤ ‖((n ! : ℕ) : ℚ_[p])‖ * r := hw ▸ f2 n
    have N1 : ‖((n ! : ℕ) : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
    have wp : ‖w‖ ≤ (p : ℝ)⁻¹ := wle.trans ((mul_le_of_le_one_left r0 N1).trans rp)
    have hx : x ^ ((n + 1)!) = (1 + w) ^ (n + 1) := by
      rw [hw, Nat.factorial_succ, show (n + 1) * n ! = n ! * (n + 1) from Nat.mul_comm _ _, pow_mul]; ring
    have h1 : ((n + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have e : a (n + 1) - a n = (((1 + w) ^ (n + 1) - 1) / ((n + 1 : ℕ) : ℚ_[p]) - w) / ((n ! : ℕ) : ℚ_[p]) := by
      show (x ^ ((n + 1)!) - 1) / (((n + 1)! : ℕ) : ℚ_[p]) - (x ^ (n !) - 1) / ((n ! : ℕ) : ℚ_[p]) = _
      rw [hx, Nat.factorial_succ, Nat.cast_mul, ← hw]
      field_simp
    rw [e, norm_div, div_le_iff₀ hN']
    calc _ ≤ 2 * p * ‖w‖ ^ 2 := binom_bd w wp (n + 1) (Nat.succ_pos n)
      _ ≤ 2 * p * (‖((n ! : ℕ) : ℚ_[p])‖ * r) ^ 2 := by gcongr
      _ = 2 * p * r ^ 2 * ‖((n ! : ℕ) : ℚ_[p])‖ * ‖((n ! : ℕ) : ℚ_[p])‖ := by ring
  have f4 : Tendsto (fun n => a (n + 1) - a n) atTop (𝓝 0) := by
    refine squeeze_zero_norm f3 ?_
    simpa using (fact_norm_tendsto (p := p)).const_mul (2 * p * r ^ 2)
  have sm : Summable (fun n => a (n + 1) - a n) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (by rwa [Nat.cofinite_eq_atTop])
  have f5 : Tendsto a atTop (𝓝 (a 0 + ∑' n, (a (n + 1) - a n))) := by
    have t := sm.hasSum.tendsto_sum_nat
    have e : ∀ n, ∑ i ∈ Finset.range n, (a (i + 1) - a i) = a n - a 0 := fun n => Finset.sum_range_sub a n
    simp only [e] at t
    have t2 := t.const_add (a 0)
    simpa using t2
  have f6 : ArtinSoluble.P.padicLogarithm x = a 0 + ∑' n, (a (n + 1) - a n) := by
    unfold ArtinSoluble.P.padicLogarithm; exact f5.limUnder_eq
  have f7 : ‖(a 0 + ∑' n, (a (n + 1) - a n)) - u‖ ≤ 2 * p * r ^ 2 :=
    le_of_tendsto' ((f5.sub_const u).norm) f1
  rw [← f6, h, zero_sub, norm_neg, ← hrr] at f7
  by_contra hx
  have : 0 < r := hrr ▸ norm_pos_iff.2 (hu ▸ sub_ne_zero.2 hx)
  nlinarith

end ArtinGaloisProofs.ctr
