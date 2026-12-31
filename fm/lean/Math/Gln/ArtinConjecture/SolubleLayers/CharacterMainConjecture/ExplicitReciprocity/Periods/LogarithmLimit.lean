import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Polydisc
open Filter Topology
open scoped Nat
namespace ArtinSoluble.C.Rec.ReciprocityPeriods
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_nat (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']

theorem one_le_mul_norm {n : ℕ} (h : n ≠ 0) : 1 ≤ ‖(n : ℂ_[p])‖ * n := by
  rw [norm_nat, Padic.norm_eq_zpow_neg_valuation (by simpa), Padic.valuation_natCast, zpow_neg, zpow_natCast,
    one_le_inv_mul₀ (pow_pos (mod_cast hp.out.pos) _)]
  exact_mod_cast Nat.le_of_dvd h.bot_lt (pow_padicValNat_dvd (p := p))

theorem tendsto_factorial : Tendsto (fun n : ℕ => ‖(n ! : ℂ_[p])‖) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε e => by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one e (Padic.norm_p_lt_one (p := p))
  filter_upwards [eventually_ge_atTop (p ^ m)] with n hn
  obtain ⟨c, h⟩ := Nat.dvd_factorial (pow_pos hp.out.pos m) hn
  rw [dist_zero_right, norm_norm, norm_nat, h, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ c)).trans_lt hm

theorem log_norm_pow_sub_one_div_sub_le_sq {B : ℝ} (h0 : 0 < B) (h1 : B < 1) : ∃ C ≥ 0, ∀ u : ℂ_[p], ‖u - 1‖ ≤ B → ∀ M : ℕ, M ≠ 0 →
    ‖(u ^ M - 1) / M - (u - 1)‖ ≤ C * ‖u - 1‖ ^ 2 := by
  obtain ⟨C, hC⟩ := ((tendsto_self_mul_const_pow_of_lt_one h0.le h1).add ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul 2)).bddAbove_range
  have hC : ∀ i : ℕ, (i + 2 : ℕ) * B ^ i ≤ C := fun i => hC ⟨i, by push_cast; ring⟩
  have C0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  refine ⟨C, C0, fun u hu M hM => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, t + 1 = u := ⟨_, sub_add_cancel u 1⟩
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hM
  rw [add_sub_cancel_right] at hu ⊢
  have M0 : ((M + 1 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [add_pow, Finset.sum_range_succ', one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right, zero_add, pow_one,
    Nat.choose_one_right, add_div, mul_div_cancel_right₀ _ M0, Finset.sum_div]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  have : ‖(((M + 1).choose (i + 2) : ℕ) : ℂ_[p]) / (M + 1 : ℕ)‖ ≤ (i + 2 : ℕ) := by
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_mul_norm (p := p) (n := i + 2) (by omega))).trans ?_
    rw [← mul_assoc, ← norm_mul, div_mul_eq_mul_div, ← Nat.cast_mul, ← Nat.add_one_mul_choose_eq, Nat.cast_mul, mul_div_cancel_left₀ _ M0]
    exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)
  rw [mul_div_assoc, mul_comm, norm_mul, norm_pow, pow_add _ i 2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_trans (by gcongr) (hC i)) (by positivity)

theorem tendstoUniformlyOn_padicLog {B : ℝ} (h1 : B < 1) :
    TendstoUniformlyOn (fun (n : ℕ) (u : ℂ_[p]) => (u ^ (n !) - 1) / n !) P.padicLogarithm atTop {u | ‖u - 1‖ ≤ B} := by
  wlog h0 : 0 < B generalizing B
  · exact (this (B := 1 / 2) (by norm_num) (by norm_num)).mono fun u (h : ‖u - 1‖ ≤ B) => show ‖u - 1‖ ≤ 1 / 2 by linarith
  suffices c : UniformCauchySeqOn (fun (n : ℕ) (u : ℂ_[p]) => (u ^ (n !) - 1) / n !) atTop {u | ‖u - 1‖ ≤ B} from
    c.tendstoUniformlyOn_of_tendsto fun u h => (c.cauchySeq h).tendsto_limUnder
  obtain ⟨C, C0, h⟩ := log_norm_pow_sub_one_div_sub_le_sq (p := p) h0 h1
  refine Metric.uniformCauchySeqOn_iff.2 fun ε e => ?_
  obtain ⟨N, a, b⟩ := ((((tendsto_factorial (p := p)).const_mul (C * B ^ 2 + B)).eventually_le_const (u := B) (by simpa)).and
    (((tendsto_factorial (p := p)).const_mul (C * (C * B ^ 2 + B) ^ 2)).eventually_lt_const (u := ε) (by simpa))).exists
  suffices ∀ n ≥ N, ∀ u : ℂ_[p], ‖u - 1‖ ≤ B → dist ((u ^ (n !) - 1) / n !) ((u ^ (N !) - 1) / N !) < ε from
    ⟨N, fun m hm n hn u hu => (dist_triangle_max _ _ _).trans_lt (max_lt (this m hm u hu) (by rw [dist_comm]; exact this n hn u hu))⟩
  intro n hn u hu
  obtain ⟨M, hM⟩ := Nat.factorial_dvd_factorial hn
  have N0 : 0 < ‖(N ! : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 N.factorial_ne_zero)
  have l : ‖u ^ (N !) - 1‖ ≤ (C * B ^ 2 + B) * ‖(N ! : ℂ_[p])‖ := by
    rw [← div_le_iff₀ N0, ← norm_div]
    exact (norm_le_norm_sub_add _ (u - 1)).trans (add_le_add ((h u hu _ N.factorial_ne_zero).trans (by gcongr)) hu)
  refine lt_of_le_of_lt ?_ b
  rw [dist_eq_norm, hM, pow_mul, Nat.cast_mul, div_mul_eq_div_div_swap, ← sub_div, norm_div, div_le_iff₀ N0]
  refine (h _ (l.trans a) M (right_ne_zero_of_mul (hM ▸ n.factorial_ne_zero))).trans ?_
  grw [l]; exact le_of_eq (by ring)

end ArtinSoluble.C.Rec.ReciprocityPeriods
