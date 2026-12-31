import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PrincipalUnits.Basic

namespace AbsoluteGrothendieck.SecondMomentDistributions.U
open Finset Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def u_q (u : ℤ_[p]) (n : ℕ) : ℚ_[p] :=
  ((u ^ p ^ n - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ (n + 2)

theorem u_q_norm {u : ℤ_[p]} (hu : u ∈ U2 p) (n : ℕ) :
    ‖u_q u n‖ = (p : ℝ) ^ 2 * ‖u - 1‖ := by
  have hp0 : (p : ℝ) ≠ 0 := u_p_pos.ne'
  rw [u_q, norm_div, ← PadicInt.norm_def, u_norm_ppow_sub hu, Padic.norm_p_pow, zpow_neg,
    zpow_natCast]
  field_simp
  ring

theorem u_q_succ (u : ℤ_[p]) (n : ℕ) :
    u_q u (n + 1) - u_q u n =
      (((u ^ p ^ n) ^ p - 1 - (p : ℤ_[p]) * (u ^ p ^ n - 1) : ℤ_[p]) : ℚ_[p]) /
        (p : ℚ_[p]) ^ (n + 3) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold u_q
  rw [pow_succ p n, pow_mul]
  push_cast
  field_simp
  ring

theorem u_q_dist {u : ℤ_[p]} (hu : u ∈ U2 p) (n : ℕ) :
    dist (u_q u n) (u_q u (n + 1)) ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ n := by
  have hp0 : (p : ℝ) ≠ 0 := u_p_pos.ne'
  rw [dist_comm, dist_eq_norm, u_q_succ, norm_div, ← PadicInt.norm_def, Padic.norm_p_pow,
    zpow_neg, zpow_natCast, div_inv_eq_mul]
  have hw1 := u_norm_ppow_le hu n
  set w := u ^ p ^ n with hw
  have key : w ^ p - 1 - (p : ℤ_[p]) * (w - 1) = (w - 1) * ((∑ i ∈ range p, w ^ i) - p) := by
    rw [u_pow_sub_one_eq w p]; ring
  have hn : ‖w ^ p - 1 - (p : ℤ_[p]) * (w - 1)‖ ≤ ‖w - 1‖ * ‖w - 1‖ := by
    rw [key, norm_mul]
    exact mul_le_mul_of_nonneg_left (u_geom w p) (norm_nonneg _)
  have hA : ‖w - 1‖ * ‖w - 1‖ ≤ (((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ 2)⁻¹) ^ 2 := by
    rw [sq]; exact mul_le_mul hw1 hw1 (norm_nonneg _) (by positivity)
  calc ‖w ^ p - 1 - (p : ℤ_[p]) * (w - 1)‖ * (p : ℝ) ^ (n + 3)
      ≤ (((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ 2)⁻¹) ^ 2 * (p : ℝ) ^ (n + 3) :=
        mul_le_mul_of_nonneg_right (hn.trans hA) (by positivity)
    _ = (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ n := by simp only [inv_pow]; field_simp; ring

theorem u_q_cauchy {u : ℤ_[p]} (hu : u ∈ U2 p) : CauchySeq (u_q u) :=
  cauchySeq_of_le_geometric ((p : ℝ)⁻¹) ((p : ℝ)⁻¹) u_inv_lt_one (u_q_dist hu)

def principalUnitLogLimit (u : ℤ_[p]) : ℚ_[p] := limUnder atTop (u_q u)

theorem u_L_tendsto {u : ℤ_[p]} (hu : u ∈ U2 p) : Tendsto (u_q u) atTop (𝓝 (principalUnitLogLimit u)) :=
  (u_q_cauchy hu).tendsto_limUnder

theorem u_L_norm {u : ℤ_[p]} (hu : u ∈ U2 p) : ‖principalUnitLogLimit u‖ = (p : ℝ) ^ 2 * ‖u - 1‖ := by
  have h := (u_L_tendsto hu).norm
  simp only [u_q_norm hu] at h
  exact (tendsto_nhds_unique tendsto_const_nhds h).symm

theorem u_q_mul_sub (u v : ℤ_[p]) (n : ℕ) :
    u_q (u * v) n - u_q u n - u_q v n =
      (((u ^ p ^ n - 1) * (v ^ p ^ n - 1) : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ (n + 2) := by
  unfold u_q
  rw [mul_pow]
  push_cast
  ring

theorem u_L_mul {u v : ℤ_[p]} (hu : u ∈ U2 p) (hv : v ∈ U2 p) :
    principalUnitLogLimit (u * v) = principalUnitLogLimit u + principalUnitLogLimit v := by
  have hp0 : (p : ℝ) ≠ 0 := u_p_pos.ne'
  have h1 := ((u_L_tendsto (u_U2_mul hu hv)).sub (u_L_tendsto hu)).sub (u_L_tendsto hv)
  have h2 : Tendsto (fun n => u_q (u * v) n - u_q u n - u_q v n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ)⁻¹) ^ n)
      (fun n => ?_) ?_
    · rw [u_q_mul_sub, norm_div, ← PadicInt.norm_def, norm_mul, Padic.norm_p_pow, zpow_neg,
        zpow_natCast, div_inv_eq_mul]
      have hA := u_norm_ppow_le hu n
      have hB := u_norm_ppow_le hv n
      calc ‖u ^ p ^ n - 1‖ * ‖v ^ p ^ n - 1‖ * (p : ℝ) ^ (n + 2)
          ≤ (((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ 2)⁻¹) * (((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ 2)⁻¹) *
              (p : ℝ) ^ (n + 2) := by gcongr
        _ = ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ)⁻¹) ^ n := by simp only [inv_pow]; field_simp; ring
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        u_inv_lt_one).const_mul (((p : ℝ) ^ 2)⁻¹)
  have h3 := tendsto_nhds_unique h1 h2
  linear_combination h3

def principalUnitLog₂ (u : ℤ_[p]) : ℤ_[p] := if h : ‖principalUnitLogLimit u‖ ≤ 1 then (⟨principalUnitLogLimit u, h⟩ : ℤ_[p]) else 0

theorem u_L_le_one {u : ℤ_[p]} (hu : u ∈ U2 p) : ‖principalUnitLogLimit u‖ ≤ 1 := by
  rw [u_L_norm hu]
  calc (p : ℝ) ^ 2 * ‖u - 1‖ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2)⁻¹ := by
        gcongr; exact u_U2_le hu
    _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 u_p_pos.ne')

theorem coe_principalUnitLog {u : ℤ_[p]} (hu : u ∈ U2 p) : (principalUnitLog₂ u : ℚ_[p]) = principalUnitLogLimit u := by
  have e : principalUnitLog₂ u = (⟨principalUnitLogLimit u, u_L_le_one hu⟩ : ℤ_[p]) := dif_pos (u_L_le_one hu)
  rw [e]

theorem norm_principalUnitLog {u : ℤ_[p]} (hu : u ∈ U2 p) : ‖principalUnitLog₂ u‖ = (p : ℝ) ^ 2 * ‖u - 1‖ := by
  rw [PadicInt.norm_def, coe_principalUnitLog hu, u_L_norm hu]

theorem principalUnitLog_mul {u v : ℤ_[p]} (hu : u ∈ U2 p) (hv : v ∈ U2 p) :
    principalUnitLog₂ (u * v) = principalUnitLog₂ u + principalUnitLog₂ v := by
  apply PadicInt.ext
  rw [PadicInt.coe_add, coe_principalUnitLog (u_U2_mul hu hv), coe_principalUnitLog hu, coe_principalUnitLog hv, u_L_mul hu hv]

theorem principalUnitLog_one : principalUnitLog₂ (1 : ℤ_[p]) = 0 := by
  have h1 : (1 : ℤ_[p]) ∈ U2 p := by
    show ‖(1 : ℤ_[p]) - 1‖ ≤ _; rw [sub_self, norm_zero]; positivity
  have := norm_principalUnitLog h1
  rw [sub_self, norm_zero, mul_zero, norm_eq_zero] at this
  exact this

theorem principalUnitLog_pow {u : ℤ_[p]} (hu : u ∈ U2 p) (t : ℕ) : principalUnitLog₂ (u ^ t) = t * principalUnitLog₂ u := by
  induction t with
  | zero => simp [principalUnitLog_one]
  | succ t ih =>
    rw [pow_succ, principalUnitLog_mul (u_U2_pow hu t) hu, ih]
    push_cast; ring

theorem norm_principalUnitLog_sub {u v : ℤ_[p]} (hu : u ∈ U2 p) (hv : v ∈ U2 p) :
    ‖principalUnitLog₂ u - principalUnitLog₂ v‖ = (p : ℝ) ^ 2 * ‖u - v‖ := by
  have hv1 : ‖v‖ = 1 := by
    have h : ‖v - 1‖ < ‖(1 : ℤ_[p])‖ := by
      rw [norm_one]; exact (u_U2_le hv).trans_lt (by
        rw [inv_lt_one₀ (pow_pos u_p_pos 2)]; nlinarith [u_p_gt_one (p := p)])
    have := PadicInt.norm_add_eq_max_of_ne h.ne
    rwa [sub_add_cancel, max_eq_right h.le, norm_one] at this
  obtain ⟨b, hb⟩ := (PadicInt.isUnit_iff.2 hv1).exists_right_inv
  have hb1 : ‖b‖ = 1 := by
    have := congrArg norm hb
    rwa [norm_mul, hv1, one_mul, norm_one] at this
  have hw : b * u - 1 = b * (u - v) := by
    rw [mul_sub, mul_comm b v, hb]
  have hwn : ‖b * u - 1‖ = ‖u - v‖ := by rw [hw, norm_mul, hb1, one_mul]
  have huv : ‖u - v‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    have e : u - v = (u - 1) + -(v - 1) := by ring
    rw [e]
    exact (PadicInt.nonarchimedean _ _).trans (max_le hu (by rw [norm_neg]; exact hv))
  have hwU : b * u ∈ U2 p := by show ‖b * u - 1‖ ≤ _; rw [hwn]; exact huv
  have hvw : v * (b * u) = u := by rw [← mul_assoc, hb, one_mul]
  have hl := principalUnitLog_mul hv hwU
  rw [hvw] at hl
  rw [hl, add_sub_cancel_left, norm_principalUnitLog hwU, hwn]

variable (p) in
theorem u_U2_thm : U2_Cut p :=
  ⟨principalUnitLog₂, fun _ hu _ hv => principalUnitLog_mul hu hv, fun _ hu => norm_principalUnitLog hu,
    fun _ hu _ hv => norm_principalUnitLog_sub hu hv⟩

end
end AbsoluteGrothendieck.SecondMomentDistributions.U
