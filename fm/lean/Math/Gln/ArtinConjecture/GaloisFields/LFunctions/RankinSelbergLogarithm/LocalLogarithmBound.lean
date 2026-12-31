import Mathlib
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.i3

def LocalFactorLog (S : Multiset ℂ) (N : ℕ) (z : ℂ) : ℂ := (S.map fun κ => -Complex.log (1 - κ * (N : ℂ) ^ (-(1 + z)))).sum

theorem norm_x {κ : ℂ} {N : ℕ} (hN : 1 < N) {c : ℝ} (hκ : ‖κ‖ ≤ (N : ℝ) ^ (1 - 2 * c)) (z : ℂ) :
    ‖κ * (N : ℂ) ^ (-(1 + z))‖ ≤ (N : ℝ) ^ (-2 * c - z.re) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
  have : (N : ℝ) ^ (-2 * c - z.re) = (N : ℝ) ^ (1 - 2 * c) * (N : ℝ) ^ ((-(1 + z)).re) := by
    rw [← Real.rpow_add hN0]; congr 1; simp; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hκ (by positivity)

theorem x_lt_one {κ : ℂ} {N : ℕ} (hN : 1 < N) {c : ℝ} (hκ : ‖κ‖ ≤ (N : ℝ) ^ (1 - 2 * c)) {z : ℂ}
    (hz : -2 * c < z.re) : ‖κ * (N : ℂ) ^ (-(1 + z))‖ < 1 := by
  refine (norm_x hN hκ z).trans_lt ?_
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hN) (by linarith)

theorem x_le_y {κ : ℂ} {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c) (hκ : ‖κ‖ ≤ (N : ℝ) ^ (1 - 2 * c)) {z : ℂ}
    (hz : -c ≤ z.re) : ‖κ * (N : ℂ) ^ (-(1 + z))‖ ≤ (2 : ℝ) ^ (-c) := by
  refine (norm_x (by omega) hκ z).trans ?_
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  calc (N : ℝ) ^ (-2 * c - z.re) ≤ (N : ℝ) ^ (-c) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ (2 : ℝ) ^ (-c) := Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)

theorem differentiableOn_Lg (S : Multiset ℂ) {N : ℕ} (hN : 1 < N) {c : ℝ} (hS : ∀ κ ∈ S, ‖κ‖ ≤ (N : ℝ) ^ (1 - 2 * c)) :
    DifferentiableOn ℂ (LocalFactorLog S N) {z | -2 * c < z.re} := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  induction S using Multiset.induction_on with
  | empty =>
    have e : LocalFactorLog 0 N = fun _ => 0 := by funext z; simp [LocalFactorLog]
    rw [e]; exact differentiableOn_const 0
  | cons κ S ih =>
    have e : LocalFactorLog (κ ::ₘ S) N = fun z => -Complex.log (1 - κ * (N : ℂ) ^ (-(1 + z))) + LocalFactorLog S N z := by
      funext z; simp [LocalFactorLog]
    rw [e]
    refine DifferentiableOn.add ?_ (ih fun x hx => hS x (Multiset.mem_cons_of_mem hx))
    intro z hz
    have hx := x_lt_one hN (hS κ (Multiset.mem_cons_self κ S)) hz
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.neg (DifferentiableAt.clog ?_ ?_)
    · refine (differentiableAt_const _).sub ((differentiableAt_const _).mul ?_)
      exact ((differentiableAt_const _).add differentiableAt_id).neg.const_cpow (Or.inl hN0)
    · refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      rw [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm (κ * (N : ℂ) ^ (-(1 + z)))]

theorem re_log_bd {x : ℂ} {y : ℝ} (hy : y < 1) (hx : ‖x‖ ≤ y) :
    |(-Complex.log (1 - x)).re| ≤ -Real.log (1 - y) := by
  have hy0 : 0 ≤ y := (norm_nonneg x).trans hx
  rw [Complex.neg_re, Complex.log_re, abs_neg]
  have h1 : 1 - y ≤ ‖1 - x‖ := by
    have := norm_sub_norm_le (1 : ℂ) x; rw [norm_one] at this; linarith
  have h2 : ‖1 - x‖ ≤ 1 + y := by
    have := norm_sub_le (1 : ℂ) x; rw [norm_one] at this; linarith
  have hp : 0 < 1 - y := by linarith
  have a1 : Real.log (1 - y) ≤ Real.log ‖1 - x‖ := Real.log_le_log hp h1
  have a2 : Real.log ‖1 - x‖ ≤ Real.log (1 + y) := Real.log_le_log (by linarith) h2
  have a3 : Real.log (1 + y) ≤ y := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + y by linarith)]
  have a4 : Real.log (1 - y) ≤ -y := by linarith [Real.log_le_sub_one_of_pos hp]
  rw [abs_le]; constructor <;> linarith

theorem abs_re_Lg_le (S : Multiset ℂ) {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c)
    (hS : ∀ κ ∈ S, ‖κ‖ ≤ (N : ℝ) ^ (1 - 2 * c)) {z : ℂ} (hz : -c ≤ z.re) :
    |(LocalFactorLog S N z).re| ≤ S.card * -Real.log (1 - (2 : ℝ) ^ (-c)) := by
  have hy : (2 : ℝ) ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  induction S using Multiset.induction_on with
  | empty => simp [LocalFactorLog]
  | cons κ S ih =>
    have e : LocalFactorLog (κ ::ₘ S) N z = -Complex.log (1 - κ * (N : ℂ) ^ (-(1 + z))) + LocalFactorLog S N z := by simp [LocalFactorLog]
    rw [e, Complex.add_re, Multiset.card_cons]
    have h1 := re_log_bd hy (x_le_y hN hc (hS κ (Multiset.mem_cons_self κ S)) hz)
    have h2 := ih fun x hx => hS x (Multiset.mem_cons_of_mem hx)
    push_cast
    calc _ ≤ |(-Complex.log (1 - κ * (N : ℂ) ^ (-(1 + z)))).re| + |(LocalFactorLog S N z).re| := abs_add_le _ _
      _ ≤ _ := by linarith

theorem norm_exp_Lg_bounds (S : Multiset ℂ) {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c)
    (hS : ∀ κ ∈ S, ‖κ‖ ≤ (N : ℝ) ^ (1 - 2 * c)) {z : ℂ} (hz : -c ≤ z.re) :
    ‖Complex.exp (LocalFactorLog S N z)‖ ≤ Real.exp (S.card * -Real.log (1 - (2 : ℝ) ^ (-c))) ∧
      ‖Complex.exp (LocalFactorLog S N z)‖⁻¹ ≤ Real.exp (S.card * -Real.log (1 - (2 : ℝ) ^ (-c))) := by
  have h := abs_le.1 (abs_re_Lg_le S hN hc hS hz)
  rw [Complex.norm_exp, ← Real.exp_neg]
  exact ⟨Real.exp_le_exp.2 h.2, Real.exp_le_exp.2 (by linarith)⟩

end ArtinGaloisProofs.i3
