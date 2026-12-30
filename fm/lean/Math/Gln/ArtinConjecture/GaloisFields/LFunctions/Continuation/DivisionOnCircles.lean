import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.IndependenceSymmetry
set_option autoImplicit false
open Complex Filter Topology Metric
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContinuationQuotient
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.HankelTransformContinuation
open ArtinGaloisProofs.ClearingLinearPolynomial (g two_le_place_norm norm_npow)

variable {B : Places}

theorem off_empty (a : B.P → ℂ) : off ∅ a = a := by funext p; simp [off]

theorem D_g (hb : ∀ p : B.P, bar (bar p) = p) (a a' : B.P → ℂ) (z : ℂ) :
    D (sh a z) (st a') = exp (∑' p, g a a' z p) := by
  unfold D pr
  refine congrArg exp (tsum_congr fun p => ?_)
  simp [sh, st, g, hb p]

def sq2 (a : B.P → ℂ) (x : ℝ) (p : B.P) : ℝ := ‖sh a ((x / 2 : ℝ) : ℂ) p‖ ^ 2

def SumAt (a : B.P → ℂ) : Prop := ∀ x > (0 : ℝ), Summable fun p => ‖sh a x p‖ ^ 2

theorem SumAt.sq2 {a : B.P → ℂ} (ha : SumAt a) {x : ℝ} (hx : 0 < x) : Summable (sq2 a x) :=
  ha _ (by linarith)

theorem norm_g (h : B.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) {x : ℝ} {z : ℂ} (hz : x ≤ z.re) (p : B.P) :
    ‖g a a' z p‖ ≤ (sq2 a x p + sq2 a' x p) / 2 := by
  have hn : (1 : ℝ) ≤ nm p := by have := two_le_place_norm h p; exact_mod_cast (by omega : 1 ≤ nm p)
  have e : ∀ b : B.P → ℂ, ‖sh b ((x / 2 : ℝ) : ℂ) p‖ = ‖b p‖ * (nm p : ℝ) ^ (-(x / 2)) := fun b => by
    simp only [sh, norm_mul, norm_npow h, Complex.ofReal_re]
  rw [sq2, sq2, e, e, g, norm_mul, norm_mul, norm_npow h, Complex.norm_conj]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hz)) (norm_nonneg _)) (norm_nonneg _)) ?_
  rw [show (-x) = -(x / 2) + -(x / 2) by ring, Real.rpow_add (by linarith)]
  linear_combination (1 / 2 : ℝ) * two_mul_le_add_sq (‖a p‖ * (nm p : ℝ) ^ (-(x / 2))) (‖a' p‖ * (nm p : ℝ) ^ (-(x / 2)))

theorem summable_g (h : B.HasBoundedNormMultiplicity) {a a' : B.P → ℂ} (ha : SumAt a) (ha' : SumAt a') {z : ℂ} (hz : 0 < z.re) :
    Summable (g a a' z) :=
  Summable.of_norm_bounded (((ha.sq2 hz).add (ha'.sq2 hz)).div_const 2) fun p => norm_g h a a' le_rfl p

theorem analytic_D (h : B.HasBoundedNormMultiplicity) (hb : ∀ p : B.P, bar (bar p) = p) {a a' : B.P → ℂ} (ha : SumAt a) (ha' : SumAt a')
    {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ (fun w => D (sh a w) (st a')) z := by
  have ho : IsOpen {w : ℂ | z.re / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hE : AnalyticOnNhd ℂ (fun w => ∑' p, g a a' w p) {w : ℂ | z.re / 2 < w.re} := by
    refine (Complex.differentiableOn_tsum_of_summable_norm
      (((ha.sq2 (half_pos hz)).add (ha'.sq2 (half_pos hz))).div_const 2) (fun p => ?_) ho
      (fun p w hw => norm_g h a a' (le_of_lt hw) p)).analyticOnNhd ho
    have hq : (nm p : ℂ) ≠ 0 := by
      have := two_le_place_norm h p; exact_mod_cast (by omega : nm p ≠ 0)
    unfold g
    exact (((differentiable_id.neg.const_cpow (Or.inl hq)).const_mul _).mul_const _).differentiableOn
  exact ((hE z (by show z.re / 2 < z.re; linarith)).cexp).congr (Eventually.of_forall fun w => (D_g hb a a' w).symm)

theorem norm_D (h : B.HasBoundedNormMultiplicity) (hb : ∀ p : B.P, bar (bar p) = p) {a a' : B.P → ℂ} (ha : SumAt a) (ha' : SumAt a')
    {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : x ≤ z.re) :
    ‖D (sh a z) (st a')‖ ≤ Real.exp (∑' p, sq2 a x p) + Real.exp (∑' p, sq2 a' x p) := by
  rw [D_g hb]
  refine (Complex.norm_exp_le_exp_norm _).trans ?_
  have hs := ((ha.sq2 hx).hasSum.add (ha'.sq2 hx).hasSum).div_const 2
  refine (Real.exp_le_exp.2 (tsum_of_norm_bounded hs (norm_g h a a' hz))).trans ?_
  rcases le_total (∑' p, sq2 a x p) (∑' p, sq2 a' x p) with h1 | h1
  · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem norm_D_diag (h : B.HasBoundedNormMultiplicity) (hb : ∀ p : B.P, bar (bar p) = p) (a : B.P → ℂ) (x : ℝ) :
    ‖D (sh a (x : ℂ)) (st a)‖ = Real.exp (∑' p, sq2 a x p) := by
  have e : ∀ p, g a a (x : ℂ) p = ((sq2 a x p : ℝ) : ℂ) := fun p => by
    have hn : (0 : ℝ) < nm p := by have := two_le_place_norm h p; exact_mod_cast (by omega : 0 < nm p)
    rw [g, sq2, sh, norm_mul, norm_npow h, Complex.ofReal_re, mul_pow, mul_right_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Real.rpow_natCast ((nm p : ℝ) ^ (-(x / 2))) 2, ← Real.rpow_mul hn.le,
      show (-(x / 2) * ((2 : ℕ) : ℝ)) = -x by push_cast; ring, Complex.ofReal_mul,
      Complex.ofReal_cpow hn.le]
    simp
  rw [D_g hb, tsum_congr e, ← Complex.ofReal_tsum, Complex.norm_exp, Complex.ofReal_re]

theorem div_one (ζ : ℂ) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) : ∃ k : ℝ, 0 ≤ k ∧
    ∀ (H : ℂ → ℂ) (z : ℂ) (M : ℝ), -1 ≤ z.re → AnalyticOnNhd ℂ H (closedBall z (2 * r)) →
      (∀ x ∈ closedBall z (2 * r), ‖H x * (exp x - ζ)‖ ≤ M) → ‖H z‖ ≤ k * M := by
  by_cases hζ : ζ = 0
  · refine ⟨Real.exp 1, (Real.exp_pos _).le, fun H z M hz _ hM => ?_⟩
    have h1 := hM z (mem_closedBall_self (by linarith))
    rw [hζ, sub_zero, norm_mul, Complex.norm_exp] at h1
    have h2 : ‖H z‖ * (Real.exp z.re * Real.exp 1) ≤ M * Real.exp 1 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h3 : 1 ≤ Real.exp z.re * Real.exp 1 := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖H z‖ = ‖H z‖ * 1 := (mul_one _).symm
      _ ≤ ‖H z‖ * (Real.exp z.re * Real.exp 1) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ ≤ _ := h2.trans_eq (mul_comm _ _)
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hd : 0 < ‖ζ‖ * (r / 3) := by positivity
  refine ⟨1 / (‖ζ‖ * (r / 3)), by positivity, fun H z M hz hH hM => ?_⟩
  have key : ∀ x ∈ closedBall z (2 * r), ‖ζ‖ * (r / 3) ≤ ‖exp x - ζ‖ → ‖H x‖ ≤ 1 / (‖ζ‖ * (r / 3)) * M := by
    intro x hx hl
    have h1 := hM x hx
    rw [norm_mul] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hd]
    exact (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans h1
  have split : ∀ x, ‖exp x - ζ‖ = ‖ζ‖ * ‖exp x / ζ - 1‖ := fun x => by
    rw [← norm_mul, mul_sub, mul_div_cancel₀ _ hζ, mul_one]
  by_cases hc : r / 3 ≤ ‖exp z / ζ - 1‖
  · exact key z (mem_closedBall_self (by linarith)) (by rw [split]; exact mul_le_mul_of_nonneg_left hc hn.le)
  push Not at hc
  set u : ℂ := exp z / ζ - 1 with hu
  have h1u : (1 : ℂ) + u ≠ 0 := by
    rw [hu, add_sub_cancel]; exact div_ne_zero (Complex.exp_ne_zero _) hζ
  have hw : ‖Complex.log (1 + u)‖ ≤ r / 2 :=
    (Complex.norm_log_one_add_half_le_self (by linarith)).trans (by linarith)
  set z₀ : ℂ := z - Complex.log (1 + u) with hz₀
  have he : exp z₀ = ζ := by
    rw [hz₀, Complex.exp_sub, Complex.exp_log h1u, hu, add_sub_cancel]
    field_simp
  have hmem : z ∈ closedBall z₀ r := by
    rw [mem_closedBall, dist_eq_norm, hz₀, sub_sub_cancel]; linarith
  have hsub : closedBall z₀ r ⊆ closedBall z (2 * r) :=
    closedBall_subset_closedBall' (by rw [dist_eq_norm, hz₀, sub_sub_cancel_left, norm_neg]; linarith)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball z₀ r) isBounded_ball ?_ ?_ (by rw [closure_ball z₀ hr.ne']; exact hmem)
  · exact ((hH.mono hsub).differentiableOn).diffContOnCl_ball subset_rfl
  · intro x hx
    rw [frontier_ball z₀ hr.ne', mem_sphere, dist_eq_norm] at hx
    have hx' : x ∈ closedBall z₀ r := by rw [mem_closedBall, dist_eq_norm, hx]
    refine key x (hsub hx') ?_
    rw [split]
    refine mul_le_mul_of_nonneg_left ?_ hn.le
    have e : exp x / ζ = exp (x - z₀) := by rw [Complex.exp_sub, he]
    rw [e]
    have h1 := Complex.norm_exp_sub_one_sub_id_le (x := x - z₀) (by linarith)
    have h2 := norm_sub_norm_le (x - z₀) (exp (x - z₀) - 1)
    rw [norm_sub_rev (x - z₀) (exp (x - z₀) - 1)] at h2
    rw [hx] at h1 h2
    nlinarith

theorem div_many (s : Multiset ℂ) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) : ∃ k : ℝ, 0 ≤ k ∧
    ∀ (H : ℂ → ℂ) (z : ℂ) (M : ℝ), -1 + 2 * r * s.card ≤ z.re → AnalyticOnNhd ℂ H (closedBall z (2 * r * s.card)) →
      (∀ x ∈ closedBall z (2 * r * s.card), ‖H x * (s.map fun ζ => exp x - ζ).prod‖ ≤ M) → ‖H z‖ ≤ k * M := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨1, zero_le_one, fun H z M _ _ hM => ?_⟩
    simpa using hM z (mem_closedBall_self (by simp))
  | cons a s ih =>
    obtain ⟨k, hk, hK⟩ := ih
    obtain ⟨l, hl, hL⟩ := div_one a hr hr2
    refine ⟨l * k, mul_nonneg hl hk, fun H z M hz hH hM => ?_⟩
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons, Multiset.prod_cons] at hz hH hM
    have hc : (0 : ℝ) ≤ 2 * r * s.card := by positivity
    rw [mul_assoc]
    refine hL H z _ (by linarith) (hH.mono (closedBall_subset_closedBall (by linarith))) fun x hx => ?_
    rw [mem_closedBall] at hx
    have hsub : closedBall x (2 * r * s.card) ⊆ closedBall z (2 * r * (s.card + 1)) :=
      closedBall_subset_closedBall' (by linarith)
    refine hK (fun y => H y * (exp y - a)) x M ?_ ?_ fun y hy => ?_
    · have h1 := (Complex.abs_re_le_norm (x - z)).trans_eq (dist_eq_norm x z).symm
      rw [Complex.sub_re, abs_le] at h1
      linarith [h1.1]
    · exact (hH.mono hsub).mul fun y _ => analyticAt_cexp.sub analyticAt_const
    · show ‖H y * (exp y - a) * _‖ ≤ M
      rw [mul_assoc]
      exact hM y (hsub hy)

end ArtinGaloisProofs.ContinuationQuotient
