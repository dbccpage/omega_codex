import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WhittakerProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.DirichletAnalysis.Factorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.DirichletAnalysis.ZeroCounting

open Filter Complex Set Metric Topology
open scoped ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Proofs₂.EntireQuotientFiniteOrder

theorem low (g : ℂ → ℂ) (s : ℂ) (R K : ℝ) (hR : 0 < R) (hK : 0 < K)
    (hgd : DifferentiableOn ℂ g (ball s R)) (hne : ∀ w ∈ ball s R, g w ≠ 0)
    (hbd : ∀ w ∈ ball s R, ‖g w‖ ≤ ‖g s‖ * Real.exp K) (w : ℂ) (hw : ‖w - s‖ ≤ R / 2) :
    ‖g s‖ * Real.exp (-(2 * K)) ≤ ‖g w‖ := by
  have hsb : s ∈ ball s R := mem_ball_self hR
  have han : AnalyticOnNhd ℂ g (ball s R) := hgd.analyticOnNhd isOpen_ball
  have hLd : DifferentiableOn ℂ (logDeriv g) (ball s R) := by
    intro w hw
    have : AnalyticAt ℂ (fun x => deriv g x / g x) w := (han w hw).deriv.div (han w hw) (hne w hw)
    exact this.differentiableAt.differentiableWithinAt
  obtain ⟨h, hs0, hh⟩ := (hLd.isExactOn_ball).with_val_at s 0
  have hhd : DifferentiableOn ℂ h (ball s R) := fun x hx => (hh x hx).differentiableAt.differentiableWithinAt
  have hφ : ∀ x ∈ ball s R, HasDerivAt (fun w => g w * Complex.exp (-h w)) 0 x := by
    intro x hx
    have h1 : HasDerivAt g (deriv g x) x := ((han x hx).differentiableAt).hasDerivAt
    have h2 : HasDerivAt (fun w => Complex.exp (-h w)) (Complex.exp (-h x) * -(logDeriv g x)) x :=
      ((hh x hx).neg).cexp
    have h3 : HasDerivAt (fun w => g w * Complex.exp (-h w))
        (deriv g x * Complex.exp (-h x) + g x * (Complex.exp (-h x) * -(logDeriv g x))) x := h1.mul h2
    have h4 : deriv g x * Complex.exp (-h x) + g x * (Complex.exp (-h x) * -(logDeriv g x)) = 0 := by
      rw [logDeriv_apply]
      field_simp [hne x hx]
      ring
    rwa [h4] at h3
  obtain ⟨a, ha⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball s R).isPreconnected
    (fun x hx => (hφ x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hφ x hx).deriv)
  have hexp : ∀ x ∈ ball s R, g x = g s * Complex.exp (h x) := by
    intro x hx
    have e1 := ha x hx
    have e2 := ha s hsb
    rw [hs0, neg_zero, Complex.exp_zero, mul_one] at e2
    rw [← e2] at e1
    calc g x = g x * Complex.exp (-h x) * Complex.exp (h x) := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = g s * Complex.exp (h x) := by rw [e1]
  have hre : ∀ x ∈ ball s R, (h x).re ≤ K := by
    intro x hx
    have hgs : 0 < ‖g s‖ := norm_pos_iff.mpr (hne s hsb)
    have e := hbd x hx
    rw [hexp x hx, norm_mul, Complex.norm_exp] at e
    have : Real.exp (h x).re ≤ Real.exp K := le_of_mul_le_mul_left e hgs
    exact Real.exp_le_exp.mp this
  let f : ℂ → ℂ := fun z => h (s + z)
  have hmap : MapsTo (fun z : ℂ => s + z) (ball (0 : ℂ) R) (ball s R) := by
    intro z hz
    simpa [mem_ball, dist_eq_norm] using hz
  have hfd : DifferentiableOn ℂ f (ball 0 R) :=
    hhd.comp ((differentiable_const s).add differentiable_id).differentiableOn hmap
  have hf1 : MapsTo f (ball 0 R) {z | z.re ≤ K} := fun z hz => hre _ (hmap hz)
  have hf0 : f 0 = 0 := by simp [f, hs0]

  have hzb : w - s ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; linarith
  have hwb : w ∈ ball s R := by
    rw [mem_ball, dist_eq_norm]; linarith
  have e := Complex.borelCaratheodory_zero hK hfd hf1 hR hzb hf0
  have hfz : f (w - s) = h w := by simp [f]
  rw [hfz] at e
  have e2 : ‖h w‖ ≤ 2 * K := by
    refine e.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - s)]
  rw [hexp w hwb, norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have := Complex.abs_re_le_norm (h w)
  have := neg_abs_le (h w).re
  linarith

theorem norm_le_on_closedBall_of_sphere (F : ℂ → ℂ) (hF : Differentiable ℂ F) (c : ℂ) (r B : ℝ) (hr : 0 < r)
    (hB : ∀ w ∈ sphere c r, ‖F w‖ ≤ B) (z : ℂ) (hz : z ∈ closedBall c r) : ‖F z‖ ≤ B := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c r) isBounded_ball
    hF.diffContOnCl (fun w hw => hB w ?_) ?_
  · rwa [frontier_ball c hr.ne'] at hw
  · rwa [closure_ball c hr.ne']

def ph (c a w : ℂ) : ℂ := if 1 ≤ ‖a - c‖ then w - a else 1 - conj (a - c) * (w - c)

theorem differentiable_ph (c a : ℂ) : Differentiable ℂ (ph c a) := by
  unfold ph
  split_ifs <;> fun_prop

theorem auxiliary_map_property (c a : ℂ) : 1 ≤ ‖ph c a c‖ := by
  unfold ph
  split_ifs with h
  · rwa [norm_sub_rev]
  · simp

theorem norm_ph_eq_norm_sub (c a w : ℂ) (hw : ‖w - c‖ = 1) : ‖ph c a w‖ = ‖w - a‖ := by
  unfold ph
  split_ifs with h
  · rfl
  · have h1 : conj (w - c) * (w - c) = 1 := by rw [Complex.conj_mul', hw]; simp
    have h2 : 1 - conj (a - c) * (w - c) = (w - c) * conj ((w - c) - (a - c)) := by
      rw [map_sub conj (w - c)]; linear_combination (-1) * h1
    rw [h2, norm_mul, hw, one_mul, Complex.norm_conj]
    congr 1; ring

theorem norm_center_le_of_monic_mul_sphere (F : ℂ → ℂ) (hF : Differentiable ℂ F) (c : ℂ) (T : Finset ℂ) (n : ℂ → ℕ) (B : ℝ)
    (hB : ∀ w ∈ sphere c 1, ‖F w * ∏ ρ ∈ T, (w - ρ) ^ n ρ‖ ≤ B) : ‖F c‖ ≤ B := by
  have hd : Differentiable ℂ fun w => F w * ∏ ρ ∈ T, (ph c ρ w) ^ n ρ := by
    refine hF.mul ?_
    have : ∀ ρ ∈ T, Differentiable ℂ fun w => (ph c ρ w) ^ n ρ := fun ρ _ => (differentiable_ph c ρ).pow _
    exact Differentiable.fun_finsetProd this
  have h1 := norm_le_on_closedBall_of_sphere _ hd c 1 B one_pos (fun w hw => by
    have hw1 : ‖w - c‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hw
    have := hB w hw
    rw [norm_mul, norm_prod] at this ⊢
    simp only [norm_pow] at this ⊢
    simpa only [norm_ph_eq_norm_sub c _ w hw1] using this) c (mem_closedBall_self zero_le_one)
  rw [norm_mul, norm_prod] at h1
  have h2 : (1 : ℝ) ≤ ∏ ρ ∈ T, ‖(ph c ρ c) ^ n ρ‖ := by
    have := Finset.prod_le_prod₀ (s := T) (f := fun _ => (1 : ℝ)) (g := fun ρ => ‖(ph c ρ c) ^ n ρ‖)
      (fun _ _ => zero_le_one) (fun ρ _ => by rw [norm_pow]; exact one_le_pow₀ (auxiliary_map_property c ρ))
    simpa using this
  calc ‖F c‖ = ‖F c‖ * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ B := h1

end GeneralLinearForms.Proofs₂.EntireQuotientFiniteOrder
