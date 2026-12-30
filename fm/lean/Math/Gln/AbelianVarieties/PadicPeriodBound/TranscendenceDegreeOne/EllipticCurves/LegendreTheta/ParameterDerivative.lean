import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreTheta.SigmaFromTheta
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.JacobiTheta.Analyticity

open Complex
open scoped Real
noncomputable section
namespace MumfordTateTateForms.LG

variable {τ : ℂ}
theorem jacobiTheta_higher_derivatives_at_zero (h : 0 < τ.im) : tH τ 2 2 0 = tH τ 2 0 0 * (-2 * thK τ - thW τ ^ 2) ∧ tH τ 3 2 0 = tH τ 3 0 0 * (-2 * thK τ - thT τ * thW τ ^ 2) ∧
    tH τ 0 3 0 = tH τ 0 1 0 * (-6 * thK τ - (1 + thT τ) * thW τ ^ 2) ∧ tH τ 1 4 0 = tH τ 1 0 0 * (12 * thK τ ^ 2 - 2 * thT τ * thW τ ^ 4) := by
  obtain ⟨a, b, c⟩ := jacobiTheta_null_ne_zero h
  have t := jacobiTheta_legendreThetaProperties h
  have ch := jacobiTheta_derivative_chain h
  obtain ⟨z0, z0', z⟩ := jacobiTheta_vanishing_at_zero (τ := τ)
  have z1 : tH τ 1 1 0 = 0 := z 0
  have z2 : tH τ 2 1 0 = 0 := z 1
  have q2 : tH τ 2 2 0 = tH τ 2 0 0 * (-2 * thK τ - thW τ ^ 2) := by
    simp only [thK, thW]; field_simp; linear_combination -t.q2
  have q3 : tH τ 3 2 0 = tH τ 3 0 0 * (-2 * thK τ - thT τ * thW τ ^ 2) := by
    simp only [thK, thW, thT]; field_simp; linear_combination -t.q3
  have m := fun i k j n v => (ch i k v).fun_mul (ch j n v)
  have s := fun i k v => (ch i k v).fun_pow 2
  have e1 : ∀ u, tH τ 1 0 0 * tH τ 3 0 0 * (tH τ 2 2 u * tH τ 0 0 u - tH τ 2 0 u * tH τ 0 2 u) =
      -(tH τ 0 1 0 * tH τ 2 0 0) * (tH τ 3 1 u * tH τ 1 0 u + tH τ 3 0 u * tH τ 1 1 u) := fun u => by
    linear_combination deriv_eq_of_hasDerivAt_of_eq (fun v => ((m 2 1 0 0 v).fun_sub (m 2 0 0 1 v)).const_mul _) (fun v => (m 3 0 1 0 v).const_mul _) t.w2 u
  have e2 := deriv_eq_of_hasDerivAt_of_eq (fun v => ((m 2 2 0 0 v).fun_sub (m 2 0 0 2 v)).const_mul _)
    (fun v => ((m 3 1 1 0 v).fun_add (m 3 0 1 1 v)).const_mul _) e1 0
  have e3 : ∀ u, tH τ 1 0 0 ^ 2 * (tH τ 1 0 u * tH τ 1 3 u - tH τ 1 1 u * tH τ 1 2 u) =
      2 * tH τ 1 0 0 * tH τ 1 2 0 * (tH τ 1 0 u * tH τ 1 1 u) + 2 * tH τ 0 1 0 ^ 2 * (tH τ 0 0 u * tH τ 0 1 u) := fun u => by
    have := deriv_eq_of_hasDerivAt_of_eq (fun v => ((m 1 0 1 2 v).fun_sub (s 1 1 v)).const_mul _)
      (fun v => ((s 1 0 v).const_mul _).fun_add ((s 0 0 v).const_mul _)) t.h1 u
    simp only [Nat.add_one_sub_one, pow_one, Nat.reduceAdd, Nat.cast_ofNat] at this
    linear_combination this
  have e4 := deriv_eq_of_hasDerivAt_of_eq (fun v => ((m 1 0 1 3 v).fun_sub (m 1 1 1 2 v)).const_mul _)
    (fun v => ((m 1 0 1 1 v).const_mul _).fun_add ((m 0 0 0 1 v).const_mul _)) e3 0
  simp only [Nat.reduceAdd, z0, z0', z1, z2] at e2 e4
  refine ⟨q2, q3, mul_left_cancel₀ (mul_ne_zero a (mul_ne_zero b c)) ?_, ?_⟩
  · have : tH τ 1 2 0 = tH τ 1 0 0 * (-2 * thK τ) := by rw [thK]; field_simp
    rw [q2, q3, this] at e2
    linear_combination -e2
  · simp only [thK, thW, thT]; field_simp; linear_combination 4 * e4
def thV (t : ℂ) : Fin 4 → ℂ := ![1 - t, 0, 1, t]
theorem hasDerivAt_theta_parameter (h : 0 < τ.im) : HasDerivAt thT (4 * thT τ * (thT τ - 1) * thW τ ^ 2 / (4 * π * I)) τ ∧
    HasDerivAt thW (thW τ * (-4 * thK τ - 2 * thT τ * thW τ ^ 2) / (4 * π * I)) τ ∧
    HasDerivAt thK ((-4 * thK τ ^ 2 + thT τ * thW τ ^ 4) / (4 * π * I)) τ ∧
    ∀ i, HasDerivAt (thC · i) (thC τ i * (2 * thK τ + thV (thT τ) i * thW τ ^ 2) / (4 * π * I)) τ := by
  obtain ⟨a, b, c⟩ := jacobiTheta_null_ne_zero h
  obtain ⟨q2, q3, q0, q1⟩ := jacobiTheta_higher_derivatives_at_zero h
  have q : tH τ 1 2 0 = tH τ 1 0 0 * (-2 * thK τ) := by rw [thK]; field_simp
  have d : ∀ i k, HasDerivAt (fun τ => tH τ i k 0) (tH τ i (k + 2) 0 / (4 * π * I)) τ := fun i k => thetaDeriv_heat_equation h
  generalize 4 * π * I = γ at *
  have c0 : HasDerivAt (thC · 0) (thC τ 0 * (2 * thK τ + thV (thT τ) 0 * thW τ ^ 2) / γ) τ := by
    convert (d 3 0).fun_div ((d 1 0).fun_mul (d 2 0)) (mul_ne_zero a b) using 1
    · rfl
    · simp only [zero_add, q, q2, q3, thC, thV, Matrix.cons_val, div_eq_mul_inv _ γ]; field_simp; ring
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · convert ((d 2 0).fun_pow 4).fun_neg.fun_div ((d 3 0).fun_pow 4) (pow_ne_zero 4 c) using 1
    · rfl
    · simp only [zero_add, q2, q3, div_eq_mul_inv _ γ]
      nth_rw 1 [thT]
      field_simp; ring
  · convert c0.fun_mul (d 0 1) using 1
    · rfl
    · simp only [Nat.reduceAdd, q0, thC, thV, Matrix.cons_val]
      nth_rw 1 [thW]
      ring
  · convert (d 1 2).fun_neg.fun_div ((d 1 0).const_mul 2) (mul_ne_zero two_ne_zero a) using 1
    · rfl
    · simp only [Nat.reduceAdd, q, q1, div_eq_mul_inv _ γ]; field_simp; ring
  · fin_cases i
    · exact c0
    · convert (d 1 0).fun_inv a using 1
      · rfl
      · simp [q, thC, thV, div_eq_mul_inv _ γ]; field_simp
    · convert (d 2 0).fun_inv b using 1
      · rfl
      · simp [q2, thC, thV, div_eq_mul_inv _ γ]; field_simp; ring
    · convert (d 3 0).fun_inv c using 1
      · rfl
      · simp [q3, thC, thV, div_eq_mul_inv _ γ]; field_simp; ring
theorem hasDerivAt_theta_periods (h : 0 < τ.im) (j) : HasDerivAt (thP · j) (2 * thW τ ^ 2 * (-thT τ * thP τ j - thE τ j) / (4 * π * I)) τ ∧
    HasDerivAt (thE · j) (2 * thW τ ^ 2 * (thT τ * thP τ j + thT τ * thE τ j) / (4 * π * I)) τ := by
  obtain ⟨-, w, k, -⟩ := hasDerivAt_theta_parameter h
  have ω := thetaPeriod_ne_zero h
  have := ofReal_ne_zero.2 Real.pi_ne_zero
  fin_cases j <;> constructor
  · convert w using 1
    · rfl
    · simp [thP, thE]; field_simp; ring
  · convert (k.const_mul 2).fun_div w ω using 1
    · rfl
    · simp [thP, thE]; field_simp; ring
  · convert w.fun_mul (hasDerivAt_id' τ) using 1
    · rfl
    · simp [thP, thE]; field_simp; ring
  · convert (((k.const_mul 2).fun_mul (hasDerivAt_id' τ)).sub_const (2 * π * I)).fun_div w ω using 1
    · rfl
    · simp [thP, thE]; field_simp; ring
theorem th_ev (h : 0 < τ.im) : ∀ᶠ t in nhds τ, 0 < t.im := (isOpen_lt continuous_const continuous_im).mem_nhds h
theorem function_is_analytic {f f' : ℂ → ℂ} (d : ∀ τ : ℂ, 0 < τ.im → HasDerivAt f (f' τ) τ) (h : 0 < τ.im) : AnalyticAt ℂ f τ :=
  analyticAt_iff_eventually_differentiableAt.2 ((th_ev h).mono fun t ht => (d t ht).differentiableAt)
theorem th_loc (τ : ℂ) : ∃ s : ℂ → ℂ, 0 < τ.im → AnalyticAt ℂ s 0 ∧ s 0 = τ ∧
    HasDerivAt s (4 * thT τ * (thT τ - 1) * thW τ ^ 2 / (4 * π * I))⁻¹ 0 ∧ ∀ᶠ ξ in nhds 0, thT (s ξ) = thT τ + ξ := by
  by_cases h : 0 < τ.im
  · obtain ⟨s, hs⟩ := loc_inv (function_is_analytic (fun _ h => (hasDerivAt_theta_parameter h).1) h) (by
      simp [(hasDerivAt_theta_parameter h).1.deriv, (th_sig h).ne.1, sub_eq_zero, (th_sig h).ne.2, thetaPeriod_ne_zero h])
    exact ⟨s, fun _ => (hasDerivAt_theta_parameter h).1.deriv ▸ hs⟩
  · exact ⟨0, fun k => (h k).elim⟩
def thFam : SigFam where
  T := {τ | 0 < (τ 0).im}
  y τ _ := thT (τ 0)
  sec τ ξ _ := (th_loc (τ 0)).choose (ξ 0)
  s τ := thS (τ 0)
  P τ := thP (τ 0)
  η τ := thE (τ 0)
  sig _ h := th_sig h
theorem fderiv_single_of_hasDerivAt {g : ℂ → ℂ} {g' : ℂ} {z : Fin 1 → ℂ} (h : HasDerivAt g g' (z 0)) :
    fderiv ℂ (fun ξ : Fin 1 → ℂ => g (ξ 0)) z (Pi.single 0 1) = g' := by
  have := (h.comp_hasFDerivAt z (hasFDerivAt_apply (𝕜 := ℂ) 0 z)).fderiv
  erw [this]; simp
theorem partial_deriv_local_inverse_parameter {g : ℂ → ℂ} {g' : ℂ} (h : 0 < τ.im) (d : HasDerivAt g (2 * thW τ ^ 2 * g' / (4 * π * I)) τ) :
    partialDerivAt 0 (fun ξ : Fin 1 → ℂ => g ((th_loc τ).choose (ξ 0))) 0 = (2 * thT τ * (thT τ - 1))⁻¹ * g' := by
  obtain ⟨-, a, b, -⟩ := (th_loc τ).choose_spec h
  refine (fderiv_single_of_hasDerivAt (g := g ∘ (th_loc τ).choose) (z := 0) (d.comp_of_eq 0 b a.symm)).trans ?_
  have := ofReal_ne_zero.2 Real.pi_ne_zero
  have := thetaPeriod_ne_zero h
  have := (th_sig h).ne.1
  have := sub_ne_zero.2 (th_sig h).ne.2
  field_simp; ring

end MumfordTateTateForms.LG
