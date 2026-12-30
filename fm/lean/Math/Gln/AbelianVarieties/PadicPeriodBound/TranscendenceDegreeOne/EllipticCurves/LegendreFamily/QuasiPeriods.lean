import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreTheta.SigmaFunctions

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {t : ℂ} {s : Fin 4 → ℂ → ℂ} {P η : Fin 2 → ℂ}

def IsQuasiPeriod (f : ℂ → ℂ) (ω h ε : ℂ) : Prop := ∀ z, f (z + ω) = ε * exp (h * (z + ω / 2)) * f z

theorem IsQuasiPeriod.add {f : ℂ → ℂ} {ω h ε ω' h' ε' : ℂ} (a : IsQuasiPeriod f ω h ε) (b : IsQuasiPeriod f ω' h' ε') :
    IsQuasiPeriod f (ω + ω') (h + h') (ε * ε' * exp ((h' * ω - h * ω') / 2)) := fun z => by
  rw [← add_assoc, b, a]
  have : exp (h' * (z + ω + ω' / 2)) * exp (h * (z + ω / 2)) =
      exp ((h' * ω - h * ω') / 2) * exp ((h + h') * (z + (ω + ω') / 2)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  linear_combination ε * ε' * f z * this

theorem IsQuasiPeriod.neg {f : ℂ → ℂ} {ω h ε : ℂ} (a : IsQuasiPeriod f ω h ε) (e : ε ≠ 0) : IsQuasiPeriod f (-ω) (-h) ε⁻¹ := fun z => by
  have := a (z + -ω)
  rw [show z + -ω + ω = z by ring] at this
  have k : exp (-h * (z + -ω / 2)) * exp (h * (z + -ω + ω / 2)) = 1 := by
    rw [← exp_add, ← exp_zero]; congr 1; ring
  rw [this]; field_simp
  rw [show -(h * (z * 2 + -ω) / 2) = -h * (z + -ω / 2) by ring, show h * ((z + -ω) * 2 + ω) / 2 = h * (z + -ω + ω / 2) by ring]
  linear_combination (-f (z + -ω)) * k

theorem IsQuasiPeriod.zsmul {f : ℂ → ℂ} {ω h ε : ℂ} (a : IsQuasiPeriod f ω h ε) (e : ε ≠ 0) (n : ℤ) : IsQuasiPeriod f (n * ω) (n * h) (ε ^ n) := by
  induction n using Int.induction_on with
  | zero => intro z; simp
  | succ n ih =>
    have := ih.add a
    rw [show (h * (((n : ℤ) : ℂ) * ω) - ((n : ℤ) : ℂ) * h * ω) / 2 = 0 by ring, exp_zero, mul_one] at this
    rw [zpow_add_one₀ e]; convert this using 1 <;> (push_cast; ring)
  | pred n ih =>
    have := ih.add (a.neg e)
    rw [show (-h * (((-n : ℤ) : ℂ) * ω) - ((-n : ℤ) : ℂ) * h * -ω) / 2 = 0 by ring, exp_zero, mul_one] at this
    rw [zpow_sub_one₀ e]; convert this using 1 <;> (push_cast; ring)

namespace IsSig
variable (h : IsSig t s P η)
include h

def ε (i : Fin 4) (a : Fin 2) : ℂ := (h.per i a).choose
theorem ε_sq (i a) : h.ε i a ^ 2 = 1 := (h.per i a).choose_spec.1
theorem ε_ne (i a) : h.ε i a ≠ 0 := fun e => by simpa [e] using h.ε_sq i a
theorem isQuasiPeriod_coordinate (i a) : IsQuasiPeriod (s i) (P a) (η a) (h.ε i a) := (h.per i a).choose_spec.2

theorem sigma_quasiPeriod_int (i) (m n : ℤ) : IsQuasiPeriod (s i) (m * P 0 + n * P 1) (m * η 0 + n * η 1) (h.ε i 0 ^ m * h.ε i 1 ^ n * (-1) ^ (m * n)) := by
  have := ((h.isQuasiPeriod_coordinate i 0).zsmul (h.ε_ne _ _) m).add ((h.isQuasiPeriod_coordinate i 1).zsmul (h.ε_ne _ _) n)
  convert this using 2
  rw [show ((n : ℂ) * η 1 * (m * P 0) - m * η 0 * (n * P 1)) / 2 = ((m * n : ℤ) : ℂ) * -(Real.pi * I) by
    push_cast; linear_combination (-(m : ℂ) * n / 2) * h.leg, exp_int_mul, exp_neg, exp_pi_mul_I]
  norm_num

theorem per2 (i) (m n : ℤ) (hm : Even m) (hn : Even n) : IsQuasiPeriod (s i) (m * P 0 + n * P 1) (m * η 0 + n * η 1) 1 := by
  convert h.sigma_quasiPeriod_int i m n using 1
  obtain ⟨a, rfl⟩ := hm; obtain ⟨b, rfl⟩ := hn
  rw [Even.neg_one_zpow (Even.mul_right ⟨a, rfl⟩ _), ← two_mul, ← two_mul, _root_.zpow_mul, _root_.zpow_mul]
  simp [h.ε_sq, zpow_ofNat]

theorem sigma_zero_apply_zero : s 0 0 = 0 := by have := h.odd 0; rw [neg_zero] at this; linear_combination this / 2
theorem sigma_one_apply_zero : s 1 0 = 1 := h.one.2 0
theorem sigma_two_apply_zero : s 2 0 = 1 := h.one.2 1
theorem sigma_three_apply_zero : s 3 0 = 1 := h.one.2 2
theorem sigma_one_sq_sub_sigma_two_sq (z) : s 1 z ^ 2 - s 2 z ^ 2 = s 0 z ^ 2 := by
  have a := h.sq 0 z; have b := h.sq 1 z; simp at a b; linear_combination a - b
theorem sigma_one_sq_sub_sigma_three_sq (z) : s 1 z ^ 2 - s 3 z ^ 2 = t * s 0 z ^ 2 := by
  have a := h.sq 0 z; have b := h.sq 2 z; simp at a b; linear_combination a - b

theorem sigma_one_ne_zero_of_sigma_zero_eq_zero (z) (e : s 0 z = 0) : s 1 z ≠ 0 := by
  obtain ⟨m, n, rfl⟩ := h.zero z e
  have := h.sigma_quasiPeriod_int 1 m n 0
  rw [zero_add] at this
  rw [this, h.sigma_one_apply_zero]
  simp [zpow_ne_zero, h.ε_ne]
theorem exists_sigma_ne_zero (z) : ∃ i, s i z ≠ 0 := by
  by_cases e : s 0 z = 0
  exacts [⟨1, h.sigma_one_ne_zero_of_sigma_zero_eq_zero z e⟩, ⟨0, e⟩]
theorem exists_sigma_zero_ne_zero : ∃ z, s 0 z ≠ 0 := by
  by_contra! e
  have := h.one.1
  rw [show s 0 = fun _ => 0 from funext e] at this
  simp at this

theorem periods_span_real (z : ℂ) : ∃ a b : ℝ, z = a * P 0 + b * P 1 := by
  have := h.ind.span_eq_top_of_card_eq_finrank' (by simp)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (this ▸ Submodule.mem_top : z ∈ Submodule.span ℝ (Set.range P))
  exact ⟨c 0, c 1, by simpa [Fin.sum_univ_two] using hc.symm⟩
theorem periods_real_independent {a b : ℝ} (e : a * P 0 + b * P 1 = 0) : a = 0 ∧ b = 0 := by
  have := Fintype.linearIndependent_iff.1 h.ind ![a, b] (by simpa [Fin.sum_univ_two] using e)
  exact ⟨this 0, this 1⟩
theorem zeroR {a b : ℝ} (e : s 0 (a * P 0 + b * P 1) = 0) : ∃ m n : ℤ, a = m ∧ b = n := by
  obtain ⟨m, n, k⟩ := h.zero _ e
  have := h.periods_real_independent (a := a - m) (b := b - n) (by push_cast; linear_combination k)
  exact ⟨m, n, by linarith [this.1], by linarith [this.2]⟩

theorem liouville_doubly_periodic {f : ℂ → ℂ} (hf : Differentiable ℂ f) (p : ∀ a z, f (z + P a) = f z) (z w) : f z = f w := by
  refine hf.apply_eq_apply_of_bounded ?_ z w
  have c : IsCompact ((fun x : ℝ × ℝ => f (x.1 * P 0 + x.2 * P 1)) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image (hf.continuous.comp (by fun_prop))
  refine c.isBounded.subset ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨a, b, rfl⟩ := h.periods_span_real z
  refine ⟨(Int.fract a, Int.fract b), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  have p0 : Function.Periodic f (P 0) := p 0
  have p1 : Function.Periodic f (P 1) := p 1
  simp only [Int.fract]
  rw [← p0.int_mul ⌊a⌋, ← p1.int_mul ⌊b⌋]
  congr 1; push_cast; ring

theorem ε_rel (a) : h.ε 0 a * h.ε 1 a = h.ε 2 a * h.ε 3 a := by
  have v := fun i => h.isQuasiPeriod_coordinate i a 0
  simp only [zero_add] at v
  have d : deriv (s 0) (P a) = h.ε 0 a * exp (η a * (P a / 2)) := by
    have e : deriv (s 0) (P a) = deriv (fun z => s 0 (z + P a)) 0 := by rw [deriv_comp_add_const, zero_add]
    rw [e, funext (h.isQuasiPeriod_coordinate 0 a), deriv_fun_mul (by fun_prop) (h.an 0 0), h.sigma_zero_apply_zero, h.one.1]; simp
  have w := h.wr 0 (P a)
  change deriv (s 1) _ * _ - s 1 _ * _ = -(s 2 _ * s 3 _) at w
  rw [d, v 0, v 1, v 2, v 3, h.sigma_zero_apply_zero, h.sigma_one_apply_zero, h.sigma_two_apply_zero, h.sigma_three_apply_zero] at w
  refine mul_right_cancel₀ (pow_ne_zero 2 (exp_ne_zero (η a * (P a / 2)))) ?_
  linear_combination -w

theorem eq_zero_of_deriv_mul_eq_mul (z v c : ℂ) (e : ∀ i, deriv (s i) z * v = c * s i z) : v = 0 := by
  by_contra hv
  have w : ∀ i : Fin 3, s (i + 1).succ z * s (i + 2).succ z = 0 := fun i => mul_left_cancel₀ hv <| by
    linear_combination v * h.wr i z - s 0 z * e i.succ + s i.succ z * e 0
  have w0 : s 2 z * s 3 z = 0 := w 0
  have w1 : s 3 z * s 1 z = 0 := w 1
  have w2 : s 1 z * s 2 z = 0 := w 2
  have a := h.sigma_one_sq_sub_sigma_two_sq z; have b := h.sigma_one_sq_sub_sigma_three_sq z
  by_cases e1 : s 1 z = 0
  · have : t * s 0 z ^ 4 = 0 := by
      rw [e1] at a b; linear_combination (s 2 z * s 3 z) * w0 - (t * s 0 z ^ 2) * a + s 2 z ^ 2 * b
    exact h.sigma_one_ne_zero_of_sigma_zero_eq_zero z (by simpa [h.ne.1] using this) e1
  · rw [(mul_eq_zero.1 w2).resolve_left e1] at a
    rw [(mul_eq_zero.1 w1).resolve_right e1] at b
    have : (t - 1) * s 1 z ^ 2 = 0 := by linear_combination t * a - b
    simp [sub_eq_zero, h.ne.2, e1] at this
end IsSig

end MumfordTateTateForms.LG
