import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius

open Complex Polynomial Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.Sd
variable {t t' : ℂ} {s s' : Fin 4 → ℂ → ℂ} {P η P' η' : Fin 2 → ℂ} {z : ℂ}
def sx (s : Fin 4 → ℂ → ℂ) (z : ℂ) : ℂ := (s 1 z / s 0 z) ^ 2
def sy (s : Fin 4 → ℂ → ℂ) (z : ℂ) : ℂ := s 1 z * s 2 z * s 3 z / s 0 z ^ 3
def sz (s : Fin 4 → ℂ → ℂ) (z : ℂ) : ℂ := deriv (s 0) z / s 0 z
section
variable (h : IsSig t s P η) (n : s 0 z ≠ 0)
include h
theorem hd (i z) : HasDerivAt (s i) (deriv (s i) z) z := (h.an i z).hasDerivAt
theorem sigma_xCoordinate_surjective (x : ℂ) : ∃ z, s 0 z ≠ 0 ∧ sx s z = x := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq x two_pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (x - 1) two_pos
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (x - t) two_pos
  obtain ⟨z, u, e⟩ := h.lsurj ![1, a, b, c] (by simp [ha, hb]) (by simp [ha, hc])
  have e0 : 1 = u * s 0 z := e 0
  have e1 : a = u * s 1 z := e 1
  have n : s 0 z ≠ 0 := fun k => by simp [k] at e0
  refine ⟨z, n, ?_⟩
  rw [sx, ← ha, e1]; congr 1
  rw [div_eq_iff n]; linear_combination s 1 z * e0
include n
theorem hasDerivAt_sigma_xCoordinate : HasDerivAt (sx s) (-2 * sy s z) z := by
  refine (((hd h 1 z).fun_div (hd h 0 z) n).fun_pow 2).congr_deriv ?_
  rw [h.w1, sy]; simp; field_simp
theorem legendre_equation_sq : sy s z ^ 2 = sx s z * (sx s z - 1) * (sx s z - t) := by
  rw [sy, sx, div_pow, mul_pow, mul_pow, h.q1, h.q2]; field_simp
theorem hasDerivAt_sigma_yCoordinate : HasDerivAt (sy s) (-(3 * sx s z ^ 2 - 2 * (1 + t) * sx s z + t)) z := by
  have := (((hd h 1 z).fun_div (hd h 0 z) n).fun_mul ((hd h 2 z).fun_div (hd h 0 z) n)).fun_mul ((hd h 3 z).fun_div (hd h 0 z) n)
  rw [h.w1, h.w2, h.w3] at this
  convert this using 1
  · ext w; rw [sy]; ring
  · rw [sx]; field_simp
    linear_combination (s 3 z ^ 2 + s 1 z ^ 2) * h.q1 z + (2 * s 1 z ^ 2 - s 0 z ^ 2) * h.q2 z
theorem d_sz : HasDerivAt (sz s) (-sx s z) z := by
  refine (((h.an 0).deriv z).hasDerivAt.fun_div (hd h 0 z) n).congr_deriv ?_
  rw [sx, div_pow, h.sq1]; ring
theorem d_ev (p : ℂ[X]) : HasDerivAt (fun z => p.eval (sx s z)) (p.derivative.eval (sx s z) * (-2 * sy s z)) z :=
  (p.hasDerivAt _).comp z (hasDerivAt_sigma_xCoordinate h n)
end
theorem d_mul {f : ℂ → ℂ} {f' μ : ℂ} (d : HasDerivAt f f' (μ * z)) : HasDerivAt (fun z => f (μ * z)) (f' * μ) z :=
  (d.comp z ((hasDerivAt_id z).const_mul μ)).congr_deriv (by rw [mul_one])

theorem pol_eq (h : IsSig t s P η) {b A B : ℂ[X]} (b0 : b ≠ 0)
    (e : ∀ z, s 0 z ≠ 0 → b.eval (sx s z) ≠ 0 → sy s z ≠ 0 → A.eval (sx s z) = B.eval (sx s z)) : A = B := by
  have q : (X * (X - 1) * (X - C t) : ℂ[X]) ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)) (X_sub_C_ne_zero t)
  refine mul_left_cancel₀ (mul_ne_zero b0 q) (Polynomial.funext fun x => ?_)
  obtain ⟨z, n, rfl⟩ := sigma_xCoordinate_surjective h x
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C, ← legendre_equation_sq h n]
  by_cases k : b.eval (sx s z) = 0
  · simp [k]
  by_cases k' : sy s z = 0
  · simp [k']
  rw [e z n k k']

theorem core (h : IsSig t s P η) (h' : IsSig t' s' P' η') {μ ν β : ℂ} {m : ℕ} {b p₁ p₂ p₃ a : ℂ[X]} (b0 : b ≠ 0) (ha : a = C (ν ^ 2) * X * p₁ ^ 2)
    (e : ∀ z, s 0 z ≠ 0 → ν * s' 0 (μ * z) = exp (β * z ^ 2) * s 0 z ^ m * s 0 z * b.eval (sx s z) ∧
      s' 1 (μ * z) = exp (β * z ^ 2) * s 0 z ^ m * s 1 z * p₁.eval (sx s z) ∧ s' 2 (μ * z) = exp (β * z ^ 2) * s 0 z ^ m * s 2 z * p₂.eval (sx s z) ∧
      s' 3 (μ * z) = exp (β * z ^ 2) * s 0 z ^ m * s 3 z * p₃.eval (sx s z)) :
    (∀ z, s 0 z ≠ 0 → b.eval (sx s z) ≠ 0 → s' 0 (μ * z) ≠ 0 ∧ sx s' (μ * z) * b.eval (sx s z) ^ 2 = a.eval (sx s z)) ∧
    a - b ^ 2 = C (ν ^ 2) * (X - 1) * p₂ ^ 2 ∧ a - C t' * b ^ 2 = C (ν ^ 2) * (X - C t) * p₃ ^ 2 ∧
    derivative a * b - 2 * a * derivative b = C μ * (C (ν ^ 3) * (p₁ * p₂ * p₃)) ∧
    C (μ ^ 2) * a = (C ((m + 1 : ℕ) : ℂ) * X - C (2 * β)) * b ^ 2 - 4 * (X * (X - 1) * (X - C t)) * (derivative (derivative b) * b - derivative b ^ 2) -
      2 * derivative (X * (X - 1) * (X - C t)) * derivative b * b := by
  have N : ∀ z, s 0 z ≠ 0 → b.eval (sx s z) ≠ 0 → ν ≠ 0 ∧ s' 0 (μ * z) ≠ 0 := fun z n k => mul_ne_zero_iff.1 (by
    rw [(e z n).1]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ n)) n) k)
  have R : ∀ z, s 0 z ≠ 0 → b.eval (sx s z) ≠ 0 → ∀ u v p : ℂ, u = exp (β * z ^ 2) * s 0 z ^ m * v * p →
      u / s' 0 (μ * z) = ν * (v / s 0 z) * p / b.eval (sx s z) := fun z n k u v p q => by
    rw [div_eq_div_iff (N z n k).2 k, q]
    linear_combination -(v / s 0 z * p) * (e z n).1 - exp (β * z ^ 2) * s 0 z ^ m * p * b.eval (sx s z) * div_mul_cancel₀ v n
  have X1 : ∀ z, s 0 z ≠ 0 → b.eval (sx s z) ≠ 0 → sx s' (μ * z) * b.eval (sx s z) ^ 2 = a.eval (sx s z) := fun z n k => by
    rw [sx, R z n k _ _ _ (e z n).2.1, ha, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ k)]
    simp only [eval_mul, eval_pow, eval_X, eval_C, mul_pow]; rfl
  have U : ∀ z, s 0 z ≠ 0 → b.eval (sx s z) ≠ 0 → ∀ᶠ w in 𝓝 z, s 0 w ≠ 0 ∧ b.eval (sx s w) ≠ 0 := fun z n k =>
    ((hd h 0 z).continuousAt.eventually_ne n).and ((d_ev h n b).continuousAt.eventually_ne k)
  have S : ∀ {t s P η}, IsSig t s P η → ∀ z, s 0 z ≠ 0 → (s 2 z / s 0 z) ^ 2 = sx s z - 1 ∧ (s 3 z / s 0 z) ^ 2 = sx s z - t := fun h z n => by
    simp only [sx, div_pow, h.q1, h.q2]; constructor <;> field_simp
  refine ⟨fun z n k => ⟨(N z n k).2, X1 z n k⟩, pol_eq h b0 fun z n k _ => ?_, pol_eq h b0 fun z n k _ => ?_, pol_eq h b0 fun z n k y => ?_,
    pol_eq h b0 fun z n k _ => ?_⟩
  · have := (S h' _ (N z n k).2).1
    rw [R z n k _ _ _ (e z n).2.2.1, div_pow, div_eq_iff (pow_ne_zero _ k), mul_pow, mul_pow, (S h z n).1] at this
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_one]
    linear_combination -this - X1 z n k
  · have := (S h' _ (N z n k).2).2
    rw [R z n k _ _ _ (e z n).2.2.2, div_pow, div_eq_iff (pow_ne_zero _ k), mul_pow, mul_pow, (S h z n).2] at this
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C]
    linear_combination -this - X1 z n k
  · have d := ((d_mul (hasDerivAt_sigma_xCoordinate h' (N z n k).2)).fun_mul ((d_ev h n b).fun_pow 2)).unique
      ((d_ev h n a).congr_of_eventuallyEq ((U z n k).mono fun w q => X1 w q.1 q.2))
    have Y : sy s' (μ * z) * b.eval (sx s z) ^ 3 = ν ^ 3 * sy s z * (p₁.eval (sx s z) * p₂.eval (sx s z) * p₃.eval (sx s z)) := by
      rw [show sy s' (μ * z) = s' 1 (μ * z) / s' 0 (μ * z) * (s' 2 (μ * z) / s' 0 (μ * z)) * (s' 3 (μ * z) / s' 0 (μ * z)) by rw [sy]; ring,
        R z n k _ _ _ (e z n).2.1, R z n k _ _ _ (e z n).2.2.1, R z n k _ _ _ (e z n).2.2.2, sy]
      field_simp
    simp only [eval_mul, eval_sub, eval_C, eval_ofNat]
    refine mul_left_cancel₀ y ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at d
    linear_combination b.eval (sx s z) / 2 * d + μ * Y + 2 * sy s z * b.derivative.eval (sx s z) * X1 z n k
  · have L : ∀ z, s 0 z ≠ 0 → b.eval (sx s z) ≠ 0 → sz s' (μ * z) * μ * b.eval (sx s z) =
        (2 * β * z + (m + 1 : ℕ) * sz s z) * b.eval (sx s z) - 2 * (b.derivative.eval (sx s z) * sy s z) := fun z n k => by
      have d := ((d_mul (hd h' 0 (μ * z))).const_mul ν).unique
        (((((((hasDerivAt_id' z).fun_pow 2).const_mul β).cexp).fun_mul ((hd h 0 z).fun_pow (m + 1))).fun_mul (d_ev h n b)).congr_of_eventuallyEq
          ((U z n k).mono fun w q => (e w q.1).1.trans (by ring)))
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] at d
      have v := (N z n k).1
      have x : exp (β * z ^ 2) * s 0 z ^ m * s 0 z ≠ 0 := mul_ne_zero (mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ n)) n
      have a1 : sz s' (μ * z) * s' 0 (μ * z) = deriv (s' 0) (μ * z) := div_mul_cancel₀ _ (N z n k).2
      have a2 : sz s z * s 0 z = deriv (s 0) z := div_mul_cancel₀ _ n
      rw [← a1, ← a2] at d
      refine mul_left_cancel₀ x ?_
      linear_combination d - sz s' (μ * z) * μ * (e z n).1
    have d := (((d_mul (d_sz h' (N z n k).2)).mul_const μ).fun_mul (d_ev h n b)).unique
      (((((((hasDerivAt_id' z).const_mul (2 * β)).fun_add ((d_sz h n).const_mul ((m + 1 : ℕ) : ℂ))).fun_mul (d_ev h n b)).fun_sub
        (((d_ev h n b.derivative).fun_mul (hasDerivAt_sigma_yCoordinate h n)).const_mul 2))).congr_of_eventuallyEq ((U z n k).mono fun w q => L w q.1 q.2))
    simp only [eval_mul, eval_sub, eval_C, eval_ofNat, eval_pow, eval_X, eval_one, derivative_mul, derivative_sub, derivative_X, derivative_one,
      derivative_C, eval_add, eval_zero]
    linear_combination -b.eval (sx s z) * d - μ ^ 2 * X1 z n k - 2 * b.derivative.eval (sx s z) * sy s z * L z n k -
      4 * (b.derivative.derivative.eval (sx s z) * b.eval (sx s z) - b.derivative.eval (sx s z) ^ 2) * legendre_equation_sq h n

end MumfordTateTateForms.LG.Sd
