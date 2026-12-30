import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius

open Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.Sd
variable {p : ℕ} [Fact p.Prime] {x y u v t : ℂ_[p]} {A B A' B' : ℂ_[p][X]}
theorem n_add {r : ℝ} (a : ‖x‖ < r) (b : ‖y‖ < r) : ‖x + y‖ < r := (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt a b)
theorem n_sub {r : ℝ} (a : ‖x‖ < r) (b : ‖y‖ < r) : ‖x - y‖ < r := by rw [sub_eq_add_neg]; exact n_add a (by rwa [norm_neg])
theorem n_add' {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max x y).trans (max_le a b)
theorem n_sub' {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by rw [sub_eq_add_neg]; exact n_add' a (by rwa [norm_neg])
theorem n_eq (a : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm a.ne
  rwa [sub_add_cancel, max_eq_right a.le] at this
theorem n_one (a : ‖x - 1‖ < 1) : ‖x‖ = 1 := by simpa using n_eq (y := 1) (by simpa using a)
theorem n_mul (a : ‖x‖ < 1) (b : ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) a b
theorem n_mul' (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b
theorem n_pow (a : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) a
theorem n_sq (e : ‖x ^ 2‖ = 1) : ‖x‖ = 1 := by rw [norm_pow] at e; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e
theorem n_sq' (e : ‖x ^ 2‖ ≤ 1) : ‖x‖ ≤ 1 := by rw [norm_pow] at e; exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e
theorem n_quo (e : u * x = y) (a : ‖x - 1‖ < 1) (b : ‖y - v‖ < 1) (c : ‖v‖ ≤ 1) : ‖u - v‖ < 1 := by
  have := n_sub b (n_mul a c)
  rwa [show y - v - (x - 1) * v = (u - v) * x by rw [← e]; ring, norm_mul, n_one a, mul_one] at this
def Itg (A : ℂ_[p][X]) : Prop := ∀ n, ‖A.coeff n‖ ≤ 1
theorem Itg.mul (a : Itg A) (b : Itg B) : Itg (A * B) := fun n => by
  rw [coeff_mul]; exact Finset.sum_induction _ (‖·‖ ≤ 1) (fun _ _ => n_add') (by simp) fun _ _ => n_mul' (a _) (b _)
theorem Sml.mul (a : Sml A) (b : Itg B) : Sml (A * B) := fun n => by
  rw [coeff_mul]; exact Finset.sum_induction _ (‖·‖ < 1) (fun _ _ => n_add) (by simp) fun _ _ => n_mul (a _) (b _)
theorem Sml.add (a : Sml A) (b : Sml B) : Sml (A + B) := fun n => by rw [coeff_add]; exact n_add (a n) (b n)
theorem small_coeff_C_of_norm_lt_one (a : ‖x‖ < 1) : Sml (C x) := fun n => by rw [coeff_C]; split_ifs <;> simp [a]
theorem integral_coeff_X_sub_C (a : ‖x‖ ≤ 1) : Itg (X - C x) := fun n => by
  rw [coeff_sub, coeff_C, coeff_X]; refine n_sub' ?_ ?_ <;> split_ifs <;> simp [a]
theorem integral_coeff_X : Itg (X : ℂ_[p][X]) := by simpa using integral_coeff_X_sub_C (p := p) (x := 0) (by simp)
theorem Sml.ev (a : Sml A) (b : ‖x‖ ≤ 1) : ‖A.eval x‖ < 1 := by
  rw [eval_eq_sum_range]; exact Finset.sum_induction _ (‖·‖ < 1) (fun _ _ => n_add) (by simp) fun _ _ => n_mul (a _) (n_pow b _)
def PolynomialsCongruent (A B : ℂ_[p][X]) : Prop := Itg B ∧ Sml (A - B)
theorem PolynomialsCongruent.refl (a : Itg A) : PolynomialsCongruent A A := ⟨a, fun n => by simp⟩
theorem integral_polynomial_one : Itg (1 : ℂ_[p][X]) := fun n => by rw [coeff_one]; split_ifs <;> simp
theorem PolynomialsCongruent.mul (a : PolynomialsCongruent A B) (b : PolynomialsCongruent A' B') : PolynomialsCongruent (A * A') (B * B') := ⟨a.1.mul b.1, by
  convert ((a.2.mul fun n => (b.2 n).le).add (a.2.mul b.1)).add (b.2.mul a.1) using 1; ring⟩
theorem PolynomialsCongruent.prod {f : ℕ → ℂ_[p][X]} {h : ℕ} (a : ∀ k < h, PolynomialsCongruent (f k) B) : PolynomialsCongruent (∏ k ∈ Finset.range h, f k) (B ^ h) := by
  induction h with
  | zero => exact .refl integral_polynomial_one
  | succ n ih => rw [Finset.prod_range_succ, pow_succ]; exact (ih fun k l => a k (by omega)).mul (a n (by omega))
theorem PolynomialsCongruent.pow (a : PolynomialsCongruent A B) (n : ℕ) : PolynomialsCongruent (A ^ n) (B ^ n) := by simpa using PolynomialsCongruent.prod (f := fun _ => A) (h := n) fun _ _ => a
theorem PolynomialsCongruent.ev (a : PolynomialsCongruent A B) (b : ‖x‖ ≤ 1) : ‖A.eval x - B.eval x‖ < 1 := by rw [← eval_sub]; exact a.2.ev b

theorem lifts_frobenius_of_polynomials {t' μ κ ν : ℂ_[p]} {h : ℕ} {a b p₁ p₂ p₃ : ℂ_[p][X]} (hp : p = 2 * h + 1) (g : Gd t) (ha : a = C (ν ^ 2) * X * p₁ ^ 2)
    (cb : PolynomialsCongruent b 1) (c1 : PolynomialsCongruent p₁ (X ^ h)) (c2 : PolynomialsCongruent p₂ ((X - 1) ^ h)) (c3 : PolynomialsCongruent p₃ ((X - C t) ^ h))
    (e2 : a - b ^ 2 = C (ν ^ 2) * (X - 1) * p₂ ^ 2) (e3 : a - C t' * b ^ 2 = C (ν ^ 2) * (X - C t) * p₃ ^ 2)
    (d : derivative a * b - 2 * a * derivative b = C μ * (C (ν ^ 3) * (p₁ * p₂ * p₃)))
    (n : C (μ ^ 2) * a = (C (p : ℂ_[p]) * X - C (κ * μ)) * b ^ 2 - 4 * lq t * (derivative (derivative b) * b - derivative b ^ 2) -
      2 * derivative (lq t) * derivative b * b) :
    ‖t' - t ^ p‖ < 1 ∧ (∃ (ε : ℤˣ) (a b c : _), LiftsFrobenius t t' (ε • μ) (ε • κ) a b c) ∧
      ∀ x u, ‖x‖ ≤ 1 → b.eval x ≠ 0 ∧ (u * b.eval x ^ 2 = a.eval x → ‖u - x ^ p‖ < 1) := by
  have b2 : ∀ x, ‖x‖ ≤ 1 → ‖b.eval x ^ 2 - 1‖ < 1 := fun x k => by simpa using (cb.pow 2).ev k
  have v2 : ‖ν ^ 2 - 1‖ < 1 := n_quo (x := p₁.eval 1 ^ 2) (by
    have := congrArg (eval 1) e2
    rw [ha] at this; simpa [sub_eq_zero] using this) (by simpa using (c1.pow 2).ev (x := 1) (by simp)) (b2 1 (by simp)) (by simp)
  have cC : ∀ u : ℂ_[p], ‖u - 1‖ < 1 → PolynomialsCongruent (C u) 1 := fun u k => ⟨integral_polynomial_one, by simpa using small_coeff_C_of_norm_lt_one k⟩
  have ca : PolynomialsCongruent a (X ^ p) := by
    have := ((cC _ v2).mul (.refl integral_coeff_X)).mul (c1.pow 2)
    rwa [← ha, one_mul, ← pow_mul, ← pow_succ', mul_comm h, ← hp] at this
  have K : ∀ x u, ‖x‖ ≤ 1 → u * b.eval x ^ 2 = a.eval x → ‖u - x ^ p‖ < 1 := fun x u k e =>
    n_quo e (b2 x k) (by simpa using ca.ev k) (n_pow k _)
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ‖((ε : ℤ) : ℂ_[p]) * ν - 1‖ < 1 := by
    by_contra! k
    have k1 := k 1
    have k2 := k (-1)
    rw [show ν ^ 2 - 1 = -((((1 : ℤˣ) : ℤ) * ν - 1) * (((-1 : ℤˣ) : ℤ) * ν - 1)) by simp; ring, norm_neg, norm_mul] at v2
    nlinarith
  have e : C ((ε : ℤ) : ℂ_[p]) ^ 2 = 1 := by rcases Int.units_eq_one_or ε with r | r <;> simp [r]
  refine ⟨K t t' g.1.le ?_, ⟨ε, a, b, C ((ε : ℤ) * ν) ^ 3 * (p₁ * p₂ * p₃), ⟨ca.2, cb.2, ?_⟩, ?_, ?_, ?_⟩, fun x u k => ⟨fun z => ?_, K x u k⟩⟩
  · have := congrArg (eval t) e3
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X, sub_self, mul_zero, zero_mul] at this
    exact (sub_eq_zero.1 this).symm
  · have := (((cC _ hε).pow 3).mul ((c1.mul c2).mul c3)).2
    rwa [one_pow, one_mul, ← mul_pow, ← mul_pow, show h = p / 2 by omega] at this
  · rw [e2, e3, ha, lq]; simp only [map_mul, map_pow]
    linear_combination (exp := 1) -(C ν ^ 6 * (X * (X - 1) * (X - C t)) * (p₁ * p₂ * p₃) ^ 2 * (C ((ε : ℤ) : ℂ_[p]) ^ 4 + C ((ε : ℤ) : ℂ_[p]) ^ 2 + 1)) * e
  · rw [d, Units.smul_def, zsmul_eq_mul]; simp only [map_mul, map_pow]
    linear_combination (exp := 1) -(C μ * C ν ^ 3 * (p₁ * p₂ * p₃) * (C ((ε : ℤ) : ℂ_[p]) ^ 2 + 1)) * e
  · rcases Int.units_eq_one_or ε with r | r <;> simpa [r] using n
  · simpa [z] using b2 x k

section
variable {W : ℕ → Fin 4 → ℂ_[p]} (g : Gd t) (add : ∀ j k i i', W (j + 2 * k) i * W j i' = fiT t (W (j + k)) (W k) i i')
  (q1 : ∀ j, W j 2 ^ 2 = W j 1 ^ 2 - W j 0 ^ 2) (q2 : ∀ j, W j 3 ^ 2 = W j 1 ^ 2 - t * W j 0 ^ 2)
include g q1 q2
theorem small_norm_bound {j} (a : ‖W j 0‖ < ‖W j 1‖) : ∃ c r0 r2 r3 : ℂ_[p], c ≠ 0 ∧ ‖r0‖ < 1 ∧ ‖r2‖ ≤ 1 ∧ ‖r3‖ ≤ 1 ∧ W j = ![c * r0, c, c * r2, c * r3] := by
  have n : W j 1 ≠ 0 := fun k => by rw [k, norm_zero] at a; exact absurd a (norm_nonneg _).not_gt
  have r : ‖W j 0 / W j 1‖ < 1 := by rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 n)).2 a
  refine ⟨W j 1, _, W j 2 / W j 1, W j 3 / W j 1, n, r, n_sq' ?_, n_sq' ?_, ?_⟩
  · rw [show (W j 2 / W j 1) ^ 2 = 1 - (W j 0 / W j 1) ^ 2 by rw [div_pow, q1]; field_simp]
    exact n_sub' (by simp) (n_pow r.le _)
  · rw [show (W j 3 / W j 1) ^ 2 = 1 - t * (W j 0 / W j 1) ^ 2 by rw [div_pow, q2]; field_simp]
    exact n_sub' (by simp) (n_mul' g.1.le (n_pow r.le _))
  · ext i; fin_cases i <;> simp [mul_div_cancel₀ _ n]
include add
theorem small_point_add {j k} (a : ‖W j 0‖ < ‖W j 1‖) (b : ‖W k 0‖ < ‖W k 1‖) : ‖W (j + k) 0‖ < ‖W (j + k) 1‖ := by
  wlog l : k ≤ j generalizing j k
  · rw [add_comm]; exact this b a (by omega)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨c, r0, r2, r3, c0, n0, n2, n3, e⟩ := small_norm_bound g q1 q2 a
  obtain ⟨c', r0', r2', r3', c0', n0', n2', n3', e'⟩ := small_norm_bound g q1 q2 b
  have a0 : W (i + 2 * k) 0 * W i 1 = (c * c') ^ 2 * (r0 * (r2' * r3') + r0' * (r2 * r3)) := by rw [add, e, e']; simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix]; ring
  have a1 : W (i + 2 * k) 1 * W i 1 = (c * c') ^ 2 * (1 - r0 * (t * r0 * r0' ^ 2)) := by rw [add, e, e']; simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix]; ring
  rw [show i + k + k = i + 2 * k by ring]
  refine lt_of_mul_lt_mul_right (a := ‖W i 1‖) ?_ (norm_nonneg _)
  rw [← norm_mul, ← norm_mul, a0, a1, norm_mul, norm_mul _ (1 - _), n_one (x := 1 - _) (by
    rw [sub_sub_cancel_left, norm_neg]; exact n_mul n0 (n_mul' (n_mul' g.1.le n0.le) (n_pow n0'.le _)))]
  exact mul_lt_mul_of_pos_left (n_add (n_mul n0 (n_mul' n2' n3')) (n_mul n0' (n_mul' n2 n3))) (norm_pos_iff.2 (pow_ne_zero _ (mul_ne_zero c0 c0')))
theorem norm_coordinate_eq_of_double_le (w0 : W 0 1 = 1) {k} (n : W k 0 ≠ 0) (a : ‖W k 1‖ ≤ ‖W k 0‖) (b : ‖W (2 * k) 1‖ ≤ ‖W (2 * k) 0‖) (i) : ‖W k i‖ = ‖W k 0‖ := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 4 → ℂ_[p], ∀ i, W k i = W k 0 * r i := ⟨fun i => W k i / W k 0, fun i => (mul_div_cancel₀ _ n).symm⟩
  have P : 0 < ‖W k 0‖ := norm_pos_iff.2 n
  have r0 : r 0 = 1 := mul_left_cancel₀ n (by rw [← hr, mul_one])
  have r2 : r 2 ^ 2 = r 1 ^ 2 - 1 := mul_left_cancel₀ (pow_ne_zero 2 n) (by have := q1 k; rw [hr 2, hr 1] at this; linear_combination this)
  have r3 : r 3 ^ 2 = r 1 ^ 2 - t := mul_left_cancel₀ (pow_ne_zero 2 n) (by have := q2 k; rw [hr 3, hr 1] at this; linear_combination this)
  have n1 : ‖r 1‖ ≤ 1 := by rw [hr 1, norm_mul] at a; exact (mul_le_iff_le_one_right P).1 a
  have n2 : ‖r 2‖ ≤ 1 := n_sq' (r2 ▸ n_sub' (n_pow n1 _) (by simp))
  have n3 : ‖r 3‖ ≤ 1 := n_sq' (r3 ▸ n_sub' (n_pow n1 _) g.1.le)
  have a0 : W (2 * k) 0 = W k 0 ^ 4 * (r 1 * r 2 * r 3 + r 1 * r 2 * r 3) := by
    have := add 0 k 0 1
    rw [w0, zero_add, zero_add, mul_one] at this
    rw [this]; simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, hr 1, hr 2, hr 3]; ring
  have a1 : W (2 * k) 1 = W k 0 ^ 4 * (r 1 ^ 4 - t) := by
    have := add 0 k 1 1
    rw [w0, zero_add, zero_add, mul_one] at this
    rw [this]; simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, hr 1]; ring
  rw [a0, a1, norm_mul, norm_mul] at b
  have b' := le_of_mul_le_mul_left b (norm_pos_iff.2 (pow_ne_zero _ n))
  have F : ∀ y : ℂ_[p], ‖r 1 * r 2 * r 3‖ < 1 → ‖y‖ = 1 → ‖r 1 ^ 4 - t - y‖ < 1 → False := fun y u v w => by
    have := n_eq (v ▸ w)
    linarith [n_add u u]
  have u1 : ‖r 1‖ = 1 := n1.eq_of_not_lt fun l => F (-t) (n_mul (n_mul l n2) n3) (by simpa using g.1) (by
    rw [show r 1 ^ 4 - t - -t = r 1 * r 1 ^ 3 by ring]; exact n_mul l (n_pow n1 _))
  have u2 : ‖r 2‖ = 1 := n2.eq_of_not_lt fun l => F (1 - t) (by rw [mul_comm (r 1)]; exact n_mul (n_mul l n1) n3) (by rw [norm_sub_rev]; exact g.2) (by
    rw [show r 1 ^ 4 - t - (1 - t) = r 2 * (r 2 * (r 1 ^ 2 + 1)) by linear_combination -(r 1 ^ 2 + 1) * r2]
    exact n_mul l (n_mul' n2 (n_add' (n_pow n1 _) (by simp))))
  have u3 : ‖r 3‖ = 1 := n3.eq_of_not_lt fun l => F (t * (t - 1)) (by rw [mul_comm]; exact n_mul l (n_mul' n1 n2)) (by rw [norm_mul, g.1, g.2, one_mul]) (by
    rw [show r 1 ^ 4 - t - t * (t - 1) = r 3 * (r 3 * (r 1 ^ 2 + t)) by linear_combination -(r 1 ^ 2 + t) * r3]
    exact n_mul l (n_mul' n3 (n_add' (n_pow n1 _) g.1.le)))
  rw [hr i, norm_mul]
  fin_cases i <;> simp [r0, u1, u2, u3]
theorem all_points_small_or_norm_eq {N : ℕ} (hN : N.Prime) (o : N ≠ 2) (w0 : W 0 0 = 0) (w1 : W 0 1 = 1) (per : ∀ j, W (j + N) = W j) (ne : ∀ j, ¬N ∣ j → W j 0 ≠ 0) :
    (∀ j, ‖W j 0‖ < ‖W j 1‖) ∨ ∀ j, ¬N ∣ j → ∀ i, ‖W j i‖ = ‖W j 0‖ := by
  by_cases k : ∃ a, ¬N ∣ a ∧ ‖W a 0‖ < ‖W a 1‖
  · obtain ⟨a, d, l⟩ := k
    have m : ∀ n, ‖W (a * n) 0‖ < ‖W (a * n) 1‖ := fun n => by
      induction n with
      | zero => simp [w0, w1]
      | succ n ih => exact small_point_add g add q1 q2 ih l
    obtain ⟨n, -, e⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((Nat.coprime_comm).1 (hN.coprime_iff_not_dvd.2 d)) hN.one_lt
    refine .inl fun j => ?_
    have := m (n * j)
    rwa [← Function.Periodic.map_mod_nat per, ← mul_assoc, Nat.mul_mod, e, one_mul, Nat.mod_mod, Function.Periodic.map_mod_nat per] at this
  · push Not at k
    exact .inr fun j d => norm_coordinate_eq_of_double_le g add q1 q2 w1 (ne j d) (k j d) (k _ fun l => d ((hN.dvd_mul.1 l).resolve_left fun l =>
      o ((Nat.prime_dvd_prime_iff_eq hN Nat.prime_two).1 l)))
end

end MumfordTateTateForms.LG.Sd
