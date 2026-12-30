import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.Zeros
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ComplexEstimates.SmallFromZeros
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.SiegelLemma

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem norm_circleExp₃ (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  have h : (2 * (Real.pi : ℂ) * I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem norm_thetaCoordinate_eq_norm_theta_add (Ω : Mat ℂ g) (β : CharacteristicVector₂ (g + g)) (x : Fin (g + g) → ℝ) :
    ‖X0 Ω β x‖ = ‖thetaConstantWithChar Ω (x + ch β)‖ := by
  simp only [X0, tr, norm_mul, norm_circleExp₃, one_mul]

theorem norm_twisted_theta_eq (τ : CharacteristicVector₂ (g + g) → CharacteristicVector₂ (g + g) × Fin 32) (Ω : Mat ℂ g) (β : CharacteristicVector₂ (g + g))
    (x : Fin (g + g) → ℝ) : ‖tw τ Ω β x‖ = ‖thetaConstantWithChar Ω (x + ch (τ β).1)‖ := by
  simp only [tw, Pi.smul_apply, smul_eq_mul, norm_mul, norm_circleExp₃, one_mul, norm_thetaCoordinate_eq_norm_theta_add]

theorem period_matrix_condition_mono {H H' : ℝ} {Ω : Mat ℂ g} (h : Reg H Ω) (hH : 0 < H) (k : H ≤ H') :
    Reg H' Ω := by
  intro v
  have h1 := h v
  have h0 : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hq : 0 ≤ v ⬝ᵥ Ω.map im *ᵥ v := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_neg_of_pos_of_neg hH hc]
  nlinarith [mul_le_mul_of_nonneg_right k hq]

theorem column_abs_sum_le_norm (M : Mat ℝ n) (b : Fin n) : ∑ a, |M a b| ≤ nm M := by
  unfold nm
  refine Finset.sum_le_sum fun a _ => ?_
  have := Finset.single_le_sum (f := fun j => ‖M a j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ b)
  simpa [Real.norm_eq_abs] using this

theorem abs_tensor_eval_le {J : Type} [Fintype J] [DecidableEq J] (w : Ten ℝ J n) (M : Mat ℝ n) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ i, |w i| ≤ B) (I : J → Fin n) :
    |ev w M I| ≤ B * nm M ^ Fintype.card J := by
  unfold ev
  calc |∑ i : J → Fin n, w i * ∏ s, M (i s) (I s)|
        ≤ ∑ i : J → Fin n, |w i * ∏ s, M (i s) (I s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : J → Fin n, B * ∏ s, |M (i s) (I s)| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_right (hB i) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = B * ∏ s, ∑ a, |M a (I s)| := by
        rw [← Finset.mul_sum, Fintype.prod_sum]
    _ ≤ B * ∏ _s : J, nm M := by
        gcongr with s
        exact column_abs_sum_le_norm M (I s)
    _ = B * nm M ^ Fintype.card J := by rw [Finset.prod_const, Finset.card_univ]

theorem int_mem_floor_box_of_abs_le {z : ℤ} {y : ℝ} (h : |(z : ℝ)| ≤ y) : -(⌊y⌋₊ : ℤ) ≤ z ∧ z ≤ ⌊y⌋₊ := by
  have h1 : ((z.natAbs : ℕ) : ℝ) ≤ y := by
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h
  have h2 : z.natAbs ≤ ⌊y⌋₊ := Nat.le_floor h1
  have h3 : |z| ≤ (⌊y⌋₊ : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  exact abs_le.mp h3

theorem eventually_mul_pow_le_exp₂ (K : ℝ) (m : ℕ) : ∃ N : ℝ, 0 ≤ N ∧ ∀ x ≥ N, K * x ^ m ≤ Real.exp x := by
  refine ⟨max 1 (|K| * (m + 1).factorial), le_trans zero_le_one (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxK : |K| * (m + 1).factorial ≤ x := le_trans (le_max_right _ _) hx
  have h := Real.pow_div_factorial_le_exp x (by linarith) (m + 1)
  have hf : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hxm : 0 ≤ x ^ m := pow_nonneg (by linarith) m
  calc K * x ^ m ≤ |K| * x ^ m := mul_le_mul_of_nonneg_right (le_abs_self K) hxm
    _ ≤ x ^ (m + 1) / (m + 1).factorial := by
        rw [le_div_iff₀ hf, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left hxK hxm]
    _ ≤ Real.exp x := h

theorem self_le_real_exp (y : ℝ) : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]

theorem pow_le_exp_nat_mul (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : x ^ k ≤ Real.exp (k * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx (self_le_real_exp x) k

theorem mul_two_pow_exp_pow_le_exp (Av nk : ℝ) (av ν : ℕ) (hAv : 1 ≤ Av) (hnk : 1 ≤ nk) :
    Av * (2 ^ (ν + 1) * nk * Real.exp ν) ^ av ≤ Real.exp (Av * nk ^ av + av * (2 * ν + 1)) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h1 : (2 : ℝ) ^ (ν + 1) ≤ Real.exp ((ν : ℝ) + 1) := by
    calc (2 : ℝ) ^ (ν + 1) ≤ Real.exp 1 ^ (ν + 1) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp ((ν : ℝ) + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hnk0 : 0 ≤ nk := by linarith
  have hb : (2 : ℝ) ^ (ν + 1) * nk * Real.exp ν ≤ nk * Real.exp (2 * ν + 1) := by
    calc (2 : ℝ) ^ (ν + 1) * nk * Real.exp ν = 2 ^ (ν + 1) * (nk * Real.exp ν) := by ring
      _ ≤ Real.exp ((ν : ℝ) + 1) * (nk * Real.exp ν) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hnk0 (Real.exp_pos _).le)
      _ = nk * Real.exp (2 * ν + 1) := by
          rw [show (2 * (ν : ℝ) + 1) = ((ν : ℝ) + 1) + ν by ring, Real.exp_add ((ν : ℝ) + 1) ν]; ring
  have hp : ((2 : ℝ) ^ (ν + 1) * nk * Real.exp ν) ^ av ≤ nk ^ av * Real.exp (av * (2 * ν + 1)) := by
    calc _ ≤ (nk * Real.exp (2 * ν + 1)) ^ av :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by positivity) hnk0) (Real.exp_pos _).le) hb av
      _ = nk ^ av * Real.exp (av * (2 * ν + 1)) := by rw [mul_pow, ← Real.exp_nat_mul]
  calc Av * (2 ^ (ν + 1) * nk * Real.exp ν) ^ av ≤ Av * (nk ^ av * Real.exp (av * (2 * ν + 1))) :=
        mul_le_mul_of_nonneg_left hp (by linarith)
    _ = (Av * nk ^ av) * Real.exp (av * (2 * ν + 1)) := by ring
    _ ≤ Real.exp (Av * nk ^ av) * Real.exp (av * (2 * ν + 1)) :=
        mul_le_mul_of_nonneg_right (self_le_real_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]

theorem mul_two_mul_pow_pow_le_exp (Cv x : ℝ) (g E : ℕ) (hx : 1 ≤ x) :
    Cv * (2 * x ^ E) ^ g ≤ Real.exp (Cv * 2 ^ g + ((E * g : ℕ) : ℝ) * x + 1) := by
  have e1 : Cv * (2 * x ^ E) ^ g = (Cv * 2 ^ g) * x ^ (E * g) := by rw [mul_pow, ← pow_mul]; ring
  rw [e1]
  calc (Cv * 2 ^ g) * x ^ (E * g) ≤ Real.exp (Cv * 2 ^ g) * Real.exp (((E * g : ℕ) : ℝ) * x) :=
        mul_le_mul (self_le_real_exp _) (pow_le_exp_nat_mul x (by linarith) _)
          (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    _ ≤ Real.exp (Cv * 2 ^ g + ((E * g : ℕ) : ℝ) * x + 1) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

theorem siegel_parameter_inequality (Cf Cv x : ℝ) (g E : ℕ) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv) (hx : 1 ≤ x)
    (hE : 14 ≤ E) (hN : Cf * (Cv * 2 ^ g + ((E * g : ℕ) : ℝ) + 1) ≤ x) :
    Cf * (x ^ 4) ^ 3 * (Cv * 2 ^ g + ((E * g : ℕ) : ℝ) * x + 1) ≤ x ^ E := by
  have hK0 : 0 ≤ Cv * 2 ^ g := mul_nonneg hCv (by positivity)
  have hEg : (0 : ℝ) ≤ ((E * g : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK : Cv * 2 ^ g + ((E * g : ℕ) : ℝ) * x + 1 ≤ (Cv * 2 ^ g + ((E * g : ℕ) : ℝ) + 1) * x := by
    nlinarith [mul_le_mul_of_nonneg_left hx hK0]
  have hx13 : 0 ≤ x ^ 13 := pow_nonneg (by linarith) 13
  calc Cf * (x ^ 4) ^ 3 * (Cv * 2 ^ g + ((E * g : ℕ) : ℝ) * x + 1)
      ≤ Cf * (x ^ 4) ^ 3 * ((Cv * 2 ^ g + ((E * g : ℕ) : ℝ) + 1) * x) :=
        mul_le_mul_of_nonneg_left hK (mul_nonneg hCf (by positivity))
    _ = (Cf * (Cv * 2 ^ g + ((E * g : ℕ) : ℝ) + 1)) * x ^ 13 := by ring
    _ ≤ x * x ^ 13 := mul_le_mul_of_nonneg_right hN hx13
    _ = x ^ 14 := by ring
    _ ≤ x ^ E := pow_le_pow_right₀ hx hE

theorem box_count_le_pow (K1 m a a' B : ℕ) (Q : ℝ) (hQ : 1 ≤ Q) (hB : (B : ℝ) ≤ Q ^ a)
    (hK : (K1 : ℝ) * 3 ^ m ≤ Q) (ha : a * m + 1 ≤ a') :
    ((K1 * (2 * B + 1) ^ m : ℕ) : ℝ) ≤ Q ^ a' := by
  push_cast
  have hQa : 1 ≤ Q ^ a := one_le_pow₀ hQ
  have h1 : (2 * (B : ℝ) + 1) ≤ 3 * Q ^ a := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  calc (K1 : ℝ) * (2 * B + 1) ^ m ≤ K1 * (3 * Q ^ a) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 m) (Nat.cast_nonneg _)
    _ = (K1 * 3 ^ m) * Q ^ (a * m) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ Q * Q ^ (a * m) := mul_le_mul_of_nonneg_right hK (pow_nonneg hQ0 _)
    _ = Q ^ (a * m + 1) := by ring
    _ ≤ Q ^ a' := pow_le_pow_right₀ hQ ha

theorem denominator_product_le_exp_pow (x : ℝ) (A C' e d Lc : ℕ) (hx : 1 ≤ x) (hxN : 2 * (C' : ℝ) + A + 1 ≤ x)
    (hL : (Lc : ℝ) ≤ Real.exp (x ^ 3) + 1) (he : e ≤ Lc ^ C') (hd : (d : ℝ) ≤ x ^ A) :
    ((e * d : ℕ) : ℝ) ≤ Real.exp (x ^ (A + 5)) := by
  have hx0 : 0 ≤ x := by linarith
  have hL' : (Lc : ℝ) ≤ Real.exp (x ^ 3 + 1) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h3 : 1 ≤ Real.exp (x ^ 3) := Real.one_le_exp (by positivity)
    rw [Real.exp_add]; nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (x ^ 3)).le]
  have he' : (e : ℝ) ≤ Real.exp (C' * (x ^ 3 + 1)) := by
    rw [Real.exp_nat_mul]
    calc (e : ℝ) ≤ (Lc : ℝ) ^ C' := by exact_mod_cast he
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hL' C'
  have hd' : (d : ℝ) ≤ Real.exp (A * x) := hd.trans (pow_le_exp_nat_mul x hx0 A)
  have hpoly : (C' : ℝ) * (x ^ 3 + 1) + A * x ≤ x ^ (A + 5) := by
    have h5 : x ^ 5 ≤ x ^ (A + 5) := pow_le_pow_right₀ hx (by omega)
    have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx
    have hx2' : 1 ≤ x ^ 2 := one_le_pow₀ hx
    have hx3x : x ≤ x ^ 3 := by nlinarith
    have hx2 : x ≤ x ^ 2 := by nlinarith
    have hC : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
    have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have h6 : (C' : ℝ) * (x ^ 3 + 1) + A * x ≤ (2 * C' + A) * x ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hx3 hC, mul_le_mul_of_nonneg_left hx3x hA]
    have h7 : (2 * (C' : ℝ) + A) * x ^ 3 ≤ x ^ 2 * x ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [show x ^ 5 = x ^ 2 * x ^ 3 by ring]
  push_cast
  calc (e : ℝ) * d ≤ Real.exp (C' * (x ^ 3 + 1)) * Real.exp (A * x) :=
        mul_le_mul he' hd' (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (C' * (x ^ 3 + 1) + A * x) := by rw [Real.exp_add]
    _ ≤ Real.exp (x ^ (A + 5)) := Real.exp_le_exp.mpr hpoly

theorem polynomial_bound_le_exp_sq (Cf K0 x N : ℝ) (av : ℕ) (hCf : 0 ≤ Cf) (hK0 : 0 ≤ K0) (hx : 1 ≤ x)
    (hN : ∀ y ≥ N, (2 * Cf * (K0 + 3 * av)) * y ^ 7 ≤ Real.exp y) (hxN : N ≤ x) :
    (x + 1) * (Cf * (x ^ 4) ^ 3 * (K0 + av * (2 * x + 1))) ≤ Real.exp (x ^ 2) := by
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hav : (0 : ℝ) ≤ av := Nat.cast_nonneg _
  have hlin : K0 + av * (2 * x + 1) ≤ (K0 + 3 * av) * x := by
    nlinarith [mul_le_mul_of_nonneg_left hx hK0, mul_le_mul_of_nonneg_left hx hav]
  have hx12 : 0 ≤ x ^ 12 := by positivity
  have e : (x ^ 4) ^ 3 = x ^ 12 := by ring
  calc (x + 1) * (Cf * (x ^ 4) ^ 3 * (K0 + av * (2 * x + 1)))
      ≤ (2 * x) * (Cf * x ^ 12 * ((K0 + 3 * av) * x)) := by
        rw [e]
        apply mul_le_mul (by linarith) _ (mul_nonneg (mul_nonneg hCf hx12)
          (add_nonneg hK0 (mul_nonneg hav (by linarith)))) (by linarith)
        exact mul_le_mul_of_nonneg_left hlin (mul_nonneg hCf hx12)
    _ = (2 * Cf * (K0 + 3 * av)) * (x ^ 2) ^ 7 := by ring
    _ ≤ Real.exp (x ^ 2) := hN _ (hxN.trans hx2)

theorem small_value_exponent_le_neg_exp_sq (x c L₂ L : ℝ) (ν : ℕ) (hxν : x = ν) (hx : 1 ≤ x) (hc : 0 < c) (hc1 : c ≤ 1)
    (hL₂ : 0 ≤ L₂) (hP : (x + 1) * L₂ ≤ Real.exp (x ^ 2)) (hxc : 2 - Real.log c ≤ x)
    (hL : Real.exp (x ^ 3) ≤ L) : x * L₂ - c ^ ν * (L - L₂) ≤ -Real.exp (x ^ 2) := by
  have hl : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
  have hcν : c ^ ν = Real.exp (x * Real.log c) := by
    rw [hxν, Real.exp_nat_mul, Real.exp_log hc]
  have hexp : x ^ 2 + 1 ≤ x ^ 3 + x * Real.log c := by
    have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
    have h1 : (2 - Real.log c) * x ^ 2 ≤ x * x ^ 2 :=
      mul_le_mul_of_nonneg_right hxc (by positivity)
    have hxx : x ≤ x ^ 2 := by nlinarith
    have h2 : Real.log c * x ^ 2 ≤ Real.log c * x := mul_le_mul_of_nonpos_left hxx hl
    nlinarith [show x ^ 3 = x * x ^ 2 by ring]
  have norms_le_uniformBound : 2 * Real.exp (x ^ 2) ≤ c ^ ν * L := by
    have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc 2 * Real.exp (x ^ 2) ≤ Real.exp 1 * Real.exp (x ^ 2) :=
          mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
      _ = Real.exp (x ^ 2 + 1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (x ^ 3 + x * Real.log c) := Real.exp_le_exp.mpr hexp
      _ = Real.exp (x * Real.log c) * Real.exp (x ^ 3) := by rw [← Real.exp_add]; ring_nf
      _ ≤ c ^ ν * L := by rw [← hcν]; exact mul_le_mul_of_nonneg_left hL (pow_nonneg hc.le _)
  have hcL : c ^ ν * L₂ ≤ L₂ := by
    have : c ^ ν ≤ 1 := pow_le_one₀ hc.le hc1
    nlinarith
  nlinarith

end MumfordTateTateForms
