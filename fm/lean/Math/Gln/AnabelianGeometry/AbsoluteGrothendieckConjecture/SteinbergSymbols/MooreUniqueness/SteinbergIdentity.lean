import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.Basic
namespace AbsoluteGrothendieck.LocalSteinbergForms.MooreSteinbergUniqueness₂
noncomputable section
open AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
section alg
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {b : UnitsModPowers K p →+ UnitsModPowers K p →+ ZMod p}

theorem steinberg_apply_one_sub (hb : Steinberg p b) (x : K) : b (cl p x) (cl p (1 - x)) = 0 := by
  by_cases hx : x = 0
  · simp [hx, cl_zero]
  by_cases h1 : 1 - x = 0
  · simp [h1, cl_zero]
  rw [cl_of_ne hx, cl_of_ne h1]
  exact hb _ _ (by simp)

theorem steinberg_apply_neg (hb : Steinberg p b) (x : K) : b (cl p x) (cl p (-x)) = 0 := by
  by_cases hx : x = 0
  · simp [hx, cl_zero]
  by_cases h1 : x = 1
  · simp [h1, cl_one]
  have h1' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h2 : 1 - x⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply h1; rw [eq_comm, inv_eq_one] at h; exact h
  have e : -x = (1 - x) / (1 - x⁻¹) := by
    rw [eq_div_iff h2, mul_sub, mul_one, neg_mul, mul_inv_cancel₀ hx]; ring
  have hi : cl p x = - cl p x⁻¹ := by rw [cl_inv, neg_neg]
  have h3 : b (cl p x⁻¹) (cl p (1 - x⁻¹)) = 0 := steinberg_apply_one_sub hb x⁻¹
  rw [e, cl_div h1' h2, map_sub, steinberg_apply_one_sub hb x, zero_sub, hi, map_neg, AddMonoidHom.neg_apply, h3]
  simp

theorem steinberg_apply_self (hp : Odd p) (hb : Steinberg p b) (w : UnitsModPowers K p) : b w w = 0 := by
  obtain ⟨x, -, rfl⟩ := cl_surj w
  have := steinberg_apply_neg hb x
  rwa [cl_neg hp] at this

theorem steinberg_skew_symm (hp : Odd p) (hb : Steinberg p b) (x y : UnitsModPowers K p) : b x y = - b y x := by
  have h := steinberg_apply_self hp hb (x + y)
  simp only [map_add, AddMonoidHom.add_apply, steinberg_apply_self hp hb x, steinberg_apply_self hp hb y, zero_add, add_zero] at h
  linear_combination h

theorem steinberg_one_sub_apply (hp : Odd p) (hb : Steinberg p b) (x : K) : b (cl p (1 - x)) (cl p x) = 0 := by
  rw [steinberg_skew_symm hp hb, steinberg_apply_one_sub hb, neg_zero]

theorem steinberg_one_sub_mul_identity (hb : Steinberg p b) {A B : K} (hA0 : A ≠ 0) (hA : 1 - A ≠ 0) (hB : 1 - B ≠ 0)
    (hAB : 1 - A * B ≠ 0) :
    b (cl p (1 - A) - cl p (1 - A * B)) (cl p A + cl p (1 - B) - cl p (1 - A * B)) = 0 := by
  have h := steinberg_apply_one_sub hb ((1 - A) / (1 - A * B))
  have e : 1 - (1 - A) / (1 - A * B) = A * (1 - B) / (1 - A * B) := by
    rw [eq_div_iff hAB, sub_mul, div_mul_cancel₀ _ hAB]; ring
  rw [e, cl_div hA hAB, cl_div (mul_ne_zero hA0 hB) hAB, cl_mul hA0 hB] at h
  exact h
end alg

section loc
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K] {ρ : ℝ} {e : ℕ}
  {b : UnitsModPowers K p →+ UnitsModPowers K p →+ ZMod p}

theorem norm_lt_one_of_norm_le_pow (h0 : 0 < ρ) (h1 : ρ < 1) {i : ℕ} (hi : 1 ≤ i) {x : K} (hx : ‖x‖ ≤ ρ ^ i) : ‖x‖ < 1 :=
  hx.trans_lt (pow_lt_one₀ h0.le h1 (by omega))

theorem steinberg_one_sub_eq_zero_of_norm_mul_le (hp : Odd p) (hb : Steinberg p b) (F : FilB p K ρ e) {A B : K} (hA : ‖A‖ < 1)
    (hB : ‖B‖ < 1) (hAB : ‖A * B‖ ≤ ρ ^ (p * e + 1)) : b (cl p (1 - A)) (cl p (1 - B)) = 0 := by
  by_cases hA0 : A = 0
  · simp [hA0, cl_one]
  have h := steinberg_one_sub_mul_identity hb hA0 (one_sub_ne hA) (one_sub_ne hB)
    (one_sub_ne (by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hA hB.le))
  rw [cl_top F hAB, sub_zero, sub_zero, map_add, steinberg_one_sub_apply hp hb, zero_add] at h
  exact h

theorem steinberg_unitFiltration_orthogonal (hp : Odd p) (hb : Steinberg p b) (F : FilB p K ρ e) (h0 : 0 < ρ) (h1 : ρ < 1)
    (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : p * e < i + j) (w : UnitsModPowers K p) (hw : w ∈ U p K ρ i)
    (w' : UnitsModPowers K p) (hw' : w' ∈ U p K ρ j) : b w w' = 0 := by
  obtain ⟨A, hA, rfl⟩ := (mem_U h0 h1 hi).1 hw
  obtain ⟨B, hB, rfl⟩ := (mem_U h0 h1 hj).1 hw'
  refine steinberg_one_sub_eq_zero_of_norm_mul_le hp hb F (norm_lt_one_of_norm_le_pow h0 h1 hi hA) (norm_lt_one_of_norm_le_pow h0 h1 hj hB) ?_
  rw [norm_mul]
  calc ‖A‖ * ‖B‖ ≤ ρ ^ i * ρ ^ j := mul_le_mul hA hB (norm_nonneg _) (pow_nonneg h0.le _)
    _ = ρ ^ (i + j) := (pow_add _ _ _).symm
    _ ≤ ρ ^ (p * e + 1) := pow_le_pow_of_le_one h0.le h1.le (by omega)

theorem steinberg_one_sub_one_sub_eq (hp : Odd p) (hb : Steinberg p b) (F : FilB p K ρ e) (h0 : 0 < ρ) (h1 : ρ < 1)
    (i j : ℕ) (A B : K) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : p * e ≤ i + j) (hA0 : A ≠ 0)
    (hA : ‖A‖ ≤ ρ ^ i) (hB : ‖B‖ ≤ ρ ^ j) :
    b (cl p (1 - A)) (cl p (1 - B)) = b (cl p (1 - A * B)) (cl p A) := by
  have hAB : ‖A * B‖ ≤ ρ ^ (i + j) := by
    rw [norm_mul, pow_add]; exact mul_le_mul hA hB (norm_nonneg _) (pow_nonneg h0.le _)
  have h := steinberg_one_sub_mul_identity hb hA0 (one_sub_ne (norm_lt_one_of_norm_le_pow h0 h1 hi hA)) (one_sub_ne (norm_lt_one_of_norm_le_pow h0 h1 hj hB))
    (one_sub_ne (norm_lt_one_of_norm_le_pow h0 h1 (by omega) hAB))
  simp only [map_add, map_sub, AddMonoidHom.sub_apply] at h
  have e1 := steinberg_one_sub_apply hp hb A
  have e2 := steinberg_unitFiltration_orthogonal hp hb F h0 h1 i (i + j) hi (by omega) (by omega) _ (cl_mem_U hA) _ (cl_mem_U hAB)
  have e3 := steinberg_unitFiltration_orthogonal hp hb F h0 h1 (i + j) j (by omega) hj (by omega) _ (cl_mem_U hAB) _ (cl_mem_U hB)
  have e4 := steinberg_apply_self hp hb (cl p (1 - A * B))
  linear_combination h - e1 + e2 + e3 - e4
end loc
end
end AbsoluteGrothendieck.LocalSteinbergForms.MooreSteinbergUniqueness₂
