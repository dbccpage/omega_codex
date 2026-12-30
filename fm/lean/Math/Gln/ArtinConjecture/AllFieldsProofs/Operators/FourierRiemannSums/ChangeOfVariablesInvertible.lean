import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.ChangeOfVariablesPrimeScaling
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
open Matrix
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums
variable {D : Type} [Fintype D] [DecidableEq D] {𝕜 : Type} [Field 𝕜]

theorem jInt_of_val_zero {j : ℕ} (hj : j.Prime) {x : ℚ} (hx : padicValRat j x = 0) : JInt j 0 x := by
  haveI : Fact j.Prime := ⟨hj⟩
  have hden : ¬ j ∣ x.den := fun h => by
    have hnum : ¬ (j : ℤ) ∣ x.num := fun h' => by
      have h1 : j ∣ x.num.natAbs := Int.natCast_dvd.1 h'
      exact hj.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 x.reduced) h)
    have h2 : padicValInt j x.num = 0 := padicValInt.eq_zero_of_not_dvd hnum
    have h3 : 1 ≤ padicValNat j x.den := one_le_padicValNat_of_dvd x.den_nz h
    unfold padicValRat at hx
    rw [h2] at hx
    omega
  exact ⟨x.num, x.den, hden, by rw [pow_zero, one_mul]; exact Rat.mul_den_eq_num x⟩

theorem scale_pow (k : D) (r : ℚ) (n : ℕ) :
    diagonal (Function.update (1 : D → ℚ) k r) ^ n = diagonal (Function.update (1 : D → ℚ) k (r ^ n)) := by
  induction n with
  | zero => simp only [pow_zero]; rw [show Function.update (1 : D → ℚ) k 1 = 1 by simp]; exact diagonal_one.symm
  | succ n ih => rw [pow_succ, ih, scale_mul_scale, pow_succ]

theorem changeOfVar_pow {j : ℕ} (hj : j.Prime) (hj𝕜 : (j : 𝕜) ≠ 0) {B : Matrix D D ℚ} (h : ChV D j 𝕜 B) (hd : B.det ≠ 0) :
    ∀ n : ℕ, ChV D j 𝕜 (B ^ n)
  | 0 => by rw [pow_zero]; exact changeOfVar_one j
  | n + 1 => by
    rw [pow_succ]
    exact changeOfVar_mul hj hj𝕜 (changeOfVar_pow hj hj𝕜 h hd n) h (by rw [det_pow]; exact pow_ne_zero _ hd) hd

theorem scale_inv_j {j : ℕ} (hj : j.Prime) (hj𝕜 : (j : 𝕜) ≠ 0) (k : D) :
    ChV D j 𝕜 (diagonal (Function.update (1 : D → ℚ) k (j : ℚ)⁻¹)) := by
  have hjQ : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne_zero
  have one : Function.update (1 : D → ℚ) k 1 = 1 := by simp
  refine changeOfVar_of_inv hj hj𝕜 (scale_j hj k) ?_ ?_
  · rw [scale_mul_scale, mul_inv_cancel₀ hjQ, one]; exact diagonal_one
  · rw [scale_mul_scale, inv_mul_cancel₀ hjQ, one]; exact diagonal_one

theorem changeOfVar_scale {j : ℕ} (hj : j.Prime) (hj𝕜 : (j : 𝕜) ≠ 0) (k : D) {r : ℚ} (hr : r ≠ 0) :
    ChV D j 𝕜 (diagonal (Function.update (1 : D → ℚ) k r)) := by
  haveI : Fact j.Prime := ⟨hj⟩
  have hjQ : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne_zero
  have unit : ∀ u : ℚ, u ≠ 0 → padicValRat j u = 0 → ChV D j 𝕜 (diagonal (Function.update (1 : D → ℚ) k u)) := fun u hu hv =>
    changeOfVar_scale_unit hj k hu (jInt_of_val_zero hj hv) (jInt_of_val_zero hj (by rw [padicValRat.inv, hv, neg_zero]))
  have dS : ∀ t : ℚ, (diagonal (Function.update (1 : D → ℚ) k t)).det = t := fun t => det_scale k t
  rcases le_or_gt 0 (padicValRat j r) with hv | hv
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hv
    have hu : r / (j : ℚ) ^ n ≠ 0 := div_ne_zero hr (pow_ne_zero _ hjQ)
    have hvu : padicValRat j (r / (j : ℚ) ^ n) = 0 := by
      rw [padicValRat.div hr (pow_ne_zero _ hjQ), padicValRat.pow (q := (j : ℚ)), padicValRat.self hj.one_lt, hn]; ring
    have e : diagonal (Function.update (1 : D → ℚ) k r) =
        diagonal (Function.update (1 : D → ℚ) k (r / (j : ℚ) ^ n)) * diagonal (Function.update (1 : D → ℚ) k (j : ℚ)) ^ n := by
      rw [scale_pow, scale_mul_scale, div_mul_cancel₀ _ (pow_ne_zero _ hjQ)]
    rw [e]
    exact changeOfVar_mul hj hj𝕜 (unit _ hu hvu) (changeOfVar_pow hj hj𝕜 (scale_j hj k) (by rw [dS]; exact hjQ) n) (by rw [dS]; exact hu)
      (by rw [det_pow, dS]; exact pow_ne_zero _ hjQ)
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hv.le
    have hu : r * (j : ℚ) ^ n ≠ 0 := mul_ne_zero hr (pow_ne_zero _ hjQ)
    have hvu : padicValRat j (r * (j : ℚ) ^ n) = 0 := by
      rw [padicValRat.mul hr (pow_ne_zero _ hjQ), padicValRat.pow (q := (j : ℚ)), padicValRat.self hj.one_lt, hn]; ring
    have e : diagonal (Function.update (1 : D → ℚ) k r) =
        diagonal (Function.update (1 : D → ℚ) k (r * (j : ℚ) ^ n)) * diagonal (Function.update (1 : D → ℚ) k (j : ℚ)⁻¹) ^ n := by
      rw [scale_pow, scale_mul_scale, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hjQ)]
    rw [e]
    exact changeOfVar_mul hj hj𝕜 (unit _ hu hvu) (changeOfVar_pow hj hj𝕜 (scale_inv_j hj hj𝕜 k) (by rw [dS]; exact inv_ne_zero hjQ) n)
      (by rw [dS]; exact hu) (by rw [det_pow, dS]; exact pow_ne_zero _ (inv_ne_zero hjQ))

theorem changeOfVar_diagonal {j : ℕ} (hj : j.Prime) (hj𝕜 : (j : 𝕜) ≠ 0) (d : D → ℚ) (hd : ∀ a, d a ≠ 0) : ChV D j 𝕜 (diagonal d) := by
  have key : ∀ s : Finset D, ChV D j 𝕜 (diagonal fun a => if a ∈ s then d a else 1) ∧
      (diagonal fun a => if a ∈ s then d a else 1).det ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, if_false]; exact ⟨by rw [show (diagonal fun _ : D => (1 : ℚ)) = 1 from diagonal_one]; exact changeOfVar_one j, by simp⟩
    | insert k s hk ih =>
      have e : (diagonal fun a => if a ∈ insert k s then d a else 1) =
          (diagonal fun a => if a ∈ s then d a else 1) * diagonal (Function.update (1 : D → ℚ) k (d k)) := by
        rw [diagonal_mul_diagonal]; congr 1; funext a
        rcases eq_or_ne a k with rfl | ha
        · simp [hk]
        · simp [ha, Function.update_of_ne ha]
      rw [e]
      have h2 : (diagonal (Function.update (1 : D → ℚ) k (d k))).det ≠ 0 := by rw [det_scale]; exact hd k
      exact ⟨changeOfVar_mul hj hj𝕜 ih.1 (changeOfVar_scale hj hj𝕜 k (hd k)) ih.2 h2, by rw [det_mul]; exact mul_ne_zero ih.2 h2⟩
  simpa using (key Finset.univ).1

theorem transvection_conj (i k : D) (hik : i ≠ k) (a : ℚ) (ha : a ≠ 0) (c : ℚ) :
    transvection i k c = diagonal (Function.update (1 : D → ℚ) k a) * transvection i k (a * c) *
      diagonal (Function.update (1 : D → ℚ) k a⁻¹) := by
  ext x y
  rw [mul_diagonal, diagonal_mul]
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Function.update_apply, Pi.one_apply]
  by_cases hx : x = k
  · subst hx
    by_cases hy : y = x
    · subst hy; simp [ha, Ne.symm hik, hik]
    · simp [hy, Ne.symm hy, Ne.symm hik, hik]
  · by_cases hy : y = k
    · subst hy
      by_cases hi : i = x
      · subst hi; simp [hx, ha]; field_simp
      · simp [hx, hi, Ne.symm hx]
    · simp [hx, hy, Ne.symm hy]

theorem changeOfVar_transvection {j : ℕ} (hj : j.Prime) (hj𝕜 : (j : 𝕜) ≠ 0) {i k : D} (hik : i ≠ k) (c : ℚ) :
    ChV D j 𝕜 (transvection i k c) := by
  have hjQ : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne_zero
  set s := padicValNat j c.den
  have ha : (j : ℚ) ^ s ≠ 0 := pow_ne_zero _ hjQ
  rw [transvection_conj i k hik ((j : ℚ) ^ s) ha c]
  have d1 : (diagonal (Function.update (1 : D → ℚ) k ((j : ℚ) ^ s))).det ≠ 0 := by rw [det_scale]; exact ha
  have d2 : (diagonal (Function.update (1 : D → ℚ) k ((j : ℚ) ^ s)⁻¹)).det ≠ 0 := by rw [det_scale]; exact inv_ne_zero ha
  have dT : (transvection i k ((j : ℚ) ^ s * c)).det ≠ 0 := by rw [det_transvection_of_ne i k hik]; exact one_ne_zero
  refine changeOfVar_mul hj hj𝕜 (changeOfVar_mul hj hj𝕜 (changeOfVar_scale hj hj𝕜 k ha) (transvection_int hj hik (jInt_pow_den hj c)) d1 dT)
    (changeOfVar_scale hj hj𝕜 k (inv_ne_zero ha)) (by rw [det_mul]; exact mul_ne_zero d1 dT) d2

theorem changeOfVar_prod_transvections {j : ℕ} (hj : j.Prime) (hj𝕜 : (j : 𝕜) ≠ 0) (L : List (Matrix.TransvectionStruct D ℚ)) :
    ChV D j 𝕜 (L.map Matrix.TransvectionStruct.toMatrix).prod ∧ ((L.map Matrix.TransvectionStruct.toMatrix).prod).det ≠ 0 := by
  induction L with
  | nil => exact ⟨by simpa using changeOfVar_one (D := D) (𝕜 := 𝕜) j, by simp⟩
  | cons t L ih =>
    have dt : t.toMatrix.det ≠ 0 := by rw [Matrix.TransvectionStruct.det]; exact one_ne_zero
    simp only [List.map_cons, List.prod_cons]
    exact ⟨changeOfVar_mul hj hj𝕜 (changeOfVar_transvection hj hj𝕜 t.hij t.c) ih.1 dt ih.2, by rw [det_mul]; exact mul_ne_zero dt ih.2⟩

theorem changeOfVariables_of_det_ne_zero {j : ℕ} (hj : j.Prime) (hj𝕜 : (j : 𝕜) ≠ 0) (B : Matrix D D ℚ) (hB : B.det ≠ 0) : ChV D j 𝕜 B := by
  obtain ⟨L, L', d, e⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec B
  have h1 := changeOfVar_prod_transvections (𝕜 := 𝕜) hj hj𝕜 L
  have h2 := changeOfVar_prod_transvections (𝕜 := 𝕜) hj hj𝕜 L'
  have hdd : (diagonal d).det ≠ 0 := by
    intro h0; apply hB; rw [e, det_mul, det_mul, h0, mul_zero, zero_mul]
  have hd : ∀ a, d a ≠ 0 := fun a h0 => hdd (by rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ a) h0)
  rw [e]
  exact changeOfVar_mul hj hj𝕜 (changeOfVar_mul hj hj𝕜 h1.1 (changeOfVar_diagonal hj hj𝕜 d hd) h1.2 hdd) h2.1 (by rw [det_mul]; exact mul_ne_zero h1.2 hdd) h2.2

end ArtinAllFieldsProofs.AdelicMatrixGridSums
