import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CutoffKernel

open Matrix

namespace GeneralLinearForms.Proofs₂.ParameterTestIntegral
variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}

theorem absorb {S e : ℝ} (hS : 0 ≤ S) (he : e ≤ 1 / 2) (h : S ≤ e + e * S) : S ≤ 2 * e := by
  nlinarith [mul_le_mul_of_nonneg_right he hS]

theorem sum_le_card {f : Fin N → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : ∑ a, f a ≤ N * c := by
  calc ∑ a, f a ≤ ∑ _a : Fin N, c := Finset.sum_le_sum fun a _ => h a
    _ = N * c := by simp

theorem norm_factors_sub_one_le (u v H τ : Matrix (Fin N) (Fin N) 𝕜) (e : ℝ)
    (hu : ∀ a b, b ≤ a → u a b = if a = b then 1 else 0) (hv : ∀ a b, b < a → v a b = 0)
    (hH : ∀ a b, a ≠ b → (H * Hᴴ) a b = 0) (h1 : H = u * τ) (h2 : τ = v * H)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hτ : ∀ a b, ‖(τ - 1) a b‖ ≤ e) (hN : N * ((N + 2) * e) ≤ 1 / 2) :
    (∀ a b, ‖(u - 1) a b‖ ≤ 2 * (N * ((N + 2) * e))) ∧
      ∀ a b, ‖(H - 1) a b‖ ≤ e + 4 * (N * ((N + 2) * e)) := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, τ = 1 + ρ := ⟨τ - 1, by simp⟩
  obtain ⟨n, rfl⟩ : ∃ n, u = 1 + n := ⟨u - 1, by simp⟩
  obtain ⟨E, hE⟩ : ∃ E, (1 + ρ) * (1 + ρ)ᴴ = 1 + E := ⟨(1 + ρ) * (1 + ρ)ᴴ - 1, by simp⟩
  simp only [add_sub_cancel_left] at hτ ⊢
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (N + 2) * e := ⟨_, rfl⟩
  rw [← hd] at hN ⊢
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hEd : ∀ a b, ‖E a b‖ ≤ d := by
    intro a b
    have : E = ρ + ρᴴ + ρ * ρᴴ := by
      have : E = (1 + ρ) * (1 + ρ)ᴴ - 1 := by rw [hE]; simp
      rw [this]; simp [Matrix.mul_add, Matrix.add_mul, conjTranspose_add]; abel
    rw [this]
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply]
    calc _ ≤ ‖ρ a b‖ + ‖star (ρ b a)‖ + ‖∑ l, ρ a l * star (ρ b l)‖ := norm_add₃_le
      _ ≤ e + e + N * (e * e) := by
        gcongr
        · exact hτ a b
        · rw [norm_star]; exact hτ b a
        · refine (norm_sum_le _ _).trans (sum_le_card fun l => ?_)
          rw [norm_mul, norm_star]; exact mul_le_mul (hτ a l) (hτ b l) (norm_nonneg _) he
      _ ≤ d := by
        have h3 : e * e ≤ e := by nlinarith
        have := mul_le_mul_of_nonneg_left h3 hN0
        rw [hd]; nlinarith
  have hz : ∀ a b, a < b → ((1 + n) * ((1 + ρ) * (1 + ρ)ᴴ) : Matrix (Fin N) (Fin N) 𝕜) a b = 0 := by
    intro a b hab
    have : (1 + n) * ((1 + ρ) * (1 + ρ)ᴴ) = (H * Hᴴ) * vᴴ := by
      rw [← Matrix.mul_assoc, ← h1, h2, conjTranspose_mul, Matrix.mul_assoc]
    rw [this, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : a = l
    · subst hl; rw [conjTranspose_apply, hv b a hab, star_zero, mul_zero]
    · rw [hH a l hl, zero_mul]
  have hn0 : ∀ a b, b ≤ a → n a b = 0 := by
    intro a b hab
    have := hu a b hab
    rw [Matrix.add_apply, Matrix.one_apply] at this
    simpa using this
  have hS0 : ∀ a, 0 ≤ ∑ l, ‖n a l‖ := fun a => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hnb : ∀ a b, ‖n a b‖ ≤ d + d * ∑ l, ‖n a l‖ := by
    intro a b
    have hS := hS0 a
    rcases le_or_gt b a with hab | hab
    · rw [hn0 a b hab, norm_zero]; positivity
    · have h := hz a b hab
      rw [hE, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one] at h
      simp only [Matrix.add_apply, Matrix.one_apply, if_neg hab.ne, zero_add, Matrix.mul_apply] at h
      have : n a b = -(E a b) - ∑ l, n a l * E l b := by linear_combination h
      rw [this]
      calc _ ≤ ‖E a b‖ + ∑ l, ‖n a l * E l b‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_neg]; gcongr; exact norm_sum_le _ _
        _ ≤ d + ∑ l, d * ‖n a l‖ := by
            gcongr with l
            · exact hEd a b
            · rw [norm_mul, mul_comm]; gcongr; exact hEd l b
        _ = _ := by rw [Finset.mul_sum]
  have hS : ∀ a, ∑ l, ‖n a l‖ ≤ 2 * (N * d) := by
    intro a
    refine absorb (hS0 a) hN ?_
    have := sum_le_card (hnb a)
    linarith [this, mul_assoc (N : ℝ) d (∑ l, ‖n a l‖), mul_add (N : ℝ) d (d * ∑ l, ‖n a l‖)]
  have hnn : ∀ a b, ‖n a b‖ ≤ 2 * (N * d) := fun a b =>
    (Finset.single_le_sum (f := fun l => ‖n a l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans (hS a)
  refine ⟨hnn, fun a b => ?_⟩
  have : H - 1 = ρ + n + n * ρ := by
    rw [h1]; simp [Matrix.mul_add, Matrix.add_mul]; abel
  rw [this]
  simp only [Matrix.add_apply, Matrix.mul_apply]
  calc _ ≤ ‖ρ a b‖ + ‖n a b‖ + ‖∑ l, n a l * ρ l b‖ := norm_add₃_le
    _ ≤ e + 2 * (N * d) + 2 * (N * d) := by
      gcongr
      · exact hτ a b
      · exact hnn a b
      · refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun l _ => ?_) (hS a))
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) ((hτ l b).trans he1)
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.ParameterTestIntegral
