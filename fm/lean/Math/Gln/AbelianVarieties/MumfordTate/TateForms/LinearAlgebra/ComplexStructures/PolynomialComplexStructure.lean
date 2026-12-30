import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LieAlgebraBasis
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.ComplexStructures.EigenvalueBound

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem exists_sign (g : ℕ) (J : Type) [Fintype J] [DecidableEq J] {r : ℝ} (hr : 0 < r) :
    ∃ ε > (0 : ℝ), ∀ X : Mat ℝ (g + g), IsInSymplecticLieAlgebra X → nm (X - StandardAlternatingMatrix₂ ℝ g) ≤ ε → ∃ q : Polynomial ℝ,
      Polynomial.aeval X q * Polynomial.aeval X q = -1 ∧ nm (Polynomial.aeval X q - StandardAlternatingMatrix₂ ℝ g) ≤ r ∧
      ∀ W : Submodule ℝ (Ten ℝ J (g + g)), X ∈ stabL W → Polynomial.aeval X q ∈ stabL W := by
  obtain ⟨ε₀, hε₀, C, hC, hdiag⟩ := exists_complex_diagonalization_with_const g
  have hc0 : 0 ≤ nm (StandardAlternatingMatrix₂ ℝ g) := matrixNorm_nonneg₅ _
  have hm0 : 0 ≤ (Fintype.card J : ℝ) := by positivity
  have hnn0 : 0 ≤ ((g + g : ℕ) : ℝ) := by positivity
  have hA0 : 0 ≤ C * C * (1 + 2 * nm (StandardAlternatingMatrix₂ ℝ g)) := by positivity
  have hB : 0 < C * C * ((g + g : ℕ) : ℝ) * (C * C * (1 + 2 * nm (StandardAlternatingMatrix₂ ℝ g))) + 1 := by positivity
  refine ⟨min (min ε₀ 1) (min (1 / (4 * ((Fintype.card J : ℝ) + 1) *
      (C * C * (1 + 2 * nm (StandardAlternatingMatrix₂ ℝ g)) + 1)))
      (r / (C * C * ((g + g : ℕ) : ℝ) * (C * C * (1 + 2 * nm (StandardAlternatingMatrix₂ ℝ g))) + 1))),
    lt_min (lt_min hε₀ one_pos) (lt_min (by positivity) (div_pos hr hB)), fun X hX hXE => ?_⟩
  have hε1 : nm (X - StandardAlternatingMatrix₂ ℝ g) ≤ ε₀ := hXE.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεone : nm (X - StandardAlternatingMatrix₂ ℝ g) ≤ 1 := hXE.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεJ : nm (X - StandardAlternatingMatrix₂ ℝ g) ≤ 1 / (4 * ((Fintype.card J : ℝ) + 1) *
      (C * C * (1 + 2 * nm (StandardAlternatingMatrix₂ ℝ g)) + 1)) :=
    hXE.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεr : nm (X - StandardAlternatingMatrix₂ ℝ g) ≤
      r / (C * C * ((g + g : ℕ) : ℝ) * (C * C * (1 + 2 * nm (StandardAlternatingMatrix₂ ℝ g))) + 1) :=
    hXE.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨V, V', μ, hVV', hV'V, hXV, hnV, hnV'⟩ := hdiag X hX hε1
  set c := nm (StandardAlternatingMatrix₂ ℝ g) with hc
  set m : ℝ := (Fintype.card J : ℝ) with hm
  set nn : ℝ := ((g + g : ℕ) : ℝ) with hnn
  set A : ℝ := C * C * (1 + 2 * c) with hA
  set t := nm (X - StandardAlternatingMatrix₂ ℝ g) with ht
  have ht0 : 0 ≤ t := matrixNorm_nonneg₅ _
  have hXX : nm (X * X + 1) ≤ t * (1 + 2 * c) := by
    have e : X * X + 1 = (X - StandardAlternatingMatrix₂ ℝ g) * X + StandardAlternatingMatrix₂ ℝ g * (X - StandardAlternatingMatrix₂ ℝ g) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, symplecticForm_mul_self]; abel
    have hX' : nm X ≤ t + c := by
      calc nm X = nm ((X - StandardAlternatingMatrix₂ ℝ g) + StandardAlternatingMatrix₂ ℝ g) := by rw [sub_add_cancel]
        _ ≤ t + c := nm_add _ _
    rw [e]
    calc nm ((X - StandardAlternatingMatrix₂ ℝ g) * X + StandardAlternatingMatrix₂ ℝ g * (X - StandardAlternatingMatrix₂ ℝ g))
        ≤ nm ((X - StandardAlternatingMatrix₂ ℝ g) * X) + nm (StandardAlternatingMatrix₂ ℝ g * (X - StandardAlternatingMatrix₂ ℝ g)) := nm_add _ _
      _ ≤ t * (t + c) + c * t :=
          add_le_add ((matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_left hX' ht0)) (matrixNorm_mul_le₄ _ _)
      _ ≤ t * (1 + 2 * c) := by nlinarith
  have hδ : ∀ a, |(|μ a| - 1)| ≤ A * t := by
    intro a
    refine (abs_abs_sub_one_le_abs_sq_sub_one (μ a)).trans ((eigenvalue_bound_of_diagonalization hV'V hXV a).trans ?_)
    calc nm V' * nm (X * X + 1) * nm V ≤ C * (t * (1 + 2 * c)) * C :=
          mul_le_mul (mul_le_mul hnV' hXX (matrixNorm_nonneg₅ _) hC.le) hnV (matrixNorm_nonneg₅ _)
            (mul_nonneg hC.le (mul_nonneg ht0 (by positivity)))
      _ = A * t := by rw [hA]; ring
  have hAt : A * t ≤ 1 / (4 * (m + 1)) := by
    calc A * t ≤ A * (1 / (4 * (m + 1) * (A + 1))) := mul_le_mul_of_nonneg_left hεJ hA0
      _ ≤ 1 / (4 * (m + 1)) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hδ4 : A * t ≤ 1 / 4 :=
    hAt.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have h2m : 2 * m * (A * t) < 1 := by
    calc 2 * m * (A * t) ≤ 2 * m * (1 / (4 * (m + 1))) :=
          mul_le_mul_of_nonneg_left hAt (by positivity)
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  choose k hk using fun a => exists_sign_near_of_abs_near_one (μ a) (A * t) (hδ a) hδ4
  have hμ0 : ∀ a, μ a ≠ 0 := by
    intro a h0
    have := hδ a
    rw [h0, abs_zero, zero_sub, abs_neg, abs_one] at this
    linarith
  obtain ⟨h, hh⟩ := exists_polynomial_eval_eq_of_compatible (fun a => -(μ a) ^ 2) (fun a => 1 / |μ a|) (fun i j hij => by
    have e : μ i ^ 2 = μ j ^ 2 := by
      have := hij
      simp only [neg_inj] at this
      exact this
    show 1 / |μ i| = 1 / |μ j|
    rw [(sq_eq_sq_iff_abs_eq_abs (μ i) (μ j)).1 e])
  have hh' : ∀ a, h.eval (-(μ a ^ 2)) = 1 / |μ a| := fun a => hh a
  set q := Polynomial.X * h.comp (Polynomial.X ^ 2) with hq
  have hval : ∀ a, Polynomial.aeval (I * (μ a : ℂ)) q = I * ((k a : ℝ) : ℂ) := by
    intro a
    rw [hq, aeval_odd_polynomial_imaginary, hh' a]
    have e : ((k a : ℤ) : ℝ) = μ a / |μ a| := by
      rw [eq_div_iff (abs_pos.2 (hμ0 a)).ne']; exact (hk a).2.2
    rw [e]; push_cast; ring
  have hqX : cx (Polynomial.aeval X q) = V * diagonal (fun a => I * ((k a : ℝ) : ℂ)) * V' := by
    rw [complexify_matrix_aeval, hXV, aeval_conj_of_two_sided_inverse hVV' hV'V, aeval_complex_diagonal]
    simp only [hval]
  have hsq : Polynomial.aeval X q * Polynomial.aeval X q = -1 := by
    apply Matrix.map_injective Complex.ofReal_injective
    show cx (Polynomial.aeval X q * Polynomial.aeval X q) = cx (-1)
    rw [complexifyMatrix_mul₂, hqX, complexify_matrix_neg, complexify_matrix_one]
    have hdd : diagonal (fun a => I * ((k a : ℝ) : ℂ)) * diagonal (fun a => I * ((k a : ℝ) : ℂ)) =
        -1 := by
      rw [diagonal_mul_diagonal]
      have e : (fun a => I * ((k a : ℝ) : ℂ) * (I * ((k a : ℝ) : ℂ))) = fun _ => -1 := by
        funext a
        have hk2 : ((k a : ℝ) : ℂ) * ((k a : ℝ) : ℂ) = 1 := by
          rcases (hk a).1 with h1 | h1 <;> simp [h1]
        calc I * ((k a : ℝ) : ℂ) * (I * ((k a : ℝ) : ℂ)) =
            (I * I) * (((k a : ℝ) : ℂ) * ((k a : ℝ) : ℂ)) := by ring
          _ = -1 := by rw [hk2, I_mul_I, mul_one]
      rw [e]
      ext i j
      by_cases hij : i = j <;> simp [diagonal_apply, hij]
    calc V * diagonal (fun a => I * ((k a : ℝ) : ℂ)) * V' *
          (V * diagonal (fun a => I * ((k a : ℝ) : ℂ)) * V') =
        V * (diagonal (fun a => I * ((k a : ℝ) : ℂ)) *
          diagonal (fun a => I * ((k a : ℝ) : ℂ))) * V' := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc V' V, hV'V, Matrix.one_mul]
      _ = -1 := by rw [hdd, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hVV']
  have hbd : nm (Polynomial.aeval X q - StandardAlternatingMatrix₂ ℝ g) ≤ r := by
    have e1 : Polynomial.aeval X q - StandardAlternatingMatrix₂ ℝ g = (Polynomial.aeval X q - X) + (X - StandardAlternatingMatrix₂ ℝ g) := by abel
    have e2 : cx (Polynomial.aeval X q - X) =
        V * diagonal (fun a => I * ((k a : ℝ) : ℂ) - I * (μ a : ℂ)) * V' := by
      rw [complexify_matrix_sub, hqX, hXV, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [diagonal_apply, hij]
    have e3 : nm (Polynomial.aeval X q - X) ≤ C * (nn * (A * t)) * C := by
      rw [← matrixNorm_complexify, e2]
      refine (matrixNorm_mul_le₄ _ _).trans (mul_le_mul ((matrixNorm_mul_le₄ _ _).trans
        (mul_le_mul hnV (entrySumNorm_diagonal_le fun a => ?_) (matrixNorm_nonneg₅ _) hC.le)) hnV' (matrixNorm_nonneg₅ _)
        (mul_nonneg hC.le (mul_nonneg hnn0 (mul_nonneg hA0 ht0))))
      rw [← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact (hk a).2.1
    rw [e1]
    calc nm (Polynomial.aeval X q - X + (X - StandardAlternatingMatrix₂ ℝ g))
        ≤ nm (Polynomial.aeval X q - X) + nm (X - StandardAlternatingMatrix₂ ℝ g) := nm_add _ _
      _ ≤ C * (nn * (A * t)) * C + t := add_le_add e3 le_rfl
      _ = (C * C * nn * A + 1) * t := by ring
      _ ≤ (C * C * nn * A + 1) * (r / (C * C * nn * A + 1)) :=
          mul_le_mul_of_nonneg_left hεr hB.le
      _ = r := by field_simp
  refine ⟨q, hsq, hbd, fun W hXW => ?_⟩
  have hmap : ∀ M : Mat ℝ (g + g), M.map (algebraMap ℝ ℂ) = cx M := fun M => by ext i j; rfl
  rw [← map_mem_stabilizerLie_baseChange_iff (S := ℂ), mem_stabilizerLie_iff]
  refine ⟨(symplecticLie_aeval_odd_polynomial hX h).map (algebraMap ℝ ℂ), ?_⟩
  rw [hmap]
  have hXW' := (mem_stabilizerLie_iff.1 (map_mem_stabilizerLie_baseChange_iff (S := ℂ).2 hXW)).2
  rw [hmap] at hXW'
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq_of_compatible (F := ℂ) (ι := J → Fin (g + g))
    (fun ix => ∑ s, I * (μ (ix s) : ℂ)) (fun ix => ∑ s, I * ((k (ix s) : ℝ) : ℂ)) (fun i j hij => by
      have e : ∀ ix : J → Fin (g + g), ∑ s, I * (μ (ix s) : ℂ) = I * ((∑ s, μ (ix s) : ℝ) : ℂ) :=
        fun ix => by rw [Complex.ofReal_sum, Finset.mul_sum]
      have e' : ∀ ix : J → Fin (g + g), ∑ s, I * ((k (ix s) : ℝ) : ℂ) =
          I * (((∑ s, k (ix s) : ℤ) : ℝ) : ℂ) := fun ix => by
        push_cast; rw [Finset.mul_sum]
      have hij' : ∑ s, I * (μ (i s) : ℂ) = ∑ s, I * (μ (j s) : ℂ) := hij
      rw [e, e] at hij'
      have hs : ∑ s, μ (i s) = ∑ s, μ (j s) := by
        exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero hij'
      show ∑ s, I * ((k (i s) : ℝ) : ℂ) = ∑ s, I * ((k (j s) : ℝ) : ℂ)
      rw [e', e', sum_int_eq_of_sum_approx_eq μ k (A * t) (fun a => (hk a).2.1) h2m i j hs])
  have hXc : V * diagonal (fun a => I * (μ a : ℂ)) = cx X * V := by
    rw [hXV, Matrix.mul_assoc, hV'V, Matrix.mul_one]
  have hYc : V * diagonal (fun a => I * ((k a : ℝ) : ℂ)) = cx (Polynomial.aeval X q) * V := by
    rw [hqX, Matrix.mul_assoc, hV'V, Matrix.mul_one]
  exact tensorDerivation_mem_of_interpolation hVV' hXc hYc p (fun ix => hp ix) (bc ℂ W) hXW'

end MumfordTateTateForms
