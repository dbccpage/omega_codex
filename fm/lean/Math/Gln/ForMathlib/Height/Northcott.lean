import Gln.ForMathlib.Height.House

open Module Function Real

namespace NumberField

open Polynomial

theorem _root_.Polynomial.IsPrimitive.abs_coeff_le_exp_absLogHeight {f : ℤ[X]} (hf : f.IsPrimitive)
    (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ exp (absLogHeight fun j : Fin (f.natDegree + 1) ↦ (f.coeff j : ℚ)) := by
  let a (j : Fin (f.natDegree + 1)) := f.coeff j
  have coprime : Finset.univ.gcd a = 1 := by
    rw [← hf.content_eq_one, content_eq_gcd_range_succ, ← Finset.image_fin_univ, Finset.gcd_image]
    rfl
  have height : absLogHeight (fun j ↦ (a j : ℚ)) = log (⨆ j, |a j| : ℤ) := by
    simpa [absLogHeight_eq_logHeight_div_finrank, comp_def] using
      Rat.logHeight_eq_max_abs_of_gcd_eq_one coprime
  obtain lt | le := lt_or_ge i (f.natDegree + 1)
  · grw [height, ← le_exp_log]
    exact mod_cast Finite.le_ciSup (|a ·|) ⟨i, lt⟩
  · simp [coeff_eq_zero_of_natDegree_lt le, exp_nonneg]

theorem exists_int_aeval_eq_zero_abs_coeff_le {K : Type*} [Field K] [CharZero K] {x : K}
    (hx : IsAlgebraic ℚ x) :
    ∃ f : ℤ[X], f ≠ 0 ∧ aeval x f = 0 ∧ f.natDegree = (minpoly ℚ x).natDegree ∧
      ∀ i, |(f.coeff i : ℝ)| ≤ exp (f.natDegree * (absLogHeight₁ x + log 2)) := by
  obtain ⟨f, c, primitive, c_ne, hf⟩ :=
    exists_isPrimitive_map_eq_C_mul ℤ (minpoly.ne_zero hx.isIntegral)
  have degree_eq : f.natDegree = (minpoly ℚ x).natDegree := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, hf, natDegree_C_mul c_ne]
  have root : aeval x f = 0 := by
    rw [← aeval_map_algebraMap ℚ, hf, map_mul, minpoly.aeval, mul_zero]
  have coeff_eq (i) : f.coeff i = c * (minpoly ℚ x).coeff i := by simpa using congr(($hf).coeff i)
  refine ⟨f, primitive.ne_zero, root, degree_eq, fun i ↦ ?_⟩
  calc _ ≤ exp (absLogHeight fun j : Fin (f.natDegree + 1) ↦ (minpoly ℚ x).coeff j) := by
        simpa only [coeff_eq, absLogHeight_const_mul _ c_ne] using
          primitive.abs_coeff_le_exp_absLogHeight i
    _ ≤ _ := by
        grw [absLogHeight_le_affineLogHeight, affineLogHeight_coeff_minpoly_le hx.isIntegral,
          degree_eq]

theorem finite_setOf_absLogHeight₁_le (K : Type*) [Field K] [NumberField K] (H : ℝ) :
    {x : K | absLogHeight₁ x ≤ H}.Finite := by
  refine (finite_setOfPred_logHeight₁_le K (finrank ℚ K * H)).subset fun x hx ↦ ?_
  grw [Set.mem_ofPred, ← finrank_mul_absLogHeight₁, hx.out]

end NumberField
