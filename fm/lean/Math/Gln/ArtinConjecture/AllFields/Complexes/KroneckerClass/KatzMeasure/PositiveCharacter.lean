import Mathlib
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open Matrix
variable {E J : Type} [Field E] [Fintype J] [DecidableEq J]

theorem char_eq_one (f : Matrix J J E → ℝ) (pos : ∀ A, 0 ≤ f A) (mul : ∀ A B, A.det ≠ 0 → B.det ≠ 0 → f (A * B) = f A * f B)
    (sc : ∀ a : E, a ≠ 0 → f (diagonal fun _ => a) = 1) {A} (h : det A ≠ 0) : f A = 1 := by
  have one : f 1 = 1 := sc 1 one_ne_zero
  have conj {A B : Matrix J J E} (C : Matrix J J E) (a : A.det ≠ 0) (b : B.det ≠ 0) (c : C.det ≠ 0) (e : C * A = B * C) : f A = f B := by
    have := congrArg f e
    rw [mul _ _ c a, mul _ _ b c, mul_comm] at this
    exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (b := f C⁻¹) (by rw [← mul _ _ c (by simpa), mul_nonsing_inv _ c.isUnit, one])) this
  refine diagonal_transvection_induction_of_det_ne_zero (f · = 1) A h (fun D d => ?_) (fun t => ?_) fun A B a b x y => by simp [mul A B a b, x, y]
  · have ne (u : J → Eˣ) : det (diagonal fun i => (u i).1) ≠ 0 := by simp [Finset.prod_eq_zero_iff]
    let g : (J → Eˣ) →* ℝ := ⟨⟨fun u => f (diagonal (u ·)), one⟩, fun u v => by simp [← mul _ _ (ne u) (ne v)]⟩
    rw [det_diagonal, Finset.prod_ne_zero_iff] at d
    suffices ∀ u, g u = 1 from this fun i => .mk0 _ (d i (by simp))
    intro u
    rw [← Finset.univ_prod_mulSingle u, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    have e (j) : g (Pi.mulSingle j (u i)) = g (Pi.mulSingle i (u i)) := conj ((1 : Matrix J J E).submatrix (Equiv.swap i j) id) (ne _) (ne _)
      (by rw [det_permute]; by_cases h : i = j <;> simp [h]) <| by
        ext a b
        by_cases h : Equiv.swap i j a = b
        · simp [← h, Pi.mulSingle_apply, Equiv.swap_apply_eq_iff, mul_comm]
        · simp [h]
    have : g (fun _ => u i) = 1 := sc _ (u i).ne_zero
    rw [← Finset.univ_prod_mulSingle fun _ : J => u i, map_prod, funext e, Finset.prod_const] at this
    exact (pow_eq_one_iff_of_nonneg (pos _) (Finset.card_ne_zero_of_mem (Finset.mem_univ i))).1 this
  · have e := conj (A := t.inv.toMatrix) (B := t.toMatrix) (diagonal (Pi.mulSingle t.i (-1))) (by simp) (by simp) (by simp) <| by
      have := t.hij
      ext a b
      simp only [diagonal_mul, mul_diagonal, TransvectionStruct.toMatrix, TransvectionStruct.inv, transvection, Matrix.add_apply, one_apply, single_apply, Pi.mulSingle_apply]
      grind
    have := mul t.inv.toMatrix t.toMatrix (by simp) (by simp)
    rw [t.inv_mul, one, e, ← sq] at this
    exact (pow_eq_one_iff_of_nonneg (pos _) two_ne_zero).1 this.symm

end ArtinAllFields.Kron.KroneckerKatzMeasure
