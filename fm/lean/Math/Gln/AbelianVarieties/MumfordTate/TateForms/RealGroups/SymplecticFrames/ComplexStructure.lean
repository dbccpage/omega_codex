import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.ComplexLinearMatrices

open Complex Matrix

namespace MumfordTateTateForms

variable {g n : ℕ}

attribute [-simp] Fin.natAdd_eq_addNat

theorem differentiableAt_matrix_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    (F : E → Mat ℂ k) (x : E) (h : ∀ a b, DifferentiableAt ℂ (fun y => F y a b) x) :
    DifferentiableAt ℂ (fun y => (F y).det) x := by
  simp only [det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  have hp : ∀ s : Finset (Fin k), DifferentiableAt ℂ (fun y => ∏ i ∈ s, F y (σ i) i) x := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro j s hj ih
      simp only [Finset.prod_insert hj]
      exact (h _ _).mul ih
  exact hp Finset.univ

theorem differentiableAt_matrix_inv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    (F : E → Mat ℂ k) (x : E) (h : ∀ a b, DifferentiableAt ℂ (fun y => F y a b) x)
    (hx : (F x).det ≠ 0) (a b : Fin k) : DifferentiableAt ℂ (fun y => (F y)⁻¹ a b) x := by
  have e : ∀ y, (F y)⁻¹ a b = ((F y).det)⁻¹ * (F y).adjugate a b := fun y => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  simp only [e]
  apply DifferentiableAt.mul
  · exact (differentiableAt_matrix_det F x h).inv hx
  · simp only [adjugate_apply]
    apply differentiableAt_matrix_det
    intro c d
    simp only [updateRow_apply]
    split_ifs
    · exact differentiableAt_const _
    · exact h c d

theorem differentiableAt_mul_mul_entry {m : Type} [Fintype m] (C : Matrix m (Fin (g + g)) ℂ)
    (D : Matrix (Fin (g + g)) m ℂ) (x : Fin (g + g) → Fin (g + g) → ℂ) (a : m) (b : m) :
    DifferentiableAt ℂ (fun M : Fin (g + g) → Fin (g + g) → ℂ => (C * of M * D) a b) x := by
  simp only [mul_apply, of_apply]
  fun_prop

theorem symplectic_frame_period_factorisation {s : Mat ℝ (g + g)} (hs : IsSymplecticMatrix s) :
    ∃ B : Mat ℂ g, IsUnit B ∧ NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx s = B * NormalizedPeriodMatrix (per (cx s)) :=
  ⟨_, (isUnit_submatrix_and_siegel_period_of_isSp hs).1, eq_submatrix_mul_periodMatrix _ (isUnit_submatrix_and_siegel_period_of_isSp hs).1⟩

theorem exists_basePeriodMatrix_mul_eq_of_commute (M : Mat ℝ (g + g)) (h : StandardAlternatingMatrix₂ ℝ g * M = M * StandardAlternatingMatrix₂ ℝ g) :
    ∃ A : Mat ℂ g, NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx M = A * NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) :=
  ⟨_, basePeriodMatrix_mul_of_commute_symplecticMatrix M h⟩

theorem symplecticMatrix_commute_of_complexStructure_eq {s s' : Mat ℝ (g + g)} (hsu : IsUnit s.det) (hsu' : IsUnit s'.det)
    (h : FrameComplexStructure₅ s = FrameComplexStructure₅ s') : StandardAlternatingMatrix₂ ℝ g * (s * s'⁻¹) = s * s'⁻¹ * StandardAlternatingMatrix₂ ℝ g := by
  have := congrArg (fun X => s * X * s'⁻¹) h
  simp only [FrameComplexStructure₅] at this
  calc StandardAlternatingMatrix₂ ℝ g * (s * s'⁻¹) = s * (s⁻¹ * StandardAlternatingMatrix₂ ℝ g * s) * s'⁻¹ := by
        simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hsu, Matrix.one_mul]
    _ = s * (s'⁻¹ * StandardAlternatingMatrix₂ ℝ g * s') * s'⁻¹ := this
    _ = s * s'⁻¹ * StandardAlternatingMatrix₂ ℝ g := by
        simp only [Matrix.mul_assoc, mul_nonsing_inv _ hsu', Matrix.mul_one]

theorem complexStructure_eq_mul_transpose_mul {s : Mat ℝ (g + g)} (hs : IsSymplecticMatrix s) : FrameComplexStructure₅ s = StandardAlternatingMatrix₂ ℝ g * sᵀ * s := by
  rw [FrameComplexStructure₅, hs.inv_eq]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (StandardAlternatingMatrix₂ ℝ g) (StandardAlternatingMatrix₂ ℝ g) s, symplecticForm_mul_self]
  simp

end MumfordTateTateForms
