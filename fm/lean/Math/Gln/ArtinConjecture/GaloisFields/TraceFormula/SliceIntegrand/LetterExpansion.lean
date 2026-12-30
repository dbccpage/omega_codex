import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceIntegrand.UniformDerivativeBound
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.BlockRightDerivatives
open ArtinGaloisProofs.ThetaRegularity ArtinGaloisProofs.ArchimedeanLieRegularity

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N r : ℕ}

def ElementaryBasisMatrix {m : ℕ} (e : Fin m × Fin m × Bool) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.single e.1 e.2.1 (if e.2.2 then Complex.I else 1)

def cf (hr : r ≤ N) (U : Matrix (Fin N) (Fin N) ℂ) (a : Fin r × Fin r × Bool) (e : Fin N × Fin N × Bool) : ℝ :=
  if e.1 = Fin.castLE hr a.1 then
    (if e.2.2 then Complex.im else Complex.re) ((if a.2.2 then Complex.I else 1) * U (Fin.castLE hr a.2.1) e.2.1)
  else 0

theorem bz_single_eq_single_castLE (hr : r ≤ N) (i j : Fin r) (z : ℂ) :
    (bz (Matrix.single i j z) : Matrix (Fin N) (Fin N) ℂ) = Matrix.single (Fin.castLE hr i) (Fin.castLE hr j) z := by
  ext p m
  simp only [bz, Matrix.of_apply, Matrix.single_apply]
  by_cases h1 : p.val < r ∧ m.val < r
  · rw [dif_pos h1]
    have e : (i = ⟨p, h1.1⟩ ∧ j = ⟨m, h1.2⟩) ↔ (Fin.castLE hr i = p ∧ Fin.castLE hr j = m) := by
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨Fin.ext rfl, Fin.ext rfl⟩
      · rintro ⟨e1, e2⟩
        exact ⟨Fin.ext (by have := congrArg Fin.val e1; simpa using this),
          Fin.ext (by have := congrArg Fin.val e2; simpa using this)⟩
    simp only [e]
  · rw [dif_neg h1, if_neg]
    rintro ⟨e1, e2⟩; apply h1; rw [← e1, ← e2]; exact ⟨i.2, j.2⟩

theorem single_mul_eq (i j : Fin N) (c : ℂ) (U : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.single i j c * U = ∑ q, Matrix.single i q (c * U j q) := by
  ext p q'
  rw [Matrix.sum_apply, Matrix.mul_apply]
  simp only [Matrix.single_apply, ite_and]
  by_cases hp : i = p
  · simp [hp]
  · simp [hp]

theorem expand_letter (hr : r ≤ N) (U : Matrix (Fin N) (Fin N) ℂ) (a : Fin r × Fin r × Bool) :
    bz (ElementaryBasisMatrix a) * U = ∑ e, cf hr U a e • ElementaryBasisMatrix e := by
  rw [ElementaryBasisMatrix, bz_single_eq_single_castLE hr, single_mul_eq]
  symm
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.castLE hr a.1)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_bool]
    simp only [cf, ElementaryBasisMatrix, if_true, Bool.false_eq_true, if_false, Matrix.smul_single, ← Matrix.single_add]
    congr 1
    rw [Complex.real_smul, Complex.real_smul, mul_one, add_comm, mul_comm _ Complex.I]
    rw [mul_comm Complex.I]
    exact Complex.re_add_im _
  · intro b _ hb
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [cf, hb]
  · simp

theorem sum_abs_coeff_le_row_norm (hr : r ≤ N) (U : Matrix (Fin N) (Fin N) ℂ) (a : Fin r × Fin r × Bool) :
    ∑ e, |cf hr U a e| ≤ 2 * ∑ q, ‖U (Fin.castLE hr a.2.1) q‖ := by
  have hc : ‖(if a.2.2 then Complex.I else 1 : ℂ)‖ = 1 := by split_ifs <;> simp
  simp only [cf, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [Finset.sum_eq_single (Fin.castLE hr a.1)]
  · simp only [if_true, Bool.false_eq_true, if_false]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have h1 := Complex.abs_im_le_norm ((if a.2.2 then Complex.I else 1) * U (Fin.castLE hr a.2.1) q)
    have h2 := Complex.abs_re_le_norm ((if a.2.2 then Complex.I else 1) * U (Fin.castLE hr a.2.1) q)
    rw [norm_mul, hc, one_mul] at h1 h2
    linarith
  · intro b _ hb; simp [hb]
  · simp

end ArtinGaloisProofs.BlockRightDerivatives
