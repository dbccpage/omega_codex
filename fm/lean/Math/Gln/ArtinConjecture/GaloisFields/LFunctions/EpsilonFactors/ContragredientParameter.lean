import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CharacterDualTrivial
open LocalCorrespondence (WD)
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem isSemisimple_transpose₃ (A : Matrix (Fin n) (Fin n) ℂ) (h : Module.End.IsSemisimple A.mulVecLin) :
    Module.End.IsSemisimple Aᵀ.mulVecLin := by
  have hL : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (p : Polynomial ℂ),
      Polynomial.aeval M.mulVecLin p = (Polynomial.aeval M p).mulVecLin := fun M p =>
    Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom M p
  have hT : ∀ p : Polynomial ℂ, Polynomial.aeval Aᵀ p = (Polynomial.aeval A p)ᵀ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial k a => simp [Algebra.algebraMap_eq_smul_one, Matrix.transpose_pow]
  have h0 : Polynomial.aeval A (minpoly ℂ A.mulVecLin) = 0 := by
    apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).injective
    rw [map_zero]
    exact (hL A _).symm.trans (minpoly.aeval ℂ A.mulVecLin)
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree ?_
  rw [hL, hT, h0, Matrix.transpose_zero, Matrix.mulVecLin_zero]

theorem nrm_inv (w : x.W) : LocalCorrespondence.LF.nrm (1 : ℂ) w * LocalCorrespondence.LF.nrm (1 : ℂ) w⁻¹ = 1 := by
  have hq : (x.q : ℂ) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero, LocalCorrespondence.LF.q, Ideal.absNorm_eq_zero_iff]
    exact x.v.ne_bot
  simp only [LocalCorrespondence.LF.nrm]
  rw [← Complex.cpow_add _ _ hq, show LocalCorrespondence.LF.deg w⁻¹ = -LocalCorrespondence.LF.deg w from rfl]
  simp

def dual (V : WD x n) : WD x n where
  ρ :=
    { toFun := fun w => (V.ρ w⁻¹)ᵀ
      map_one' := by simp
      map_mul' := fun u v => by simp [Matrix.transpose_mul] }
  N := -V.Nᵀ
  smooth := by
    have e : {w | (V.ρ w⁻¹)ᵀ = 1} = {w | V.ρ w = 1} := by
      ext w
      have h1 : V.ρ w * V.ρ w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      constructor
      · intro h
        have h' : V.ρ w⁻¹ = 1 := by simpa using congrArg Matrix.transpose (show (V.ρ w⁻¹)ᵀ = 1 from h)
        rwa [h', mul_one] at h1
      · intro h
        have h' : V.ρ w = 1 := h
        rw [h', one_mul] at h1
        simp [h1]
    exact e ▸ V.smooth
  nil := by
    obtain ⟨k, hk⟩ := V.nil
    exact IsNilpotent.neg ⟨k, by rw [← Matrix.transpose_pow, hk, Matrix.transpose_zero]⟩
  rel w := by
    have h := congrArg (LocalCorrespondence.LF.nrm (1 : ℂ) w • ·) (V.rel w⁻¹)
    simp only [smul_smul, nrm_inv, one_smul] at h
    show (V.ρ w⁻¹)ᵀ * -V.Nᵀ = LocalCorrespondence.LF.nrm (1 : ℂ) w • (-V.Nᵀ * (V.ρ w⁻¹)ᵀ)
    rw [mul_neg, neg_mul, smul_neg, ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_smul, h]
  ss w := isSemisimple_transpose₃ (V.ρ w⁻¹) (V.ss w⁻¹)

theorem dual_is (V : WD x n) : V.IsDual (dual V) := by
  refine ⟨1, by simp [dual], fun w => ?_⟩
  show (V.ρ w)ᵀ * 1 * (V.ρ w⁻¹)ᵀ = 1
  rw [mul_one, ← Matrix.transpose_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one]

end ArtinGaloisProofs.CharacterDualTrivial
