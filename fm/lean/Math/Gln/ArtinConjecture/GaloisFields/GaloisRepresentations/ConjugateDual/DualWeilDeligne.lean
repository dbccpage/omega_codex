import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.Existence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.UnramifiedWeilDeligne
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)
open Matrix

section wd
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem aeval_tr (A : Matrix (Fin n) (Fin n) ℂ) (p : ℂ[X]) : aeval Aᵀ p = (aeval A p)ᵀ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a =>
    simp only [aeval_monomial, Matrix.transpose_mul, Matrix.transpose_pow]
    rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one]

theorem isSemisimple_transpose_mulVecLin (A : Matrix (Fin n) (Fin n) ℂ) (h : Module.End.IsSemisimple A.mulVecLin) :
    Module.End.IsSemisimple Aᵀ.mulVecLin := by
  have sq := h.minpoly_squarefree
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero sq ?_
  have e : ∀ B : Matrix (Fin n) (Fin n) ℂ, aeval B.mulVecLin (minpoly ℂ A.mulVecLin) =
      (aeval B (minpoly ℂ A.mulVecLin)).mulVecLin := fun B =>
    (Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom B _)
  have h0 : aeval A (minpoly ℂ A.mulVecLin) = 0 := by
    have := minpoly.aeval ℂ A.mulVecLin
    rw [e A] at this
    have h1 : Matrix.toLin' (aeval A (minpoly ℂ A.mulVecLin)) = Matrix.toLin' 0 := by rw [map_zero]; exact this
    exact Matrix.toLin'.injective h1
  rw [e, aeval_tr, h0, Matrix.transpose_zero]
  simp

theorem deg_inv (w : x.W) : LocalCorrespondence.LF.deg w⁻¹ = -LocalCorrespondence.LF.deg w := by
  unfold LocalCorrespondence.LF.deg; simp

theorem nrm_inv (s : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm s w⁻¹ = (LocalCorrespondence.LF.nrm s w)⁻¹ := by
  unfold LocalCorrespondence.LF.nrm
  rw [deg_inv, ← Complex.cpow_neg]
  push_cast; ring_nf

theorem rho_inv_mul (V : WD x n) (w : x.W) : V.ρ w⁻¹ * V.ρ w = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem rho_mul_inv (V : WD x n) (w : x.W) : V.ρ w * V.ρ w⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

def dualWeilDeligne₃ (V : WD x n) : WD x n where
  ρ := { toFun := fun w => (V.ρ w⁻¹)ᵀ
         map_one' := by simp
         map_mul' := fun a b => by rw [_root_.mul_inv_rev, map_mul, Matrix.transpose_mul] }
  N := -(V.N)ᵀ
  smooth := by
    have e : {w : x.W | (V.ρ w⁻¹)ᵀ = 1} = {w | V.ρ w = 1} := by
      ext w
      simp only [Set.mem_setOf_eq]
      constructor
      · intro h
        have h' : V.ρ w⁻¹ = 1 := by simpa using congrArg Matrix.transpose h
        have := rho_mul_inv V w
        rwa [h', mul_one] at this
      · intro h
        have := rho_inv_mul V w
        rw [h, mul_one] at this
        rw [this, Matrix.transpose_one]
    show IsOpen {w : x.W | (V.ρ w⁻¹)ᵀ = 1}
    rw [e]; exact V.smooth
  nil := by
    obtain ⟨m, hm⟩ := V.nil
    exact ⟨m, by rw [neg_pow, ← Matrix.transpose_pow, hm, Matrix.transpose_zero, mul_zero]⟩
  rel := fun w => by
    have h := V.rel w⁻¹
    rw [nrm_inv] at h
    have hq : (x.q : ℂ) ≠ 0 := by
      have : 0 < x.q := Nat.pos_of_ne_zero (by
        unfold LocalCorrespondence.LF.q; rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot)
      exact_mod_cast this.ne'
    have hne : LocalCorrespondence.LF.nrm 1 w ≠ 0 := by
      unfold LocalCorrespondence.LF.nrm
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h0 => hq h0.1
    have h2 : V.N * V.ρ w⁻¹ = LocalCorrespondence.LF.nrm 1 w • (V.ρ w⁻¹ * V.N) := by
      rw [h, smul_smul, mul_inv_cancel₀ hne, one_smul]
    show (V.ρ w⁻¹)ᵀ * -(V.N)ᵀ = LocalCorrespondence.LF.nrm 1 w • (-(V.N)ᵀ * (V.ρ w⁻¹)ᵀ)
    rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul, h2, Matrix.transpose_smul, smul_neg]
  ss := fun w => isSemisimple_transpose_mulVecLin _ (V.ss w⁻¹)

theorem isDual_dualWeilDeligne (V : WD x n) : V.IsDual (dualWeilDeligne₃ V) :=
  ⟨1, by simp [dualWeilDeligne₃], fun w => by
    show (V.ρ w)ᵀ * (1 : GL (Fin n) ℂ).val * (V.ρ w⁻¹)ᵀ = (1 : GL (Fin n) ℂ).val
    simp only [Units.val_one, Matrix.mul_one]
    rw [← Matrix.transpose_mul, rho_inv_mul, Matrix.transpose_one]⟩

theorem dualWD_unramified {V : WD x n} (h : V.Unr) : (dualWeilDeligne₃ V).Unr := by
  refine ⟨by simp [dualWeilDeligne₃, h.1], ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.inv_top fun w hw => ?_⟩
  show (V.ρ w⁻¹)ᵀ = 1
  rw [ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero h.2 (by rw [deg_inv, hw, neg_zero]), Matrix.transpose_one]
end wd

section fam
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem not_real (w : InfinitePlace k) : ¬ w.IsReal :=
  InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w)

def dualFam (φ : ArtinGalois.Par.Fam k) : ArtinGalois.Par.Fam k where
  n := φ.n
  fin := fun v => dualWeilDeligne₃ (φ.fin v)
  re := fun w hw => ArtinGalois.Par.dualReal (φ.re w hw)
  co := fun w hw => ArtinGalois.Par.dualComplex (φ.co w hw)
  dimR := fun w hw => absurd hw (not_real w)
  dimC := fun w hw => by simp [ArtinGalois.Par.dualComplex, φ.dimC w hw]
  unr := φ.unr.mono fun v hv => dualWD_unramified hv

theorem dual_dualFam (φ : ArtinGalois.Par.Fam k) : ArtinGalois.Par.Dual φ (dualFam φ) :=
  ⟨rfl, fun v => isDual_dualWeilDeligne (φ.fin v), fun w hw => rfl, fun w hw => rfl⟩

end fam
end ArtinGaloisProofs.a12_b41
