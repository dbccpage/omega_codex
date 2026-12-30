import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.CharacterSumParameters
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneToral
open LocalCorrespondence (WD)
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem isSemisimple_transpose_mulVecLin₄ (A : Matrix (Fin n) (Fin n) ℂ) (h : Module.End.IsSemisimple A.mulVecLin) :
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

theorem deg_mul (u v : x.W) : LocalCorrespondence.LF.deg (u * v) = LocalCorrespondence.LF.deg u + LocalCorrespondence.LF.deg v := rfl

theorem deg_inv (u : x.W) : LocalCorrespondence.LF.deg u⁻¹ = -LocalCorrespondence.LF.deg u := rfl

theorem nrm_inv (w : x.W) : LocalCorrespondence.LF.nrm (1 : ℂ) w * LocalCorrespondence.LF.nrm (1 : ℂ) w⁻¹ = 1 := by
  have hq : (x.q : ℂ) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero, LocalCorrespondence.LF.q, Ideal.absNorm_eq_zero_iff]
    exact x.v.ne_bot
  simp only [LocalCorrespondence.LF.nrm]
  rw [← Complex.cpow_add _ _ hq, deg_inv]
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
  ss w := isSemisimple_transpose_mulVecLin₄ (V.ρ w⁻¹) (V.ss w⁻¹)

theorem dual_is (V : WD x n) : V.IsDual (dual V) := by
  refine ⟨1, by simp [dual], fun w => ?_⟩
  show (V.ρ w)ᵀ * 1 * (V.ρ w⁻¹)ᵀ = 1
  rw [mul_one, ← Matrix.transpose_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one]

theorem one_N (U : WD x 1) : U.N = 0 := by
  obtain ⟨k, hk⟩ := U.nil
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  have e : ∀ m : ℕ, (U.N ^ m) 0 0 = U.N 0 0 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
  have h0 := e k
  rw [hk] at h0
  simpa using eq_zero_of_pow_eq_zero h0.symm

theorem sum_of_mat {U : Fin n → WD x 1} {V : WD x n} (J : Matrix (Fin n) (Fin n) ℂ) (hJ : IsUnit J) (hN : V.N = 0)
    (h : ∀ w, V.ρ w * J = J * Matrix.diagonal fun k => (U k).ρ w 0 0) : WD.IsSum U 0 V := by
  refine ⟨by simp, fun k => Matrix.of fun a _ => J a k, ?_, fun k => ⟨by rw [hN, one_N]; simp, fun w => ?_⟩⟩
  · rw [eq_top_iff]
    intro b _
    obtain ⟨z, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hJ b
    have : J *ᵥ z = ∑ k, (Matrix.of fun a (_ : Fin 1) => J a k).mulVecLin fun _ => z k := by
      funext a
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k ⟨_, rfl⟩
  · rw [show LocalCorrespondence.LF.nrm ((0 : Fin n → ℂ) k) w = 1 by simp [LocalCorrespondence.LF.nrm], one_smul]
    refine Matrix.ext fun a b => ?_
    rw [Subsingleton.elim b 0]
    have := congrFun (congrFun (h w) a) k
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at this
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one]
    exact this

theorem sum_of_dual {U : Fin n → WD x 1} {V V' : WD x n} (hd : V.IsDual V') (h : WD.IsSum U 0 V') :
    WD.IsSum (fun k => dual (U k)) 0 V := by
  obtain ⟨B, hB, hW⟩ := hd
  obtain ⟨J, hJ, hρ, -⟩ := ArtinGaloisProofs.f42.sum_mat h
  have hN : V.N = 0 := by
    rw [ArtinGaloisProofs.f42.sum_N_zero h fun k => one_N (U k), mul_zero, neg_zero] at hB
    have := congrArg (· * (B⁻¹).val) hB
    simp only [mul_assoc, Units.mul_inv, mul_one, zero_mul] at this
    simpa using congrArg Matrix.transpose this
  obtain ⟨M, hM⟩ : IsUnit (B.val * J) := B.isUnit.mul hJ
  have key : ∀ w, (V.ρ w)ᵀ * M.val * Matrix.diagonal (fun k => (U k).ρ w 0 0) = M.val := by
    intro w
    rw [hM, mul_assoc, mul_assoc, ← hρ w, ← mul_assoc, ← mul_assoc]
    rw [show (V.ρ w)ᵀ * B.val * V'.ρ w = B.val from hW w]
  have hdg : ∀ w, Matrix.diagonal (fun k => (U k).ρ w 0 0) * Matrix.diagonal (fun k => (U k).ρ w⁻¹ 0 0) = 1 := by
    intro w
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    have : ((U k).ρ w * (U k).ρ w⁻¹) 0 0 = 1 := by rw [← map_mul, mul_inv_cancel, map_one]; simp
    rwa [Matrix.mul_apply, Fin.sum_univ_one] at this
  have hT : IsUnit (M.valᵀ) := (Matrix.isUnit_transpose M.val).2 M.isUnit
  obtain ⟨T, hT⟩ := hT
  refine sum_of_mat (T⁻¹).val (T⁻¹).isUnit hN fun w => ?_
  have e : (V.ρ w)ᵀ * M.val = M.val * Matrix.diagonal (fun k => (U k).ρ w⁻¹ 0 0) := by
    conv_rhs => rw [← key w]
    rw [mul_assoc, mul_assoc, hdg, mul_one]
  have e' := congrArg Matrix.transpose e
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, ← hT] at e'
  show V.ρ w * (T⁻¹).val = (T⁻¹).val * Matrix.diagonal fun k => ((U k).ρ w⁻¹)ᵀ 0 0
  simp only [Matrix.transpose_apply]
  calc V.ρ w * (T⁻¹).val = (T⁻¹).val * (T.val * V.ρ w) * (T⁻¹).val := by simp [← mul_assoc]
    _ = _ := by rw [e']; simp [mul_assoc]

theorem sum_iso {U : Fin n → WD x 1} {V V' : WD x n} (h : WD.IsSum U 0 V) (e : WD.Iso V V') : WD.IsSum U 0 V' := by
  obtain ⟨hd, j, hj, hi⟩ := h
  obtain ⟨X, hN, hX⟩ := e
  refine ⟨hd, fun i => X.val * j i, ?_, fun i => ⟨by rw [← Matrix.mul_assoc, hN, Matrix.mul_assoc, (hi i).1, Matrix.mul_assoc],
    fun w => ?_⟩⟩
  · simp only [Matrix.mulVecLin_mul, LinearMap.range_comp]
    rw [← Submodule.map_iSup, hj, Submodule.map_top, LinearMap.range_eq_top]
    exact Matrix.mulVec_surjective_iff_isUnit.2 X.isUnit
  · rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, (hi i).2 w, Matrix.mul_smul, Matrix.mul_assoc]

theorem iso_refl (V : WD x n) : WD.Iso V V := ⟨1, by simp, fun w => by simp⟩

end ArtinGaloisProofs.WeilDeligneToral
