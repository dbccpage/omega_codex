import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertSlices
set_option autoImplicit false
open scoped Classical
open Polynomial Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedGammaFactor₂

theorem aeval_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (p : ℂ[X]) : aeval Mᵀ p = (aeval M p)ᵀ := by
  induction p using Polynomial.induction_on with
  | C a => simp only [aeval_C, Algebra.algebraMap_eq_smul_one, transpose_smul, transpose_one]
  | add p q hp hq => simp [hp, hq]
  | monomial k a _ =>
    simp only [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      transpose_smul, transpose_pow]

theorem isSemisimple_transpose_mulVecLin₂ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : Module.End.IsSemisimple M.mulVecLin) :
    Module.End.IsSemisimple Mᵀ.mulVecLin := by
  have hsq := h.minpoly_squarefree
  have h0 : aeval M.mulVecLin (minpoly ℂ M.mulVecLin) = 0 := minpoly.aeval _ _
  have hc : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (p : ℂ[X]), aeval A.mulVecLin p = (aeval A p).mulVecLin := by
    intro A p
    rw [← Matrix.toLin'_apply', ← Matrix.toLin'_apply']
    exact Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom A p
  rw [hc] at h0
  have h1 : aeval M (minpoly ℂ M.mulVecLin) = 0 := by
    rw [← Matrix.toLin'_apply'] at h0
    exact Matrix.toLin'.injective (by rw [h0, map_zero])
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq ?_
  rw [hc, aeval_transpose, h1, transpose_zero]
  ext; simp

variable {x : LocalCorrespondence.LF} {n : ℕ}

def dualWeilDeligne₄ (V : LocalCorrespondence.WD x n) : LocalCorrespondence.WD x n where
  ρ := { toFun := fun w => (V.ρ w⁻¹)ᵀ
         map_one' := by simp
         map_mul' := by intro a b; simp [_root_.mul_inv_rev, transpose_mul] }
  N := -V.Nᵀ
  smooth := by
    convert V.smooth using 1
    ext w
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Set.mem_ofPred_eq]
    constructor
    · intro h
      have h' : V.ρ w⁻¹ = 1 := by simpa using congrArg transpose h
      have := V.ρ.map_mul w w⁻¹
      rw [mul_inv_cancel, map_one, h', mul_one] at this
      exact this.symm
    · intro h
      have : V.ρ w⁻¹ = 1 := by
        have := V.ρ.map_mul w⁻¹ w
        rw [inv_mul_cancel, map_one, h, mul_one] at this
        exact this.symm
      rw [this, transpose_one]
  nil := by
    obtain ⟨k, hk⟩ := V.nil
    exact ⟨k, by rw [neg_pow, ← transpose_pow, hk]; simp⟩
  rel := by
    intro w
    have hr := V.rel w
    have hi : V.ρ w⁻¹ * V.ρ w = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hi' : V.ρ w * V.ρ w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have key : V.N * V.ρ w⁻¹ = LocalCorrespondence.LF.nrm 1 w • (V.ρ w⁻¹ * V.N) := by
      calc V.N * V.ρ w⁻¹ = V.ρ w⁻¹ * (V.ρ w * V.N) * V.ρ w⁻¹ := by
              rw [← mul_assoc (V.ρ w⁻¹), hi, one_mul]
        _ = V.ρ w⁻¹ * (LocalCorrespondence.LF.nrm 1 w • (V.N * V.ρ w)) * V.ρ w⁻¹ := by rw [hr]
        _ = LocalCorrespondence.LF.nrm 1 w • (V.ρ w⁻¹ * V.N) := by
              rw [mul_smul_comm, smul_mul_assoc]
              simp only [mul_assoc, hi', mul_one]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [mul_neg, neg_mul, smul_neg, ← transpose_mul, ← transpose_mul, key, transpose_smul]
  ss := by
    intro w
    exact isSemisimple_transpose_mulVecLin₂ _ (V.ss w⁻¹)

theorem isDual_dualWeilDeligne₂ (V : LocalCorrespondence.WD x n) : V.IsDual (dualWeilDeligne₄ V) := by
  refine ⟨1, ?_, ?_⟩
  · simp [dualWeilDeligne₄]
  · intro w
    simp only [dualWeilDeligne₄, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_one, mul_one]
    rw [← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one]

theorem detOn_poly (A : LocalCorrespondence.Mat n) (S : Submodule ℂ (Fin n → ℂ)) (k : ℂ) :
    ∃ p : ℂ[X], ∀ t : ℂ, t ≠ 0 → LocalCorrespondence.detOn (1 - (t * k) • A) S = p.eval t := by
  have hm : ∀ (c : ℂ) (a : Fin n → ℂ), (1 - c • A).mulVecLin a = a - c • A.mulVecLin a := by
    intro c a; simp
  by_cases hk : k = 0
  · exact ⟨C (LocalCorrespondence.detOn 1 S), fun t _ => by simp [hk]⟩
  by_cases hst : ∀ a ∈ S, A.mulVecLin a ∈ S
  · let B : S →ₗ[ℂ] S := A.mulVecLin.restrict hst
    let b := Module.finBasis ℂ S
    let M := LinearMap.toMatrix b b B
    refine ⟨(1 - (C k * X) • M.map C).det, fun t _ => ?_⟩
    have hs : ∀ a ∈ S, (1 - (t * k) • A).mulVecLin a ∈ S := by
      intro a ha; rw [hm]; exact S.sub_mem ha (S.smul_mem _ (hst a ha))
    unfold LocalCorrespondence.detOn
    rw [dif_pos hs]
    have hr : (1 - (t * k) • A).mulVecLin.restrict hs = 1 - (t * k) • B := by
      ext a; simp only [LinearMap.restrict_apply, hm, LinearMap.sub_apply,
        LinearMap.smul_apply, Submodule.coe_sub, Submodule.coe_smul, B, Module.End.one_apply]
    rw [hr, ← LinearMap.det_toMatrix b, map_sub (LinearMap.toMatrix b b), map_smul (LinearMap.toMatrix b b), LinearMap.toMatrix_one]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, coe_evalRingHom]
    split_ifs <;> simp only [eval_sub, eval_one, eval_zero, eval_mul, eval_C, eval_X] <;> ring
  · refine ⟨0, fun t ht => ?_⟩
    unfold LocalCorrespondence.detOn
    rw [dif_neg, eval_zero]
    intro h; apply hst; intro a ha
    have h2 : (t * k) • A.mulVecLin a ∈ S := by
      have e1 : (t * k) • A.mulVecLin a = a - (1 - (t * k) • A).mulVecLin a := by rw [hm]; abel
      rw [e1]; exact S.sub_mem ha (h a ha)
    exact (S.smul_mem_iff (mul_ne_zero ht hk)).mp h2

end ArtinGaloisProofs.UnramifiedGammaFactor₂
