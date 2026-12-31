import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilGroupInclusion
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.InducedDeterminant
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.InductionSplittingCancellation
open Matrix

theorem cancel {a b c : ℕ} {J : Matrix (Fin a) (Fin b) ℂ} (hJ : Function.Injective J.mulVecLin)
    {X Y : Matrix (Fin b) (Fin c) ℂ} (h : J * X = J * Y) : X = Y := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => hJ ?_)
  simp only [Matrix.mulVecLin_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h]

theorem factor {a b c : ℕ} (J : Matrix (Fin a) (Fin b) ℂ) (A : Matrix (Fin a) (Fin c) ℂ)
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range J.mulVecLin) : ∃ B : Matrix (Fin b) (Fin c) ℂ, A = J * B := by
  choose f hf using fun k : Fin c => h ⟨Pi.single k 1, rfl⟩
  refine ⟨Matrix.of fun r k => f k r, ?_⟩
  ext r k
  have e := congrFun (hf k) r
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] at e
  rw [← e]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]

theorem param {a b : ℕ} (S : Submodule ℂ (Fin a → ℂ)) (h : Module.finrank ℂ S = b) :
    ∃ J : Matrix (Fin a) (Fin b) ℂ, Function.Injective J.mulVecLin ∧ LinearMap.range J.mulVecLin = S := by
  let Φ : (Fin b → ℂ) ≃ₗ[ℂ] S := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, h])
  refine ⟨LinearMap.toMatrix' (S.subtype.comp Φ.toLinearMap), ?_, ?_⟩
  · rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    exact Subtype.val_injective.comp Φ.injective
  · rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      Submodule.range_subtype]

theorem isSemisimple_of_injective_intertwiner₂ {a b : ℕ} {J : Matrix (Fin a) (Fin b) ℂ} (hJ : Function.Injective J.mulVecLin)
    {A : Matrix (Fin a) (Fin a) ℂ} {B : Matrix (Fin b) (Fin b) ℂ} (h : A * J = J * B)
    (hA : Module.End.IsSemisimple A.mulVecLin) : Module.End.IsSemisimple B.mulVecLin := by
  have hc : ∀ (p : Polynomial ℂ) (v : Fin b → ℂ),
      Polynomial.aeval A.mulVecLin p (J.mulVecLin v) = J.mulVecLin (Polynomial.aeval B.mulVecLin p v) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro v; rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp v, hq v, map_add]
    | monomial k c =>
      induction k generalizing c with
      | zero => intro v; simp [Module.algebraMap_end_apply]
      | succ k ih =>
        intro v
        rw [← Polynomial.monomial_mul_X, map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_X,
          Module.End.mul_apply, Module.End.mul_apply, ← ih c (B.mulVecLin v)]
        congr 1
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h]
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hA.minpoly_squarefree (LinearMap.ext fun v => hJ ?_)
  rw [← hc, minpoly.aeval]
  simp

variable {x : LocalCorrespondence.LF}

theorem N_rho {n : ℕ} (V : LocalCorrespondence.WD x n) (w : x.W) : V.N * V.ρ w = LocalCorrespondence.LF.nrm 1 w⁻¹ • (V.ρ w * V.N) := by
  have h := congrArg (fun M => V.ρ w * M * V.ρ w) (V.rel w⁻¹)
  simp only [← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul] at h
  rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc V.N, ← map_mul, inv_mul_cancel,
    map_one, Matrix.mul_one]

theorem sub_ex {n b : ℕ} (V : LocalCorrespondence.WD x n) (J : Matrix (Fin n) (Fin b) ℂ) (hJ : Function.Injective J.mulVecLin)
    (hρ : ∀ w, LinearMap.range (V.ρ w * J).mulVecLin ≤ LinearMap.range J.mulVecLin)
    (hN : LinearMap.range (V.N * J).mulVecLin ≤ LinearMap.range J.mulVecLin) :
    ∃ U : LocalCorrespondence.WD x b, V.N * J = J * U.N ∧ ∀ w, V.ρ w * J = J * U.ρ w := by
  choose B hB using fun w => factor J _ (hρ w)
  obtain ⟨C, hC⟩ := factor J _ hN
  let R : x.W →* LocalCorrespondence.Mat b :=
    { toFun := B
      map_one' := cancel hJ (by rw [← hB, map_one, Matrix.one_mul, Matrix.mul_one])
      map_mul' := fun a c => cancel hJ (by
        rw [← hB, map_mul, Matrix.mul_assoc, hB c, ← Matrix.mul_assoc, hB a, Matrix.mul_assoc]) }
  have hk : ∀ k : ℕ, V.N ^ k * J = J * C ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, hC, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  refine ⟨⟨R, C, ?_, ?_, fun w => cancel hJ ?_, fun w => isSemisimple_of_injective_intertwiner₂ hJ (hB w) (V.ss w)⟩, hC, hB⟩
  · let K : Subgroup x.W := R.ker
    have : IsOpen (K : Set x.W) := by
      refine Subgroup.isOpen_mono (H₁ := V.ρ.ker) (fun w hw => ?_) V.smooth
      have hw' : V.ρ w = 1 := hw
      refine cancel hJ ?_
      show J * B w = J * 1
      rw [← hB, hw', Matrix.one_mul, Matrix.mul_one]
    exact this
  · obtain ⟨k, hk0⟩ := V.nil
    refine ⟨k, cancel hJ ?_⟩
    rw [← hk, hk0, Matrix.zero_mul, Matrix.mul_zero]
  · show J * (B w * C) = J * (LocalCorrespondence.LF.nrm 1 w • (C * B w))
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← hB, Matrix.mul_assoc, ← hC, ← Matrix.mul_assoc, V.rel,
      Matrix.smul_mul, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hC, Matrix.mul_assoc]

end ArtinGaloisProofs.InductionSplittingCancellation
