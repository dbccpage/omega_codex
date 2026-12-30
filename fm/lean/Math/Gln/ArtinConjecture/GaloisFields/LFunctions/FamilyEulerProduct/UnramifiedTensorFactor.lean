import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.SemisimpleDiagonalisable
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology Matrix
noncomputable section
open scoped Classical Kronecker
namespace ArtinGaloisProofs.TensorFunctionalEquation

section lten
variable {x : LocalCorrespondence.LF} {n m l : ℕ}

def eqvOf {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (T : Matrix κ ι ℂ) (S : Matrix ι κ ℂ)
    (h1 : T * S = 1) (h2 : S * T = 1) : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ) where
  toFun := T.mulVecLin
  invFun := S.mulVecLin
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv v := by simp [Matrix.mulVec_mulVec, h2]
  right_inv v := by simp [Matrix.mulVec_mulVec, h1]

theorem roots_of_eig {A : Matrix (Fin n) (Fin n) ℂ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (d : Fin n → ℂ)
    (hbd : ∀ i, A *ᵥ b i = d i • b i) :
    let P := (Pi.basisFun ℂ (Fin n)).toMatrix b
    let Q := b.toMatrix (Pi.basisFun ℂ (Fin n))
    P * Q = 1 ∧ Q * P = 1 ∧ A * P = P * Matrix.diagonal d ∧ A.charpoly.roots = Finset.univ.val.map d := by
  intro P Q
  have hPQ : P * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hQP : Q * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hAP : A * P = P * Matrix.diagonal d := by
    ext r c
    have h1 : (A * P) r c = (A *ᵥ b c) r := by
      simp [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply]
    rw [h1, hbd c]
    simp [P, Matrix.mul_diagonal, Module.Basis.toMatrix_apply, mul_comm]
  refine ⟨hPQ, hQP, hAP, ?_⟩
  let Pu : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨P, Q, hPQ, hQP⟩
  have hA : A = (Pu : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d * (Pu : Matrix (Fin n) (Fin n) ℂ)⁻¹ := by
    show A = P * Matrix.diagonal d * P⁻¹
    rw [Matrix.inv_eq_right_inv hPQ, ← hAP, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  rw [hA, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]
  have : (∏ i, (Polynomial.X - Polynomial.C (d i))) =
      ((Finset.univ.val.map d).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

end lten
section lten2
variable {x : LocalCorrespondence.LF} {n m l : ℕ}

theorem kronecker_one_mulVec_mem_invariantRowsSubmodule (V' : LocalCorrespondence.WD x m) (R : Matrix (Fin n) (Fin n) ℂ) {v : Fin n × Fin m → ℂ} (hv : v ∈ InvariantRowsSubmodule V' n) :
    (R ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v ∈ InvariantRowsSubmodule V' n := by
  intro i
  have : (fun j => ((R ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v) (i, j)) = ∑ i', R i i' • fun j => v (i', j) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  show (fun j => ((R ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v) (i, j)) ∈ V'.inertiaInvariantsKerMonodromy
  rw [this]
  exact Submodule.sum_mem _ fun i' _ => Submodule.smul_mem _ _ (hv i')

theorem Linv_tensor_unramified_eq_prod_det {V : LocalCorrespondence.WD x n} {V' : LocalCorrespondence.WD x m} {U : LocalCorrespondence.WD x l} (h : V.IsTensorProductWD V' U) (hV : V.Unr) (Φ : x.W)
    (s : ℂ) : ∃ d : Fin n → ℂ, (V.ρ Φ).charpoly.roots = Finset.univ.val.map d ∧
      U.WeilDeligneLFactorInv Φ s = ∏ i, LocalCorrespondence.detOn (1 - ((x.q : ℂ) ^ (-s) * d i) • V'.ρ Φ) V'.inertiaInvariantsKerMonodromy := by
  obtain ⟨hl, T, S, hTM⟩ := ArtinGaloisProofs.WeilDeligneProjectionFormula.exists_tensor_matrices_of_isTensor h
  obtain ⟨b, d, hbd⟩ := exists_eigenbasis (V.ρ Φ) (V.ss Φ)
  obtain ⟨hPQ, hQP, hAP, hroots⟩ := roots_of_eig b d hbd
  set P := (Pi.basisFun ℂ (Fin n)).toMatrix b
  set Q := b.toMatrix (Pi.basisFun ℂ (Fin n))
  refine ⟨d, hroots, ?_⟩
  set z : ℂ := (x.q : ℂ) ^ (-s)
  set B := V'.ρ Φ
  let fT := eqvOf T S hTM.ts hTM.st
  let kP : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  let kQ : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := Q ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  have hkPQ : kP * kQ = 1 := by
    simp only [kP, kQ]; rw [← Matrix.mul_kronecker_mul, hPQ, Matrix.one_mul, Matrix.one_kronecker_one]
  have hkQP : kQ * kP = 1 := by
    simp only [kP, kQ]; rw [← Matrix.mul_kronecker_mul, hQP, Matrix.one_mul, Matrix.one_kronecker_one]
  let fP := eqvOf kP kQ hkPQ hkQP
  have hinv : U.inertiaInvariantsKerMonodromy = (InvariantRowsSubmodule V' n).map fT.toLinearMap := by
    ext y
    constructor
    · intro hy
      rw [mem_inertiaInvariantsKerN_iff] at hy
      obtain ⟨h1, h2⟩ := hy
      refine ⟨S *ᵥ y, fun i => ?_, ?_⟩
      · rw [mem_inertiaInvariantsKerN_iff]
        constructor
        · intro w hw
          have e : S *ᵥ (U.ρ w *ᵥ y) = S *ᵥ y := by rw [h1 w hw]
          rw [Matrix.mulVec_mulVec, hTM.sr w, unr_rho hV hw, ← Matrix.mulVec_mulVec] at e
          funext j
          have := congrFun e (i, j)
          rwa [kron_one_apply] at this
        · have e : S *ᵥ (U.N *ᵥ y) = 0 := by rw [h2, Matrix.mulVec_zero]
          rw [Matrix.mulVec_mulVec, hTM.sN, hV.1, Matrix.zero_kronecker, zero_add, ← Matrix.mulVec_mulVec] at e
          funext j
          have := congrFun e (i, j)
          rwa [kron_one_apply] at this
      · show T *ᵥ (S *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, hTM.ts, Matrix.one_mulVec]
    · rintro ⟨v, hv, rfl⟩
      show T *ᵥ v ∈ U.inertiaInvariantsKerMonodromy
      rw [mem_inertiaInvariantsKerN_iff]
      constructor
      · intro w hw
        rw [Matrix.mulVec_mulVec, hTM.hr w, ← Matrix.mulVec_mulVec, unr_rho hV hw]
        congr 1
        funext p
        obtain ⟨i, j⟩ := p
        rw [kron_one_apply]
        exact congrFun ((mem_inertiaInvariantsKerN_iff.1 (hv i)).1 w hw) j
      · rw [Matrix.mulVec_mulVec, hTM.hN, hV.1, Matrix.zero_kronecker, zero_add, ← Matrix.mulVec_mulVec]
        have : ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V'.N) *ᵥ v = 0 := by
          funext p
          obtain ⟨i, j⟩ := p
          rw [kron_one_apply]
          exact congrFun (mem_inertiaInvariantsKerN_iff.1 (hv i)).2 j
        rw [this, Matrix.mulVec_zero]
  have hWP : (InvariantRowsSubmodule V' n).map fP.toLinearMap = InvariantRowsSubmodule V' n := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact kronecker_one_mulVec_mem_invariantRowsSubmodule V' P hv
    · intro v hv
      refine ⟨kQ *ᵥ v, kronecker_one_mulVec_mem_invariantRowsSubmodule V' Q hv, ?_⟩
      show kP *ᵥ (kQ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, hkPQ, Matrix.one_mulVec]
  have hc : ∀ v, fT ((1 - z • (V.ρ Φ ⊗ₖ B)).mulVecLin v) = (1 - z • U.ρ Φ).mulVecLin (fT v) := by
    intro v
    show T *ᵥ ((1 - z • (V.ρ Φ ⊗ₖ B)) *ᵥ v) = (1 - z • U.ρ Φ) *ᵥ (T *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hTM.hr Φ]
  have hc2 : ∀ v, fP ((1 - z • (Matrix.diagonal d ⊗ₖ B)).mulVecLin v) =
      (1 - z • (V.ρ Φ ⊗ₖ B)).mulVecLin (fP v) := by
    intro v
    show kP *ᵥ ((1 - z • (Matrix.diagonal d ⊗ₖ B)) *ᵥ v) = (1 - z • (V.ρ Φ ⊗ₖ B)) *ᵥ (kP *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    simp only [kP]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← hAP, Matrix.one_mul, Matrix.mul_one]
  show LocalCorrespondence.detOn (1 - z • U.ρ Φ) U.inertiaInvariantsKerMonodromy = _
  rw [detOn_eq_restrictedDet, hinv, ← restrictedDet_conj fT _ _ hc (InvariantRowsSubmodule V' n), ← hWP, ← restrictedDet_conj fP _ _ hc2 (InvariantRowsSubmodule V' n)]
  exact restrictedDet_diagonal_kronecker V' d B z (ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN V' Φ)
end lten2

end ArtinGaloisProofs.TensorFunctionalEquation
