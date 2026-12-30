import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.SmallFiniteParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalNorm
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Traces
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par
open scoped Classical Matrix Kronecker
noncomputable section
namespace ArtinGaloisProofs.SmallnessUnderOperations
set_option backward.isDefEq.respectTransparency false

variable {x : LF} {n m l : ℕ}

theorem det_of_conj {A B J : Mat n} (hJ : Function.Surjective J.mulVecLin) (h : A * J = J * B) : A.det = B.det := by
  have hu : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).1 (Matrix.mulVec_surjective_iff_isUnit.1 hJ)
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm J.det] at this
  exact mul_right_cancel₀ hu.ne_zero this

theorem det_bd {ι : Type} [Fintype ι] {d : ι → ℕ} (D : ∀ i, Mat (d i)) :
    (Matrix.blockDiagonal' D).det = ∏ i, (D i).det := by
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have h := (Matrix.blockTriangular_blockDiagonal' D).det_fintype
  convert h using 1
  · congr! 2
  refine Finset.prod_congr rfl fun i _ => Eq.symm ?_
  let e : {p : Σ j, Fin (d j) // p.1 = i} ≃ Fin (d i) :=
    Equiv.sigmaSubtype i
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext a b
  simp [e, Matrix.toSquareBlock_def, Equiv.sigmaSubtype]

theorem det_sum {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {s : ι → ℂ} {U : WD x n}
    (h : WD.IsSum V s U) (w : x.W) : (U.ρ w).det = ∏ i, (nrm (s i) w ^ d i * ((V i).ρ w).det) := by
  obtain ⟨hn, j, hj, hw⟩ := h
  have e : (Σ i, Fin (d i)) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hn])
  let J : Matrix (Fin n) (Σ i, Fin (d i)) ℂ := Matrix.of fun a p => j p.1 a p.2
  let D : Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℂ := Matrix.blockDiagonal' fun i => nrm (s i) w • (V i).ρ w
  have hs : Function.Surjective (J.submatrix id e.symm).mulVecLin := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hj, iSup_le_iff]
    rintro i _ ⟨a, rfl⟩
    refine ⟨fun b => (Pi.single i a : ∀ i, Fin (d i) → ℂ) (e.symm b).1 (e.symm b).2, ?_⟩
    ext r
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, J, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    rw [Equiv.sum_comp e.symm (fun p => j p.1 r p.2 * (Pi.single i a : ∀ i, Fin (d i) → ℂ) p.1 p.2),
      Fintype.sum_sigma, Fintype.sum_eq_single i]
    · simp
    · intro q hq
      simp [Pi.single_eq_of_ne hq]
  have h1 : U.ρ w * J = J * D := by
    ext a ⟨i, b⟩
    have := congrFun (congrFun ((hw i).2 w) a) b
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, J, Matrix.of_apply]
    rw [this, Fintype.sum_sigma, Fintype.sum_eq_single i]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [D]; ring
    · intro q hq
      simp [D, Matrix.blockDiagonal'_apply_ne _ _ _ hq]
  have h2 : U.ρ w * J.submatrix id e.symm = J.submatrix id e.symm * D.submatrix e.symm e.symm := by
    rw [show J.submatrix id e.symm * D.submatrix e.symm e.symm = (J * D).submatrix id e.symm from
      Matrix.submatrix_mul_equiv _ _ _ _ _, ← h1]
    rfl
  rw [det_of_conj hs h2, Matrix.det_submatrix_equiv_self, det_bd]
  exact Finset.prod_congr rfl fun i _ => by rw [Matrix.det_smul, Fintype.card_fin]

theorem det_of_isTensor {V : WD x n} {V' : WD x m} {U : WD x l} (h : V.IsTensorProductWD V' U) (w : x.W) :
    (U.ρ w).det = (V.ρ w).det ^ m * (V'.ρ w).det ^ n := by
  obtain ⟨hl, t, ht, hw⟩ := h
  subst hl
  let J : Matrix (Fin (n * m)) (Fin n × Fin m) ℂ :=
    Matrix.of fun a p => t (Pi.single p.1 1) (Pi.single p.2 1) a
  have hJ : ∀ a b, t a b = J *ᵥ fun p => a p.1 * b p.2 := by
    intro a b
    funext c
    conv_lhs => rw [pi_eq_sum_univ' a, pi_eq_sum_univ' b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, J, Matrix.of_apply]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  have hs : Function.Surjective (J.submatrix id e.symm).mulVecLin := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← ht, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    refine ⟨fun c => a (e.symm c).1 * b (e.symm c).2, ?_⟩
    rw [hJ, Matrix.mulVecLin_apply]
    funext c
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e.symm (fun p => J c p * (a p.1 * b p.2))
  have h1 : U.ρ w * J = J * (V.ρ w ⊗ₖ V'.ρ w) := by
    ext c ⟨i, k⟩
    have := congrFun ((hw (Pi.single i 1) (Pi.single k 1)).2 w) c
    rw [hJ (V.ρ w *ᵥ _)] at this
    simp only [Matrix.mulVec, dotProduct] at this
    simp only [Matrix.mul_apply, J, Matrix.of_apply, Matrix.kroneckerMap_apply]
    simpa [Pi.single_apply, J] using this
  have h2 : U.ρ w * J.submatrix id e.symm = J.submatrix id e.symm * (V.ρ w ⊗ₖ V'.ρ w).submatrix e.symm e.symm := by
    rw [show J.submatrix id e.symm * (V.ρ w ⊗ₖ V'.ρ w).submatrix e.symm e.symm = (J * (V.ρ w ⊗ₖ V'.ρ w)).submatrix id e.symm from
      Matrix.submatrix_mul_equiv _ _ _ _ _, ← h1]
    rfl
  rw [det_of_conj hs h2, Matrix.det_submatrix_equiv_self, Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin]

theorem det_dual {V U : WD x n} (h : V.IsDual U) (w : x.W) : (U.ρ w).det = (V.ρ w).det⁻¹ := by
  obtain ⟨B, -, hB⟩ := h
  have := congrArg Matrix.det (hB w)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
  refine eq_inv_of_mul_eq_one_right ?_
  have hb := ArtinGaloisProofs.e_r1.gl_det_ne B
  apply mul_right_cancel₀ hb
  rw [one_mul]
  calc (V.ρ w).det * (U.ρ w).det * B.val.det = (V.ρ w).det * B.val.det * (U.ρ w).det := by ring
    _ = _ := this

theorem det_iso {V U : WD x n} (h : V.Iso U) (w : x.W) : (U.ρ w).det = (V.ρ w).det := by
  obtain ⟨X, -, hX⟩ := h
  have := congrArg Matrix.det (hX w)
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm X.val.det] at this
  exact mul_right_cancel₀ (ArtinGaloisProofs.e_r1.gl_det_ne X) this

theorem det_ne (V : WD x n) (w : x.W) : (V.ρ w).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (map_mul V.ρ w w⁻¹)
  rw [mul_inv_cancel, map_one, Matrix.det_one, Matrix.det_mul, h, zero_mul] at this
  exact one_ne_zero this

theorem nrm_im {y : LF} (e : Ext x y) {w' : y.W} {w : x.W} (hi : e.Im w' w) (s : ℂ) : nrm s w = nrm s w' := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨M', ho⟩ := WeilDeligneDictionary.exists_model_extension x y e M
  obtain ⟨ho', -, him⟩ := WeilDeligneDictionary.Fin1.ovFact x y e M M' 1 ho
  have hc := (him w' w).1 hi
  rw [← WeilDeligneDictionary.WeilDeligneTransport.nrm_eq M s w, ← WeilDeligneDictionary.WeilDeligneTransport.nrm_eq M' s w']
  have hm : ((M'.θ w') : CharactersWithLocalConditions.G) ∈ M'.pt.W := (M'.θ w').2
  have h := ho'.nrm WeilDeligneTheory.weil s hm
  simp only [one_mul, inv_one, mul_one] at h hc
  rw [h, hc]

end ArtinGaloisProofs.SmallnessUnderOperations
