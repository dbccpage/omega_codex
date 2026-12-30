import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.OrbitMatricesPairing
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.LocalData
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalDataUniqueness
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGaloisProofs.InertUnfolding₂

section gen
variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x)

theorem mv_mp {r : ℕ} (P : x.G r) (hP : ‖P.val.det‖ = 1) :
    MeasurePreserving (fun z : Fin r → x.K => P.val *ᵥ z) (mu D (Fin r)) (mu D (Fin r)) := by
  have h1 := (rows_mp D Unit P 0).1
  have hn : ‖P.val.det‖₊ = 1 := by ext; simpa using hP
  rw [hn, inv_one, one_pow, one_smul] at h1
  have e1 := measurePreserving_reindex D (Equiv.prodPUnit (Fin r))
  have e2 := measurePreserving_reindex D (Equiv.prodPUnit (Fin r)).symm
  have := e2.comp (h1.comp e1)
  convert this using 1
  funext z i
  simp [Matrix.mulVec, dotProduct]

theorem measurePreserving_mulVec_of_norm_det_eq_one {r : ℕ} (κ : Type) [Fintype κ] (P : x.G r) (hP : ‖P.val.det‖ = 1) :
    MeasurePreserving (fun (Z : Fin r × κ → x.K) q => (P.val *ᵥ fun i => Z (i, q.2)) q.1) (mu D (Fin r × κ))
      (mu D (Fin r × κ)) := by
  have h1 := (rows_mp D κ P 0).1
  have hn : ‖P.val.det‖₊ = 1 := by ext; simpa using hP
  rw [hn, inv_one, one_pow, one_smul] at h1
  convert h1 using 1
  funext Z q
  simp

end gen

section hh
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r M : ℕ}

def mvH (P : Q.x.G r) : (Fin r → Q.x.K) ≃ₜ (Fin r → Q.x.K) where
  toFun z := P.val *ᵥ z
  invFun z := (P⁻¹).val *ᵥ z
  left_inv z := by simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  right_inv z := by simp only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def BigCellTopRowAction (P : Q.x.G r) : BigCellVariables Q n r M → BigCellVariables Q n r M :=
  Prod.map id (Prod.map id (Prod.map (fun z : Fin r → Q.x.K => P.val *ᵥ z)
    (fun (Z : Fin r × Fin (n - r - 1) → Q.x.K) q => (P.val *ᵥ fun i => Z (i, q.2)) q.1)))

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem measurePreserving_TP (P : Q.x.G r) (hP : ‖P.val.det‖ = 1) :
    MeasurePreserving (BigCellTopRowAction Q (n := n) (M := M) P) (mW Q n r M) (mW Q n r M) ∧
      MeasurableEmbedding (BigCellTopRowAction Q (n := n) (M := M) P) := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  have hr := rows_mp Q.Dx (Fin (n - r - 1)) P 0
  have e2 : MeasurableEmbedding (fun (Z : Fin r × Fin (n - r - 1) → Q.x.K) (q : Fin r × Fin (n - r - 1)) => (P.val *ᵥ fun i => Z (i, q.2)) q.1) := by
    convert hr.2 using 1; funext Z q; simp
  refine ⟨(MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
    ((mv_mp Q.Dx P hP).prod (measurePreserving_mulVec_of_norm_det_eq_one Q.Dx _ P hP))), ?_⟩
  exact MeasurableEmbedding.id.prodMap (MeasurableEmbedding.id.prodMap
    ((mvH Q P).toMeasurableEquiv.measurableEmbedding.prodMap e2))

theorem W1_T (P : Q.x.G r) (z : Fin r → Q.x.K) (Z : Fin r × Fin (n - r - 1) → Q.x.K) :
    W1 (M := M) Q (P.val *ᵥ z) (fun q => (P.val *ᵥ fun i => Z (i, q.2)) q.1) = P.val * W1 (M := M) Q z Z := by
  ext i j
  simp only [W1, BigCellTopRowEntry, Matrix.of_apply, Matrix.mul_apply]
  by_cases h0 : j.val = 0
  · simp [h0, Matrix.mulVec, dotProduct]
  · by_cases hc : j.val - 1 < n - r - 1
    · simp [h0, hc, Matrix.mulVec, dotProduct]
    · simp [h0, hc]

theorem W2_T (P : Q.x.G r) (z : Fin r → Q.x.K) (Z : Fin r × Fin (n - r - 1) → Q.x.K) :
    W2 (M := M) Q (P.val *ᵥ z) (fun q => (P.val *ᵥ fun i => Z (i, q.2)) q.1) = P.val * W2 (M := M) Q z Z := by
  ext i j
  simp only [W2, BigCellTopRowEntry, Matrix.of_apply, Matrix.mul_apply]
  by_cases h0 : M + j.val = 0
  · simp [h0, Matrix.mulVec, dotProduct]
  · by_cases hc : M + j.val - 1 < n - r - 1
    · simp [h0, hc, Matrix.mulVec, dotProduct]
    · simp [h0, hc, Matrix.mulVec, dotProduct]

theorem key (h : n = r + (M + r)) (hM : 0 < M) (P : Q.x.G r) (a : Matrix (Fin r) (Fin r) Q.x.K) (w : BigCellVariables Q n r M) :
    Q.ul n (a * P.val) * Q.yU n r (cell₃ Q h hM w).1 (cell₃ Q h hM w).2 =
      Q.ul n a * Q.yU n r (cell₃ Q h hM (BigCellTopRowAction Q P w)).1 (cell₃ Q h hM (BigCellTopRowAction Q P w)).2 * Q.ul n P.val := by
  rw [ul_eq_big_ut Q h, ul_eq_big_ut Q h, ul_eq_big_ut Q h, yU_cel_eq_big_ut Q h hM, yU_cel_eq_big_ut Q h hM]
  simp only [BigCellTopRowAction, Prod.map, id]
  rw [W1_T, W2_T, ← big_mul, ← big_mul, ← big_mul, upperTriangularBlocks_mul, upperTriangularBlocks_mul, upperTriangularBlocks_mul]
  congr 1
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

theorem psi_T (h : n = r + (M + r)) (hM : 0 < M) {r' : ℕ} (hr : r = r' + 1) (P : Q.x.G r)
    (hlast : ∀ i, P.val ⟨r', by omega⟩ i = if i = ⟨r', by omega⟩ then 1 else 0) (w : BigCellVariables Q n r M) :
    Q.inertSuperdiagonalCharacter (Q.yU n r (cell₃ Q h hM (BigCellTopRowAction Q P w)).1 (cell₃ Q h hM (BigCellTopRowAction Q P w)).2) =
      Q.inertSuperdiagonalCharacter (Q.yU n r (cell₃ Q h hM w).1 (cell₃ Q h hM w).2) := by
  rw [yU_cel_eq_big_ut Q h hM, yU_cel_eq_big_ut Q h hM, superdiagonalCharacter_eq_psi_superdiagonalSum, superdiagonalCharacter_eq_psi_superdiagonalSum, sd_big Q h hM, sd_big Q h hM]
  simp only [BigCellTopRowAction, Prod.map, id]
  rw [W1_T]
  have hs : ∀ X : Matrix (Fin r) (Fin M) Q.x.K,
      (∑ i : Fin r, ∑ j : Fin M, if i.val + 1 = r + j.val then (P.val * X) i j else 0) =
        ∑ i : Fin r, ∑ j : Fin M, if i.val + 1 = r + j.val then X i j else 0 := by
    intro X
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · have hi : i = ⟨r', by omega⟩ := Fin.ext (by have := i.isLt; show i.val = r'; omega)
      rw [hi, Matrix.mul_apply]
      simp only [hlast, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rfl
  rw [hs]

theorem HH_mul_right_of_act_invariant {m r' : ℕ} (hr : 2 * (r' + 1) < m + 1) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
    (P : Q.x.G (r' + 1)) (hP : ‖P.val.det‖ = 1)
    (hlast : ∀ i, P.val (Fin.last r') i = if i = Fin.last r' then 1 else 0)
    (hΦ : ∀ s, Φ (Q.act s (Q.ul (m + 1) P.val)) = Φ s) (a : Q.x.G (r' + 1)) :
    Q.InertSliceIntegral (m + 1) (r' + 1) Φ (a * P) = Q.InertSliceIntegral (m + 1) (r' + 1) Φ a := by
  obtain ⟨M, hM, h⟩ : ∃ M, 0 < M ∧ m + 1 = (r' + 1) + (M + (r' + 1)) :=
    ⟨m + 1 - 2 * (r' + 1), by omega, by omega⟩
  have hc := measurePreserving_and_measurableEmbedding_cel Q h hM
  have hT := measurePreserving_TP Q (n := m + 1) (M := M) P hP
  have habs : ∀ z, Q.absDetPow (a * P) z = Q.absDetPow a z := fun z => by
    simp only [QL.absDetPow, Units.val_mul, Matrix.det_mul, norm_mul, hP, mul_one]
  unfold QL.InertSliceIntegral
  rw [habs]
  congr 1
  rw [← hc.1.integral_comp hc.2, ← hc.1.integral_comp hc.2]
  conv_rhs => rw [← hT.1.integral_comp hT.2]
  congr 1
  funext w
  simp only [Units.val_mul]
  rw [key Q h hM P a.val w, act_mul, hΦ, psi_T Q h hM rfl P hlast w]

end hh

end ArtinGaloisProofs.LocalDataUniqueness
