import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GramSchmidtColumns
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem expo {R : Type} [CommRing R] {n : ℕ} (β : Fin n → R) (e : Fin n → Fin n → ℕ) (S : Finset (Fin n)) :
    ∏ j ∈ S, ((∏ l, β l ^ (2 * e j l)) * β j) ^ 2 =
      ∏ l, β l ^ (2 * ∑ j ∈ S, (2 * e j l + if l = j then 1 else 0)) := by
  simp_rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_pow, ← Finset.prod_pow]
  have : β j ^ 2 = ∏ l, (if l = j then β l ^ 2 else 1) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs with h
  · ring
  · ring

theorem core {R : Type} [CommRing R] {n : ℕ} (K B : Matrix (Fin n) (Fin n) R) (hK : Kᵀ * K = 1) (S : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ S) (c : Fin n) (hz : ∀ l, l ∉ S → l ≠ i → B l c = 0) (lam : Fin n → R) (v : Fin n → Fin n → R)
    (hv : ∀ j ∈ S, ∀ a, v j a = lam j * K a j) (a : Fin n) :
    (∏ j ∈ S, ∑ a', v j a' * v j a') * (K * B) a c -
      ∑ j ∈ S, (∏ j' ∈ S.erase j, ∑ a', v j' a' * v j' a') * (∑ a', (K * B) a' c * v j a') * v j a =
    (∏ j ∈ S, lam j ^ 2) * B i c * K a i := by
  have hO : ∀ j, ∑ a', K a' j * K a' j = 1 := fun j => by
    have := congrFun (congrFun hK j) j
    simpa [Matrix.mul_apply] using this
  have hN : ∀ j ∈ S, ∑ a', v j a' * v j a' = lam j ^ 2 := fun j hj => by
    have : ∀ a', v j a' * v j a' = lam j ^ 2 * (K a' j * K a' j) := fun a' => by rw [hv j hj]; ring
    simp_rw [this]; rw [← Finset.mul_sum, hO, mul_one]
  have hKB : Kᵀ * (K * B) = B := by rw [← Matrix.mul_assoc, hK, Matrix.one_mul]
  have hD : ∀ j ∈ S, ∑ a', (K * B) a' c * v j a' = lam j * B j c := fun j hj => by
    have h1 := congrFun (congrFun hKB j) c
    rw [Matrix.mul_apply] at h1
    simp only [Matrix.transpose_apply] at h1
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [hv j hj]; ring
  have hT : ∀ j ∈ S, (∏ j' ∈ S.erase j, ∑ a', v j' a' * v j' a') * (∑ a', (K * B) a' c * v j a') * v j a =
      (∏ j ∈ S, lam j ^ 2) * (K a j * B j c) := fun j hj => by
    rw [hD j hj, hv j hj, Finset.prod_congr rfl fun j' hj' => hN j' (Finset.mem_of_mem_erase hj'),
      ← Finset.prod_erase_mul S _ hj]
    ring
  rw [Finset.sum_congr rfl hT, Finset.prod_congr rfl hN, ← Finset.mul_sum, ← mul_sub]
  have hs : (K * B) a c = ∑ l ∈ insert i S, K a l * B l c := by
    rw [Matrix.mul_apply]
    refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_).symm
    rw [Finset.mem_insert, not_or] at hl
    rw [hz l hl.2 hl.1, mul_zero]
  rw [hs, Finset.sum_insert hi]; ring

theorem gram {R : Type} [CommRing R] {n : ℕ} (K B : Matrix (Fin n) (Fin n) R) (hK : Kᵀ * K = 1)
    (hB : ∀ a c, c < a → B a c = 0) (p : ℕ) :
    (of fun i j : {i : Fin n // i.val < p} => ∑ a, (K * B) a i.1 * (K * B) a j.1).det =
      (∏ i : Fin n with i.val < p, B i i) ^ 2 := by
  let Bs : Matrix {i : Fin n // i.val < p} {i : Fin n // i.val < p} R := B.submatrix Subtype.val Subtype.val
  have h1 : (of fun i j : {i : Fin n // i.val < p} => ∑ a, (K * B) a i.1 * (K * B) a j.1) = Bsᵀ * Bs := by
    ext i j
    have e1 : (K * B)ᵀ * (K * B) = Bᵀ * B := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Kᵀ, hK, Matrix.one_mul]
    have e2 := congrFun (congrFun e1 i.1) j.1
    rw [Matrix.mul_apply, Matrix.mul_apply] at e2
    simp only [Matrix.transpose_apply] at e2
    rw [of_apply, e2, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Bs, submatrix_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter fun a : Fin n => a.val < p) (fun x => by simp)
      (fun a => B a i.1 * B a j.1)]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_).symm
    have : i.1 < a := by
      have h2 : ¬ a.val < p := fun h => ha (by simp [h])
      exact Fin.lt_def.2 (by have := i.2; omega)
    rw [hB a i.1 this, zero_mul]
  have h2 : Bs.BlockTriangular id := fun i j hij => hB _ _ hij
  rw [h1, det_mul, det_transpose, det_of_isUpperTriangular h2, ← sq]
  congr 1
  exact (Finset.prod_subtype (Finset.univ.filter fun a : Fin n => a.val < p) (fun x => by simp) (fun a => B a a)).symm

end GeneralLinearForms.GodementJacquet.GramSchmidtColumns
