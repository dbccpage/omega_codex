import Gln.ForMathlib.Algebra.Matrix.Compound.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin

open Finset

namespace Science.SubspaceTheorem

theorem compound_cauchyBinet {n p : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin p) (Fin n) R)
    (B : Matrix (Fin n) (Fin p) R) :
    (A * B).det = ∑ K : Set.powersetCard (Fin n) p, (A.submatrix id (K.1.orderEmbOfFin (Set.powersetCard.card_eq K))).det *
      (B.submatrix (K.1.orderEmbOfFin (Set.powersetCard.card_eq K)) id).det := by
  classical
  let b := Pi.basisFun R (Fin n)
  let f : ⋀[R]^p (Fin n → R) →ₗ[R] R := exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating : (Fin p → R) [⋀^Fin p]→ₗ[R] R).compLinearMap A.mulVecLin)
  have hf : ∀ v : Fin p → Fin n → R, f (exteriorPower.ιMulti R p v) =
      (A * (Matrix.of v).transpose).det := by
    intro v
    rw [← Matrix.det_transpose]
    simp only [f, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      AlternatingMap.compLinearMap_apply]
    change Matrix.det _ = _
    congr 1
  have h := (b.exteriorPower p).sum_repr (exteriorPower.ιMulti R p fun j i => B i j)
  have h2 := congrArg f h
  rw [map_sum] at h2
  have h3 := hf fun j i => B i j
  rw [← h2] at h3
  refine h3.symm.trans ?_
  refine sum_congr rfl fun K _ => ?_
  rw [map_smul, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, hf, smul_eq_mul, mul_comm]
  congr 1
  · congr 1
    ext i j
    simp [b, Matrix.mul_apply, Pi.single_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  · rw [← Matrix.det_transpose]
    congr 1

theorem compound_mul {n : ℕ} {R : Type*} [CommRing R] (p : ℕ) (A B : Matrix (Fin n) (Fin n) R) :
    compound p (A * B) = compound p A * compound p B := by
  ext I J
  rw [Matrix.mul_apply, compound, Matrix.submatrix_mul_equiv A B _ (Equiv.refl _) _ |>.symm, compound_cauchyBinet]
  rfl

theorem compound_one {n : ℕ} {R : Type*} [CommRing R] (p : ℕ) :
    compound p (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext I J
  by_cases h : I = J
  · subst h
    rw [compound, Matrix.submatrix_one _ (I.1.orderEmbOfFin (Set.powersetCard.card_eq I)).injective]
    simp
  · rw [Matrix.one_apply_ne h]
    have : ¬ I.1 ⊆ J.1 := fun hs => h (Subtype.ext (eq_of_subset_of_card_le hs (by rw [I.2, J.2])))
    obtain ⟨i, hi, hj⟩ := not_subset.1 this
    have : i ∈ Set.range (I.1.orderEmbOfFin (Set.powersetCard.card_eq I)) := by rw [range_orderEmbOfFin]; exact hi
    obtain ⟨k, rfl⟩ := this
    refine Matrix.det_eq_zero_of_row_eq_zero k fun l => ?_
    refine Matrix.one_apply_ne fun e => hj ?_
    rw [e]; exact orderEmbOfFin_mem _ _ _

theorem compound_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : compound p (A.map f) = (compound p A).map f := by
  ext I J
  rw [Matrix.map_apply, compound, compound, RingHom.map_det]
  rfl

end Science.SubspaceTheorem
