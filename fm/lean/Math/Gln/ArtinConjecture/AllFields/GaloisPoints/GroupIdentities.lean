import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TwistedMatrixGroup.Basic
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.BigCell.BigCell
noncomputable section
namespace ArtinAllFields.Gal
open Polynomial
variable {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) {up : Bool} {k k' x y : Mat n R} {g h : El n R}

theorem toMat_injective (ht : ∀ j, t j ∈ nonZeroDivisors R) : Function.Injective (toMat t) := ArtinAllFieldsProofs.YGroup1.toMat_injective t ht
theorem Ot.aeval_charpoly (y : Mat n R) : aeval (Ot.of t y) (toMat t y).charpoly = 0 := ArtinAllFieldsProofs.YGroup1.aeval_charpoly t y
theorem Ot.isUnit_iff : IsUnit (Ot.of t y) ↔ IsUnit (toMat t y).det := ArtinAllFieldsProofs.YGroup1.twisted_isUnit_iff_isUnit_det t
theorem TriangularMonoid.isUnit_iff : IsUnit (TriangularMonoid.of t g) ↔ IsUnit (toMat t g.y).det ∧ ∀ j, IsUnit (g.a t j) := ArtinAllFieldsProofs.YGroup1.gt_isUnit_iff t
theorem groupLaw_comm_of_mem_adjoin (y : Mat n R) (hg : Ot.of t g.y ∈ Algebra.adjoin R {Ot.of t y}) (hh : Ot.of t h.y ∈ Algebra.adjoin R {Ot.of t y}) :
    groupLaw₂ t g h = groupLaw₂ t h g := ArtinAllFieldsProofs.YGroup1.gmul_comm_of_mem_adjoin t y hg hh
theorem defect_one (j y) : defect t j 1 y = 0 ∧ defect t j y 1 = 0 := ArtinAllFieldsProofs.YGroup1.defect_one t j y

theorem triangularAlgebraMul_mem_triangular (hx : x ∈ tri n R up) (hy : y ∈ tri n R up) :
    triangularAlgebraMul t x y ∈ tri n R up ∧ ∀ i, triangularAlgebraMul t x y i i = x i i * y i i := ArtinAllFieldsProofs.YGroup1.omul_mem_tri_and_apply_diag t hx hy
theorem defect_tri (hx : x ∈ tri n R up) (hy : y ∈ tri n R up) (j) : defect t j x y = 0 := ArtinAllFieldsProofs.YGroup1.defect_tri t hx hy j
theorem minor_tri (hy : y ∈ tri n R up) (j : Fin n) : minor t j y = ∏ i : Fin (n + 1) with j.1 < i.1, y i i := ArtinAllFieldsProofs.YGroup1.minor_tri t hy j
theorem charpoly_tri (hy : y ∈ tri n R up) : (toMat t y).charpoly = ∏ i, (X - C (y i i)) := ArtinAllFieldsProofs.YGroup1.charpoly_tri t hy
theorem IsUni.uinv (hk : IsUni up k) :
    IsUni up (uinv t k) ∧ groupLaw₂ t ⟨uinv t k, 0⟩ ⟨k, 0⟩ = 1 ∧ groupLaw₂ t ⟨k, 0⟩ ⟨uinv t k, 0⟩ = 1 := ArtinAllFieldsProofs.YGroup1.uinv t hk
theorem IsUni.uconj_gmul_distrib (hk : IsUni up k) (g h) : unipotentConj t k (groupLaw₂ t g h) = groupLaw₂ t (unipotentConj t k g) (unipotentConj t k h) := by
  obtain ⟨-, -, e⟩ := IsUni.uinv t hk
  have he (z : El n R) : groupLaw₂ t ⟨k, 0⟩ (groupLaw₂ t ⟨ArtinAllFields.Gal.uinv t k, 0⟩ z) = z := by rw [← groupMul_assoc, e, one_groupMul]
  simp only [unipotentConj, groupMul_assoc, he]
theorem IsUni.uconj_one (hk : IsUni up k) : unipotentConj t k 1 = 1 := by
  rw [unipotentConj, groupMul_one, (IsUni.uinv t hk).2.1]
theorem IsUni.a_unipotentConj (hk : IsUni up k) (g : El n R) : (unipotentConj t k g).a t = g.a t := by
  funext j
  have h1 : (⟨ArtinAllFields.Gal.uinv t k, 0⟩ : El n R).a t j * (⟨k, 0⟩ : El n R).a t j = 1 := by
    rw [← a_groupMul, (IsUni.uinv t hk).2.1, a_one]
  rw [unipotentConj, a_groupMul, a_groupMul]
  linear_combination g.a t j * h1
@[simp] theorem one_unipotentConj (g : El n R) : unipotentConj t 1 g = g := by
  have h : uinv t (1 : Mat n R) = 1 := by
    rw [ArtinAllFields.Gal.uinv, orderPolyShift, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      have : i.1 ≠ 0 := fun e => hi (Fin.ext (by simpa using e))
      simp [opow, zero_pow this]
    · simp
  rw [unipotentConj, h]
  change groupLaw₂ t (groupLaw₂ t 1 g) 1 = g
  rw [one_groupMul, groupMul_one]

theorem exists_luDecomposition (ht : ∀ j, t j ∈ Ring.jacobson R) (up : Bool) (hy : IsUnit (Ot.of t y)) :
    ∃ k, IsUni (!up) k ∧ ∃ x ∈ tri n R up, y = triangularAlgebraMul t k x :=
  ArtinAllFieldsProofs.YGroup2.exists_unipotent_triangular_factorization t ht up hy
theorem luDecomposition_unique (hk : IsUni (!up) k) (hk' : IsUni (!up) k') (hx : x ∈ tri n R up) (hy : y ∈ tri n R up)
    (hu : IsUnit (Ot.of t x)) (e : triangularAlgebraMul t k x = triangularAlgebraMul t k' y) : k = k' := by
  obtain ⟨hi, e1, e2⟩ := IsUni.uinv t hk'
  have e1' : triangularAlgebraMul t (ArtinAllFields.Gal.uinv t k') k' = 1 := congrArg El.y e1
  have e2' : triangularAlgebraMul t k' (ArtinAllFields.Gal.uinv t k') = 1 := congrArg El.y e2
  have hm : IsUni (!up) (triangularAlgebraMul t (ArtinAllFields.Gal.uinv t k') k) := by
    rw [triangularAlgebraMul_eq_mul_of_triangular t hi.1 hk.1]
    exact ArtinAllFieldsProofs.YGroup2.isUni_mul hi hk
  have h1 : triangularAlgebraMul t (ArtinAllFields.Gal.uinv t k') k = 1 := ArtinAllFieldsProofs.YGroup2.eq_one_of_twistedMul_mem_tri t hm hx hu <| by
    rw [orderMul_assoc, e, ← orderMul_assoc, e1', one_orderMul]
    exact hy
  rw [← one_orderMul t k, ← e2', orderMul_assoc, h1, orderMul_one]

theorem minor_zero (j : Fin n) (y : Mat n R) : minor 0 j y = ∏ i : Fin (n + 1) with j.1 < i.1, y i i :=
  ArtinAllFieldsProofs.YGroup2.minor_zero j y
theorem defect_zero (j : Fin n) (x y : Mat n R) : defect 0 j x y =
    x j.succ j.castSucc * y j.castSucc j.succ * ∏ i : Fin (n + 1) with j.1 + 1 < i.1, x i i * y i i :=
  ArtinAllFieldsProofs.YGroup2.defect_zero j x y
theorem minor_last (t : Fin (n + 1) → R) (y) : minor t (.last n) y = y (.last _) (.last _) :=
  ArtinAllFieldsProofs.YGroup2.minor_last t y
theorem defect_last (t : Fin (n + 1) → R) (x y) : defect t (.last n) x y =
    ∑ m : Fin (n + 1), wt (Fin.init t) (.last n) m * x (.last _) m.castSucc * y m.castSucc (.last _) :=
  ArtinAllFieldsProofs.YGroup2.defect_last t x y

end ArtinAllFields.Gal
