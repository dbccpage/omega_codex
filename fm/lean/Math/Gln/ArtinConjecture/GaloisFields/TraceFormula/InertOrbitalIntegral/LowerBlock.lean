import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegral.UnipotentDeterminant
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertSliceCompactSupport
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem X_unit {n r : ℕ} (hr : r ≤ n) (a : Q.x.G r) (bM : QL.InertMiddleCoordinates n r → Q.y.K) (bF : QL.OffBlockIndex n r → Q.x.K) :
    IsUnit (Q.ul n a.val * Q.yU n r bM bF).det := by
  rw [det_mul]
  refine IsUnit.mul (Matrix.isUnit_det_of_right_inverse (B := Q.ul n (a⁻¹ : Q.x.G r).val) ?_) ?_
  · rw [← cornerBlock_mul_eq_mul Q hr, Units.mul_inv, cornerBlock_map_one]
  · rw [det_inertUnipotent_eq_one]; exact isUnit_one

theorem X_row {n r : ℕ} (a : Q.x.G r) (bM : QL.InertMiddleCoordinates n r → Q.y.K) (bF : QL.OffBlockIndex n r → Q.x.K) (i : Fin n)
    (hi : n - r ≤ i.val) (hr : 2 * r < n) (l : Fin n) :
    (Q.ul n a.val * Q.yU n r bM bF) i l = if i = l then 1 else 0 := by
  have hir : ¬ i.val < r := by omega
  rw [mul_apply, Finset.sum_eq_single i]
  · have h1 : ¬ (i.val < r ∧ i.val < r) := fun h => hir h.1
    simp only [QL.ul, QL.yU, of_apply, dif_neg h1, if_true, one_mul]
    by_cases e : i = l
    · simp [e]
    · rw [if_neg e, if_neg e, dif_neg]
      intro h; exact h.2.2 hi
  · intro p _ hp
    have h1 : ¬ (i.val < r ∧ p.val < r) := fun h => hir h.1
    have h2 : i ≠ p := fun h => hp h.symm
    simp [QL.ul, h1, h2]
  · simp

theorem inv_row {n : ℕ} (X : Matrix (Fin n) (Fin n) Q.x.K) (hX : IsUnit X.det) (i : Fin n)
    (hrow : ∀ l, X i l = if i = l then 1 else 0) (l : Fin n) : X⁻¹ i l = if i = l then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv X hX) i) l
  rw [mul_apply] at h
  simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, one_apply] at h
  exact h

theorem low {n r : ℕ} (hr : 2 * r < n) (a : Q.x.G r) (bM : QL.InertMiddleCoordinates n r → Q.y.K) (bF : QL.OffBlockIndex n r → Q.x.K)
    (i j : Fin r) :
    Q.act (Q.s0 n r) (Q.ul n a.val * Q.yU n r bM bF) ⟨n - r + i.val, by omega⟩ ⟨j.val, by omega⟩ = Q.σ (a.val i j) := by
  set X := Q.ul n a.val * Q.yU n r bM bF with hXdef
  have hX : IsUnit X.det := X_unit Q (by omega) a bM bF
  set i' : Fin n := ⟨n - r + i.val, by omega⟩ with hi'
  have hi'le : n - r ≤ i'.val := by simp [hi']
  have hrow := inv_row Q X hX i' (X_row Q a bM bF i' hi'le hr)
  unfold QL.act
  rw [Matrix.mul_assoc, mul_apply, Finset.sum_eq_single i']
  · rw [hrow, if_pos rfl, one_mul, mul_apply, Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin n)]
    · have hs : Q.s0 n r i' ⟨i.val, by omega⟩ = 1 := by
        simp only [QL.s0, of_apply, hi']
        rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      rw [hs, one_mul]
      simp only [QL.entrywiseConjugate, map_apply]
      congr 1
      rw [hXdef, mul_apply, Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin n)]
      · have h1 : (i.val < r ∧ j.val < r) := ⟨i.isLt, j.isLt⟩
        simp [QL.ul, QL.yU, h1]
      · intro p _ hp
        have h2 : p ≠ (⟨j.val, by omega⟩ : Fin n) := hp
        have h3 : ¬ (p < (⟨j.val, by omega⟩ : Fin n) ∧ ¬ j.val < r ∧ ¬ n - r ≤ p.val) := fun h => h.2.1 j.isLt
        simp only [QL.yU, of_apply, if_neg h2, dif_neg h3, mul_zero]
      · simp
    · intro p _ hp
      have : Q.s0 n r i' p = 0 := by
        simp only [QL.s0, of_apply, hi']
        rw [if_neg (by omega), if_pos (by omega), if_neg]
        intro h; apply hp; ext; simp only at h ⊢; omega
      rw [this, zero_mul]
    · simp
  · intro p _ hp
    rw [hrow, if_neg (fun h => hp h.symm), zero_mul]
  · simp

end ArtinGaloisProofs.InertSliceCompactSupport
