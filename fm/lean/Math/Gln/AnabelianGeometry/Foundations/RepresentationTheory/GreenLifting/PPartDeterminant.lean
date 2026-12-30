import Mathlib

namespace PadicSections
namespace G
namespace UnipotentCharpolyDeterminant

open Matrix Polynomial

theorem det_one_add {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]
    (N : Matrix n n K) (hN : IsNilpotent N) : (1 + N).det = 1 := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN.neg
  have h0 : (-N).charpoly = X ^ Fintype.card n := sub_eq_zero.mp h.eq_zero
  have h2 := Matrix.eval_charpoly (-N) 1
  rw [h0] at h2
  simp only [eval_pow, eval_X, one_pow, sub_neg_eq_add] at h2
  rw [h2]
  congr 1

theorem det_add_field {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]
    (M N : Matrix n n K) (hc : Commute M N) (hN : IsNilpotent N) : (M + N).det = M.det := by
  by_cases hM : IsUnit M
  · obtain ⟨u, rfl⟩ := hM
    have h1 : (u : Matrix n n K) + N = u * (1 + (↑u⁻¹ : Matrix n n K) * N) := by
      rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
    have hc' : Commute (↑u⁻¹ : Matrix n n K) N := hc.units_inv_left
    rw [h1, det_mul, det_one_add _ (hc'.isNilpotent_mul_left hN), mul_one]
  · have hMN : ¬ IsUnit (M + N) := by
      intro h
      apply hM
      have e : M = -N + (M + N) := by abel
      rw [e]
      exact hN.neg.isUnit_add_right_of_commute h ((hc.symm.add_right (Commute.refl N)).neg_left)
    have d1 : M.det = 0 := by
      by_contra h
      exact hM ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h))
    have d2 : (M + N).det = 0 := by
      by_contra h
      exact hMN ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    rw [d1, d2]

theorem det_add_domain {R : Type} [CommRing R] [IsDomain R] {n : Type} [Fintype n]
    [DecidableEq n] (M N : Matrix n n R) (hc : Commute M N) (hN : IsNilpotent N) :
    (M + N).det = M.det := by
  apply IsFractionRing.injective R (FractionRing R)
  rw [RingHom.map_det, RingHom.map_det, map_add]
  exact det_add_field _ _ (hc.map _) (hN.map _)

theorem charpoly_mul_unip {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n k) (hc : Commute A B) (hB : IsNilpotent (B - 1)) :
    (A * B).charpoly = A.charpoly := by
  unfold Matrix.charpoly
  set f := (C : k →+* k[X]).mapMatrix (m := n)
  have key : charmatrix (A * B) = charmatrix A + -(f A * f (B - 1)) := by
    simp only [charmatrix, map_mul, map_sub, map_one, f, mul_sub, mul_one]
    abel
  have hAB : Commute (f A) (f (B - 1)) := (hc.sub_right (Commute.one_right A)).map f
  rw [key]
  apply det_add_domain
  · refine Commute.neg_right ?_
    refine Commute.sub_left ?_ ?_
    · exact Matrix.scalar_commute _ (fun r => Commute.all _ _) _
    · exact (Commute.refl (f A)).mul_right hAB
  · exact (hAB.isNilpotent_mul_left (hB.map f)).neg

end UnipotentCharpolyDeterminant
end G
end PadicSections
