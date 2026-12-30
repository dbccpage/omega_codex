import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace RootProductTransfer

open Polynomial

theorem prod_transfer (P : ℤ[X]) (m N : ℕ)
    (h : ((P.map (Int.castRingHom ℂ)).roots.map (fun α => 1 - α ^ m)).prod = (N : ℂ)) :
    ((P.map (Int.castRingHom (AlgebraicClosure ℚ))).roots.map (fun α => 1 - α ^ m)).prod =
      (N : AlgebraicClosure ℚ) := by
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
    convert (@AlgebraicClosure.isAlgebraic ℚ _) using 1 <;> first | rfl | exact Subsingleton.elim _ _
  set φ : AlgebraicClosure ℚ →+* ℂ :=
    (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom
  have e1 : P.map (Int.castRingHom ℂ) = (P.map (Int.castRingHom (AlgebraicClosure ℚ))).map φ := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  have e2 : (P.map (Int.castRingHom ℂ)).roots =
      (P.map (Int.castRingHom (AlgebraicClosure ℚ))).roots.map φ := by
    rw [e1]; exact (IsAlgClosed.splits _).roots_map φ
  rw [e2, Multiset.map_map] at h
  apply φ.injective
  rw [map_multiset_prod, Multiset.map_map, map_natCast, ← h]
  congr 1
  apply Multiset.map_congr rfl
  intro α _
  simp

end RootProductTransfer
end G
end PadicSections
