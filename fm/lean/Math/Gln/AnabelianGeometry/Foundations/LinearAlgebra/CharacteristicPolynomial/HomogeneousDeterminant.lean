import Mathlib

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open Polynomial Matrix

theorem pow_card_mul_prod_div_sub {F : Type} [Field F] (x y : F) (hy : y ≠ 0) (s : Multiset F) :
    y ^ Multiset.card s * (s.map fun a => x / y - a).prod = (s.map fun a => x - a * y).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ, ← ih]
    field_simp

theorem det_scalar_sub_smul_eq_prod_roots {F m : Type} [Field F] [IsAlgClosed F] [Fintype m] [DecidableEq m]
    (A : Matrix m m F) (x y : F) :
    (Matrix.scalar m x - y • A).det = (A.charpoly.roots.map fun a => x - a * y).prod := by
  have hcard : Multiset.card A.charpoly.roots = Fintype.card m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]
  have hc : A.charpoly = (A.charpoly.roots.map fun a => X - C a).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (charpoly_monic A)
      IsAlgClosed.card_roots_eq_natDegree).symm
  by_cases hy : y = 0
  · subst hy
    simp [hcard]
  · have h1 : Matrix.scalar m x - y • A = y • (Matrix.scalar m (x / y) - A) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp; field_simp
      · simp [hij]
    rw [h1, det_smul, ← eval_charpoly]
    conv_lhs => rw [hc]
    rw [eval_multiset_prod, Multiset.map_map, ← hcard]
    simpa using pow_card_mul_prod_div_sub x y hy A.charpoly.roots

end VirtualEigenvalueFunctions₂
end G
end PadicSections
