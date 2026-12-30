import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace CharpolyRootsOfUnityProduct

open Polynomial Matrix

variable {R : Type} [CommRing R]

theorem reflect_prod [Nontrivial R] (B : Multiset R) :
    reflect (Multiset.card B) ((B.map fun b => X - C b).prod) = (B.map fun b => 1 - C b * X).prod := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.map_cons,
      Multiset.prod_cons, add_comm, reflect_mul (F := 1) (G := Multiset.card B) _ _
        (natDegree_X_sub_C_le b) (natDegree_multiset_prod_X_sub_C_eq_card B).le, ih]
    congr 1
    rw [reflect_sub, reflect_one_X, reflect_C, pow_one]

theorem det_comp {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (q : R[X]) :
    det (1 - q • M.map C) = M.charpolyRev.comp q := by
  rw [charpolyRev, ← coe_compRingHom_apply, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]; ring

theorem charpolyRev_of [Nontrivial R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (B : Multiset R)
    (hB : M.charpoly = (B.map fun b => X - C b).prod) :
    M.charpolyRev = (B.map fun b => 1 - C b * X).prod := by
  have hc : Multiset.card B = n := by
    have := M.charpoly_natDegree_eq_dim
    rw [hB, natDegree_multiset_prod_X_sub_C_eq_card] at this
    simpa using this
  rw [← reverse_charpoly, reverse, M.charpoly_natDegree_eq_dim, Fintype.card_fin, hB, ← reflect_prod, hc]

theorem charpoly_of_rev [Nontrivial R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (B : Multiset R)
    (hc : Multiset.card B = n) (hB : M.charpolyRev = (B.map fun b => 1 - C b * X).prod) :
    M.charpoly = (B.map fun b => X - C b).prod := by
  have h1 : M.charpolyRev = reflect n M.charpoly := by
    rw [← reverse_charpoly, reverse, M.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h2 := congrArg (reflect n) h1
  rw [reflect_reflect] at h2
  rw [← h2, hB, ← reflect_prod, hc, reflect_reflect]

theorem aeval_one_sub {n : ℕ} (N : Matrix (Fin n) (Fin n) R[X]) (z : R) :
    aeval N (1 - C z * X) = 1 - z • N := by
  rw [map_sub, map_one, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]

theorem smul_smul_X {n : ℕ} (A : Matrix (Fin n) (Fin n) R[X]) (z : R) :
    z • ((X : R[X]) • A) = (C z * X) • A := by
  rw [← smul_assoc, smul_eq_C_mul]

end CharpolyRootsOfUnityProduct
end G
end PadicSections
