import Mathlib

namespace PadicSections
namespace G
namespace BlockTriangularCharpoly

open Matrix Polynomial

theorem det_blockTriangular_of_injective {R ι α : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [LinearOrder α]
    (M : Matrix ι ι R) (b : ι → α) (hb : Function.Injective b) (h : M.BlockTriangular b) :
    M.det = ∏ i, M i i := by
  letI : LinearOrder ι := LinearOrder.lift' b hb
  exact Matrix.det_of_isUpperTriangular (fun i j hij => h hij)

theorem charpoly_blockTriangular_of_injective {R ι α : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [LinearOrder α]
    (M : Matrix ι ι R) (b : ι → α) (hb : Function.Injective b) (h : M.BlockTriangular b) :
    M.charpoly = ∏ i, (X - C (M i i)) := by
  rw [Matrix.charpoly, det_blockTriangular_of_injective _ b hb h.charmatrix]
  simp [charmatrix_apply_eq]

theorem roots_prod {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι] (d : ι → R) :
    (∏ i, (X - C (d i))).roots = Finset.univ.val.map d := by
  rw [Finset.prod_eq_multiset_prod, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map d),
    Multiset.map_map]
  rfl

theorem roots_charpoly_blockTriangular_of_injective {R ι α : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]
    [LinearOrder α] (M : Matrix ι ι R) (b : ι → α) (hb : Function.Injective b)
    (h : M.BlockTriangular b) : M.charpoly.roots = Finset.univ.val.map (fun i => M i i) := by
  rw [charpoly_blockTriangular_of_injective M b hb h, roots_prod]

theorem charpoly_sim {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A P T : Matrix ι ι R) (hP : IsUnit P) (h : A * P = P * T) : A.charpoly = T.charpoly := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have hT : T = P⁻¹ * A * P := by
    rw [mul_assoc, h, ← mul_assoc, Matrix.nonsing_inv_mul _ hd, one_mul]
  rw [hT]
  have := Matrix.charpoly_units_conj' hP.unit A
  simpa using this.symm

end BlockTriangularCharpoly
end G
end PadicSections
