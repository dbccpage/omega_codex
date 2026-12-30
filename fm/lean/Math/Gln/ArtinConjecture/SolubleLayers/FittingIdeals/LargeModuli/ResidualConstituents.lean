import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Basic
namespace ArtinSoluble.R.Setting
open Polynomial Matrix
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {A : Type} [CommRing A] [CharP A p]

theorem charpoly_smul_permutationModuleBar (a : A) (g : D.GK) :
    (a • D.PermutationModuleBar A g).charpoly = ∏ i : ZMod p, (X - C (a * (D.ωK A g : A) ^ i.val)) := by
  let f := ZMod.castHom (dvd_refl p) A
  let e : ZMod p ≃ Fin p := ⟨fun i => ⟨i.val, i.val_lt⟩, fun i => (i : ℕ), fun i => by simp,
    fun i => Fin.ext (ZMod.val_cast_of_lt i.2)⟩
  have hP : IsUnit (f.mapMatrix ((vandermonde e.symm)ᵀ.submatrix e e)) := .map _ <| by
    rw [isUnit_iff_isUnit_det, det_submatrix_equiv_self, det_transpose]
    exact (det_vandermonde_ne_zero_iff.2 e.symm.injective).isUnit
  obtain ⟨P, hP⟩ := hP
  have hP : ∀ i j, P.1 i j = f j ^ i.val := fun i j => by simp [hP]; rfl
  let T : Matrix (ZMod p) (ZMod p) A := .of fun i k =>
    a * ((D.ωK A g : A) ^ k.val * f (D.rot g) ^ (i.val - k.val) * i.val.choose k.val)
  have h : P.1 * (a • D.PermutationModuleBar A g) = T * P := by
    ext i j
    have h1 : (P.1 * (a • D.PermutationModuleBar A g)) i j = a * ((D.ωK A g : A) * f j + f (D.rot g)) ^ i.val := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (D.act g j) (Finset.mem_univ _)
        fun k _ hk => by simp [PermutationModuleBar, V_apply, hk]]
      simp [PermutationModuleBar, V_apply, hP, act]; ring
    rw [h1, add_pow, Finset.sum_subset (Finset.range_subset_range.2 (show i.val + 1 ≤ p from i.val_lt))
      (fun k _ hk => by simp [Nat.choose_eq_zero_of_lt (show i.val < k by simpa using hk)]),
      Finset.sum_range, ← e.sum_comp, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [T, of_apply, hP, show (e k : ℕ) = k.val from rfl]; ring
  rw [(Units.eq_inv_mul_iff_mul_eq P).2 h, charpoly_mul_comm, Units.mul_inv_cancel_right, ← charpoly_transpose,
    ← charpoly_reindex e, charpoly_of_upperTriangular, ← e.prod_comp]
  · simp [T]
  · intro i j hij
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp [T, Nat.choose_eq_zero_of_lt (show j.val < i.val from hij)]

end ArtinSoluble.R.Setting
