import Mathlib

namespace PadicSections.G.CofactorLaplace

variable {R : Type} [CommRing R]

noncomputable def cof {m : ℕ} (N : Matrix (Fin m) (Fin (m + 1)) R) (j : Fin (m + 1)) : R :=
  (-1) ^ (j : ℕ) * (N.submatrix id j.succAbove).det

theorem cof_row {m : ℕ} (N : Matrix (Fin m) (Fin (m + 1)) R) (k : Fin m) :
    ∑ j, cof N j * N k j = 0 := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j => Fin.cases (motive := fun _ => R) (N k j) (fun a => N a j) i
  have hA0 : ∀ j, A 0 j = N k j := fun j => by
    rfl
  have hAs : ∀ a j, A a.succ j = N a j := fun a j => by
    simp only [A, Matrix.of_apply, Fin.cases_succ]
  have h0 : A.det = 0 :=
    Matrix.det_zero_of_row_eq (i := 0) (j := k.succ) (Fin.succ_ne_zero k).symm (by
      funext j; rw [hA0, hAs])
  rw [Matrix.det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : A.submatrix Fin.succ j.succAbove = N.submatrix id j.succAbove := by
    ext a b; simp only [Matrix.submatrix_apply, id, hAs]
  rw [hs, hA0, cof]
  ring

theorem laplace {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (p : Fin (m + 1))
    (N : Matrix (Fin m) (Fin (m + 1)) R) (hN : ∀ k j, M (p.succAbove k) j = N k j) :
    M.det = (-1) ^ (p : ℕ) * ∑ j, cof N j * M p j := by
  rw [Matrix.det_succ_row M p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : M.submatrix p.succAbove j.succAbove = N.submatrix id j.succAbove := by
    ext a b; simp only [Matrix.submatrix_apply, id, hN]
  rw [hs, cof, pow_add]
  ring

end PadicSections.G.CofactorLaplace
