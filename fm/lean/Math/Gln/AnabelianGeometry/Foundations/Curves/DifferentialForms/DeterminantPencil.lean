import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.LaurentOrder

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

section
variable {k : Type} [Field k]

theorem laurentResidueMulDeriv_eq_coeff_mul_coeff (A B : LaurentSeries k) (hA : ∀ m : ℤ, m < -1 → A.coeff m = 0)
    (hB : ∀ m : ℤ, m < 1 → B.coeff m = 0) : LaurentResidueMulDeriv A B = B.coeff 1 * A.coeff (-1) := by
  unfold LaurentResidueMulDeriv
  rw [finsum_eq_single _ (1 : ℤ)]
  · simp
  · intro n hn
    rcases lt_or_gt_of_ne hn with h | h
    · rw [hB n h]; simp
    · rw [hA (-n) (by omega)]; simp

theorem exists_det_add_smul_ne_zero [Infinite k] {n : ℕ} (G0 G1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)
    (hrow : ∀ j, G0 (Fin.last n) j = 0) (hcol : ∀ i, G0 i (Fin.last n) = 0)
    (hsub : (G0.submatrix Fin.castSucc Fin.castSucc).det ≠ 0)
    (hc : G1 (Fin.last n) (Fin.last n) ≠ 0) : ∃ μ : k, μ ≠ 0 ∧ (G0 + μ • G1).det ≠ 0 := by
  classical
  set L := Fin.last n
  set N0 := G0.updateRow L (G1 L)
  set N1 := G1.updateRow L 0
  have key : ∀ μ : k, (G0 + μ • G1).det = μ * (N0 + μ • N1).det := by
    intro μ
    have e : G0 + μ • G1 = (N0 + μ • N1).updateRow L (μ • ((N0 + μ • N1) L)) := by
      ext i j
      by_cases hi : i = L
      · subst hi
        simp [N0, N1, Matrix.updateRow_self, hrow]
      · simp [N0, N1, Matrix.updateRow_ne hi]
    rw [e, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have hN0 : N0.det ≠ 0 := by
    rw [Matrix.det_succ_column N0 L, Finset.sum_eq_single L]
    · have hs : N0.submatrix L.succAbove L.succAbove = G0.submatrix Fin.castSucc Fin.castSucc := by
        ext i j
        simp [N0, L, Fin.succAbove_last]
      rw [hs]
      have : N0 L L = G1 L L := by simp [N0]
      rw [this]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hc) hsub
    · intro i _ hi
      have : N0 i L = 0 := by simp [N0, Matrix.updateRow_ne hi, hcol]
      rw [this]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  set P : Polynomial k := (N0.map Polynomial.C + (Polynomial.X : Polynomial k) • N1.map Polynomial.C).det
  have hev : ∀ μ : k, P.eval μ = (N0 + μ • N1).det := by
    intro μ
    have := RingHom.map_det (Polynomial.evalRingHom μ)
      (N0.map Polynomial.C + (Polynomial.X : Polynomial k) • N1.map Polynomial.C)
    rw [Polynomial.coe_evalRingHom] at this
    rw [this]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, smul_eq_mul,
      map_add, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  have hP : P ≠ 0 := by
    intro h
    have := hev 0
    rw [h, Polynomial.eval_zero, zero_smul, add_zero] at this
    exact hN0 this.symm
  obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset (insert 0 P.roots.toFinset)
  refine ⟨μ, fun h => hμ (by simp [h]), ?_⟩
  rw [key]
  refine mul_ne_zero (fun h => hμ (by simp [h])) ?_
  rw [← hev]
  intro h
  exact hμ (Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 h)))

end

end G
end PadicSections
