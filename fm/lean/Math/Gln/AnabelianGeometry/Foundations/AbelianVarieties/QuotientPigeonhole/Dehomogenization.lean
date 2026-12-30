import Mathlib

noncomputable section

open MvPolynomial

namespace PadicSections.G.ZarhinThetaJacobians

theorem eval_one_finSuccEquiv_ne_zero_of_isHomogeneous {L : Type} [Field L] {h D : ℕ} (G : MvPolynomial (Fin (h + 2)) L)
    (hG0 : G ≠ 0) (hG : G.IsHomogeneous D) :
    Polynomial.eval 1 (finSuccEquiv L (h + 1) G) ≠ 0 := by
  set F := finSuccEquiv L (h + 1) G with hF
  have hF0 : F ≠ 0 := by
    intro h0; apply hG0; exact (finSuccEquiv L (h + 1)).injective (by rw [← hF, h0, map_zero])
  have hdeg : F.natDegree ≤ D := by
    rw [hF, natDegree_finSuccEquiv, ← hG.totalDegree hG0]
    exact degreeOf_le_totalDegree _ _
  obtain ⟨i₀, hi₀⟩ : ∃ i, F.coeff i ≠ 0 := by
    by_contra hc; simp only [not_exists, not_not] at hc; exact hF0 (Polynomial.ext fun i => by simp [hc i])
  have hi₀le : i₀ ≤ F.natDegree := Polynomial.le_natDegree_of_ne_zero hi₀
  intro hev
  apply hi₀
  have hsum := congrArg (homogeneousComponent (D - i₀)) hev
  rw [Polynomial.eval_eq_sum_range, map_sum, map_zero] at hsum
  rw [Finset.sum_eq_single i₀] at hsum
  · rw [one_pow, mul_one, homogeneousComponent_of_mem
      ((mem_homogeneousSubmodule _ _).mpr (hG.finSuccEquiv_coeff_isHomogeneous i₀ (D - i₀) (by omega))),
      if_pos rfl] at hsum
    exact hsum
  · intro i hi hne
    have hile : i ≤ D := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hdeg
    rw [one_pow, mul_one, homogeneousComponent_of_mem
      ((mem_homogeneousSubmodule _ _).mpr (hG.finSuccEquiv_coeff_isHomogeneous i (D - i) (by omega))),
      if_neg (by omega)]
  · intro h'; exact absurd (Finset.mem_range.mpr (by omega)) h'

end PadicSections.G.ZarhinThetaJacobians
