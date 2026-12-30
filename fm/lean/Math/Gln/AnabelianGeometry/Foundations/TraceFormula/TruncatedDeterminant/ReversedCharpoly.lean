import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TruncatedDeterminant.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem truncDet_one_holds : TruncatedDetZeroEqOne := by
  intro k E _ _ _ _ M
  unfold truncatedDeterminant
  simp only [map_zero, Matrix.map_zero, smul_zero, Finset.sum_const_zero, add_zero, Matrix.det_one,
    Polynomial.coe_one]
  exact PowerSeries.trunc_one M

theorem truncDet_reverse_holds : TruncatedDetReverseCharpoly := by
  intro k E _ _ _ _ M A
  unfold truncatedDeterminant
  set b := Module.finBasis k E
  set m := LinearMap.toMatrix b b A
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp only [zero_add, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty,
      add_zero, Matrix.det_one, Polynomial.coe_one, PowerSeries.trunc_one]
    ext n
    rw [PowerSeries.coeff_trunc, Polynomial.coeff_one]
    rcases n with _ | n
    · simp [Polynomial.coeff_coe, Polynomial.coeff_zero_reverse, (LinearMap.charpoly_monic A).leadingCoeff]
    · simp
  · have hsum : ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) •
        (LinearMap.toMatrix b b (if i = 1 then -A else 0)).map C = -((X : k[X]) • m.map C) := by
      rw [Finset.sum_eq_single 1]
      · simp [m, Matrix.map_neg]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hM⟩) h
    rw [hsum, ← sub_eq_add_neg, ← Matrix.charpolyRev, ← Matrix.reverse_charpoly,
      show m.charpoly = A.charpoly from LinearMap.charpoly_toMatrix A b]

end G
end PadicSections
