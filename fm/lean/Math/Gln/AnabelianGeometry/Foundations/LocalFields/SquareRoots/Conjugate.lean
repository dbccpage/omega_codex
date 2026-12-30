import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DeterminantSquareRoot.SquareRootNearOne

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial

variable {l : ℕ} [Fact l.Prime]

theorem norm_algEquiv_ellAdicAlgClosure (φ : EllAdicAlgClosure l ≃ₐ[ℚ_[l]] EllAdicAlgClosure l) (x : EllAdicAlgClosure l) : ‖φ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv φ x).symm

theorem aeval_neg_minpoly_eq_zero_of_sq_eq {F : IntermediateField ℚ_[l] (EllAdicAlgClosure l)} (s : EllAdicAlgClosure l) (c : F)
    (hs : s ^ 2 = algebraMap F (EllAdicAlgClosure l) c) (hn : s ∉ Set.range (algebraMap F (EllAdicAlgClosure l))) :
    aeval (-s) (minpoly F s) = 0 := by
  have hint : IsIntegral F s := Algebra.IsIntegral.isIntegral s
  set p : F[X] := X ^ 2 - C c with hp
  have hp0 : p ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [hp, natDegree_X_pow_sub_C] at this
    simp at this
  have hps : aeval s p = 0 := by simp [hp, hs]
  obtain ⟨q, hq⟩ := minpoly.dvd F s hps
  have hdeg : p.natDegree = (minpoly F s).natDegree + q.natDegree := by
    rw [hq, natDegree_mul (minpoly.ne_zero hint) (by rintro rfl; simp at hq; exact hp0 hq)]
  have h2 : p.natDegree = 2 := by rw [hp, natDegree_X_pow_sub_C]
  have hm1 : (minpoly F s).natDegree ≠ 1 := by
    intro h1
    exact hn ((minpoly.natDegree_eq_one_iff).1 h1)
  have hm0 : 0 < (minpoly F s).natDegree := minpoly.natDegree_pos hint
  have hq0 : q.natDegree = 0 := by omega
  rw [natDegree_eq_zero] at hq0
  obtain ⟨a, rfl⟩ := hq0
  have ha : a ≠ 0 := by rintro rfl; simp at hq; exact hp0 hq
  have hpm : aeval (-s) p = 0 := by simp [hp, hs]
  rw [hq, map_mul, aeval_C] at hpm
  rcases mul_eq_zero.1 hpm with h | h
  · exact h
  · exact absurd ((map_eq_zero_iff _ (algebraMap F (EllAdicAlgClosure l)).injective).1 h) ha

end FunctionFieldLFunctionRoots
end G
end PadicSections
