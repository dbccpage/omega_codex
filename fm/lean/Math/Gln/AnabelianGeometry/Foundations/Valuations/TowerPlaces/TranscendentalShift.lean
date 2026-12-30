import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem linearIndependent_pow_of_transcendental₇ {k L : Type} [Field k] [Field L] [Algebra k L] {x : L}
    (hx : Transcendental k x) : LinearIndependent k (fun i : ℕ => x ^ i) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  set P : k[X] := ∑ j ∈ s, C (g j) * X ^ j
  have hP : Polynomial.aeval x P = 0 := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]
  have hP0 : P = 0 := by
    by_contra h
    exact hx ⟨P, h, hP⟩
  have hc := congrArg (fun q : k[X] => q.coeff i) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (fun h => absurd hi h)] at hc
  simpa using hc

theorem eval_sub_const_ne_zero_of_transcendental {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F]
    (hB : IsBaseChangeFunctionField k L A F) {x : L} (hx : Transcendental k x) (a : A) (p : A[X]) (hp : p ≠ 0) :
    p.eval₂ (algebraMap A F) (algebraMap L F x - algebraMap A F a) ≠ 0 := by
  have hlin : LinearIndependent A (fun i : ℕ => algebraMap L F (x ^ i)) :=
    hB.2.2.2.2.2.1 ℕ (fun i => x ^ i) (linearIndependent_pow_of_transcendental₇ hx)
  set q : A[X] := p.comp (X - C a)
  have hq0 : q ≠ 0 := by
    intro h
    have := congrArg (fun r : A[X] => r.comp (X + C a)) h
    simp only [q, Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, add_sub_cancel_right, Polynomial.comp_X, Polynomial.zero_comp] at this
    exact hp this
  have he : p.eval₂ (algebraMap A F) (algebraMap L F x - algebraMap A F a) =
      q.eval₂ (algebraMap A F) (algebraMap L F x) := by
    simp [q, Polynomial.eval₂_comp]
  rw [he]
  intro h0
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h0
  have h1 : ∑ i ∈ q.support, q.coeff i • algebraMap L F (x ^ i) = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_pow]
  have h2 := linearIndependent_iff'.1 hlin q.support q.coeff h1
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 hq0
  exact Polynomial.mem_support_iff.1 hi (h2 i hi)

end G
end PadicSections
