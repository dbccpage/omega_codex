import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.IntegralElements

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

def PolyPairCoeff (r s : K[X]) (k : ℕ × Fin 2) : K := if k.2 = 0 then r.coeff k.1 else s.coeff k.1

theorem aeval_add_aeval_mul_eq_sum_kloostermanMonomial (z y : Y) (r s : K[X]) (R : ℕ) (hr : r.natDegree < R) (hs : s.natDegree < R) :
    aeval z r + aeval z s * y = ∑ k ∈ Finset.range R ×ˢ (Finset.univ : Finset (Fin 2)),
      PolyPairCoeff r s k • KloostermanMonomial z y ((k.1 : ℤ), k.2) := by
  rw [aeval_eq_sum_range' hr, aeval_eq_sum_range' hs, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Fin.sum_univ_two]
  simp [PolyPairCoeff, KloostermanMonomial, smul_mul_assoc]

theorem shifted_mem_kloostermanExponentSet {N : ℕ} {m : ℤ} (k : ℕ × Fin 2)
    (h1 : -2 * (N : ℤ) + -(2 * m) ≤ MonomialOrderAtInfty ((k.1 : ℤ), k.2))
    (h2 : 2 * (N : ℤ) + -(2 * m) ≤ MonomialOrderAtZero ((k.1 : ℤ), k.2)) :
    ((k.1 : ℤ) - N, k.2) ∈ KloostermanExponentSet m := by
  obtain ⟨n, j⟩ := k
  unfold MonomialOrderAtInfty at h1
  unfold MonomialOrderAtZero at h2
  unfold KloostermanExponentSet
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
  fin_cases j
  · left; simp at h1 h2 ⊢; omega
  · right; simp at h1 h2 ⊢; omega

end G
end PadicSections
