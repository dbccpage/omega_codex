import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.Idempotent

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

variable {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]

theorem aeval_mem_integralGaussSubring (O : ValuationSubring k₁) (z t : L) (htS : t ∈ integralGaussSubring O z t)
    (P : Polynomial k₁) (hP : ∀ n, P.coeff n ∈ O) : Polynomial.aeval t P ∈ integralGaussSubring O z t := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (integralGaussSubring O z t).sum_mem fun n _ => ?_
  rw [Algebra.smul_def]
  exact (integralGaussSubring O z t).mul_mem (GrdNineCIdD_cS O z t ⟨_, hP n⟩) ((integralGaussSubring O z t).pow_mem htS n)

theorem GrdNineCCutA_indep {d M : ℕ} (z : L) (hz : z ≠ 0) (e : Fin d → L)
    (hind : ∀ P : Fin d → Polynomial k₁, ∑ j, Polynomial.aeval z (P j) * e j = 0 → ∀ j, P j = 0) :
    LinearIndependent k₁ (fun jm : Fin d × Fin M => e jm.1 * z⁻¹ ^ ((jm.2 : ℕ) + 1)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg jm
  let Q : Fin d → Polynomial k₁ := fun j =>
    ∑ m : Fin M, Polynomial.C (g (j, m)) * Polynomial.X ^ (M - 1 - (m : ℕ))
  have hQ : ∑ j, Polynomial.aeval z (Q j) * e j = 0 := by
    have e1 : ∑ j, Polynomial.aeval z (Q j) * e j =
        z ^ M * ∑ jm : Fin d × Fin M, g jm • (e jm.1 * z⁻¹ ^ ((jm.2 : ℕ) + 1)) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Finset.sum_mul,
        Finset.mul_sum, Algebra.smul_def]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hm : (m : ℕ) + 1 ≤ M := m.2
      have e2 : z ^ M = z ^ (M - 1 - (m : ℕ)) * z ^ ((m : ℕ) + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [e2, inv_pow]
      field_simp
    rw [e1, hg, mul_zero]
  have h0 := hind Q hQ jm.1
  have hc := congrArg (fun P => Polynomial.coeff P (M - 1 - (jm.2 : ℕ))) h0
  simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single jm.2] at hc
  · simpa using hc
  · intro m _ hm
    rw [if_neg]
    intro h
    apply hm
    have h1 : (m : ℕ) < M := m.2
    have h2 : (jm.2 : ℕ) < M := jm.2.2
    exact Fin.ext (by omega)
  · intro h; exact absurd (Finset.mem_univ _) h

end G
end PadicSections
