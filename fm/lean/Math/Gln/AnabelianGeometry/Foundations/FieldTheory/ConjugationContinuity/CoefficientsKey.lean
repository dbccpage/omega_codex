import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.Roots

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

theorem ringEquiv_aeval_of_fixes_coeff {K M : Type} [Field K] [Field M] [Algebra K M] (P : K[X]) (z : M)
    (τ : M ≃+* M) (hτ : ∀ n, τ (algebraMap K M (P.coeff n)) = algebraMap K M (P.coeff n)) :
    τ (aeval z P) = aeval (τ z) P := by
  rw [aeval_def, aeval_def, eval₂_eq_sum_range, eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul, map_pow, hτ]

theorem exists_aeval_eq_of_mem_adjoin_simple₂ {F M : Type} [Field F] [Field M] [Algebra F M] {z x : M}
    (hz : IsAlgebraic F z) (hx : x ∈ F⟮z⟯) : ∃ P : F[X], aeval z P = x := by
  have : x ∈ (F⟮z⟯).toSubalgebra := hx
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hz, Algebra.adjoin_singleton_eq_range_aeval] at this
  obtain ⟨P, hP⟩ := this
  exact ⟨P, hP⟩

theorem fixes_coeff_of_fixes_coeff_support {K M : Type} [Field K] [Field M] [Algebra K M] (P : K[X]) (X : Finset M)
    (hX : ∀ n ∈ P.support, algebraMap K M (P.coeff n) ∈ X) (τ : M ≃+* M)
    (hτ : ∀ x ∈ X, τ x = x) (n : ℕ) :
    τ (algebraMap K M (P.coeff n)) = algebraMap K M (P.coeff n) := by
  by_cases hn : n ∈ P.support
  · exact hτ _ (hX n hn)
  · rw [Polynomial.notMem_support_iff.1 hn, map_zero, map_zero]

end G
end PadicSections
