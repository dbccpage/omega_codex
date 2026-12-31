import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.Elimination.Reduction

namespace PadicSections
namespace G

theorem primeAvoidingNonzeroPolynomials_holds : PadicSections.G.PrimeAvoidingNonzeroPolynomials := by
  intro k K _ _ _ r J hJ
  let S : Submonoid (MvPolynomial (Fin r) K) :=
    Submonoid.map (MvPolynomial.map (algebraMap k K)) (nonZeroDivisors (MvPolynomial (Fin r) k))
  have hdis : Disjoint (J : Set (MvPolynomial (Fin r) K)) S := by
    rw [Set.disjoint_left]
    rintro x hxJ ⟨q, hq, rfl⟩
    exact hJ q (mem_nonZeroDivisors_iff_ne_zero.mp hq) hxJ
  obtain ⟨Q, hQ, hJQ, hQS⟩ := Ideal.exists_le_prime_disjoint J S hdis
  refine ⟨Q, hQ, hJQ, fun q hq hqQ => ?_⟩
  rw [Set.disjoint_left] at hQS
  exact hQS hqQ ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hq, rfl⟩

end G
end PadicSections
