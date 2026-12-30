import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.TotallyRealElements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs

theorem totally_real_numbers_galois_pythagorean : HilbertianFields.TotallyRealNumbersGaloisPythagorean := by
  have : Algebra.IsAlgebraic ℚ RatAlgebraicClosure₄ := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨n, h⟩ := TotallyRealElements.normal_and_pythagorean_of_totallyReal HilbertianFields.TotallyRealNumbers fun a => TotallyRealElements.mem_adjoin_totallyReal_iff a
  have : Normal ℚ HilbertianFields.TotallyRealNumbers := n
  exact ⟨{}, h⟩

end HilbertianFields.HilbertianProofs
