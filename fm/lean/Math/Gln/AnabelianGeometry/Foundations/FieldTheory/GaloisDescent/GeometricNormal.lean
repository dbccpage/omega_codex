import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.CommutingStatements

namespace PadicSections
namespace G

theorem geometricPartConjInvariant_holds : GeometricPartConjInvariant := by
  intro ka K _ _ _ _ l S g h hg x hx
  obtain ⟨n, hn, hxn⟩ := hx
  have hx' : x ^ (Nat.card ka ^ n) = x := by
    apply Subtype.ext
    simpa using hxn
  have hy : ((h⁻¹ x : hcM ka K l S) : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K) := by
    refine ⟨n, hn, ?_⟩
    have e : (h⁻¹ x) ^ (Nat.card ka ^ n) = h⁻¹ x := by rw [← map_pow, hx']
    exact congrArg Subtype.val e
  have hgy := hg (h⁻¹ x) hy
  rw [pow_zero, pow_one] at hgy
  rw [pow_zero, pow_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hgy, AlgEquiv.aut_inv,
    AlgEquiv.apply_symm_apply]

end G
end PadicSections
