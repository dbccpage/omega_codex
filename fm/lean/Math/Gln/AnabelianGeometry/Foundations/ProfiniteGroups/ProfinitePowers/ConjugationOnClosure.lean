import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusStabilizer.Statement

noncomputable section

namespace PadicSections
namespace G

theorem conjPowOnCyclicClosure_holds : ConjPowOnCyclicClosure := by
  intro G _ _ _ _ ph ta ta' k hrel hcl
  let S : Set G := {y | ph * y * ph⁻¹ = y ^ k}
  have hS : IsClosed S :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hz : (Subgroup.zpowers ta' : Set G) ⊆ S := by
    intro y hy
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    show ph * ta' ^ j * ph⁻¹ = (ta' ^ j) ^ k
    have e : ph * ta' ^ j * ph⁻¹ = (ph * ta' * ph⁻¹) ^ j := by
      simpa using (map_zpow (MulAut.conj ph) ta' j).symm
    rw [e, hrel, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  exact closure_minimal hz hS hcl

end G
end PadicSections

end
