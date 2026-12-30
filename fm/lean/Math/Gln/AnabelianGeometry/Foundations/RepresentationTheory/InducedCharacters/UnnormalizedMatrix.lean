import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.InducedCharacters.ExtensionByZero

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix

section
variable {G : Type} [Group G] [Fintype G] (H : Subgroup G)
  [DecidablePred (· ∈ H)] {n : Type} [Fintype n] [DecidableEq n] (ρ : H →* Matrix n n ℂ)

noncomputable def UnnormalizedInducedMatrix (g : G) : Matrix (G × n) (G × n) ℂ :=
  fun p q => SubgroupRepExtendByZero H ρ (p.1⁻¹ * g * q.1) p.2 q.2

theorem unnormalizedInducedMatrix_mul (g g' : G) :
    UnnormalizedInducedMatrix H ρ g * UnnormalizedInducedMatrix H ρ g' = (Nat.card H : ℂ) • UnnormalizedInducedMatrix H ρ (g * g') := by
  ext ⟨x, k⟩ ⟨y, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [UnnormalizedInducedMatrix, Matrix.smul_apply]
  have hz : ∀ z : G, ∑ m, SubgroupRepExtendByZero H ρ (x⁻¹ * g * z) k m * SubgroupRepExtendByZero H ρ (z⁻¹ * g' * y) m l =
      (SubgroupRepExtendByZero H ρ (x⁻¹ * g * z) *
        SubgroupRepExtendByZero H ρ ((x⁻¹ * g * z)⁻¹ * (x⁻¹ * (g * g') * y))) k l := by
    intro z
    have e : z⁻¹ * g' * y = (x⁻¹ * g * z)⁻¹ * (x⁻¹ * (g * g') * y) := by group
    rw [e, Matrix.mul_apply]
  simp_rw [hz]
  rw [← Matrix.sum_apply]
  have hs := Equiv.sum_comp (Equiv.mulLeft (x⁻¹ * g))
    (fun u => SubgroupRepExtendByZero H ρ u * SubgroupRepExtendByZero H ρ (u⁻¹ * (x⁻¹ * (g * g') * y)))
  simp only [Equiv.coe_mulLeft] at hs
  rw [hs, sum_subgroupRepExtendByZero_mul, Matrix.smul_apply]

end

end GreenBrauerCharacters
end G
end PadicSections
