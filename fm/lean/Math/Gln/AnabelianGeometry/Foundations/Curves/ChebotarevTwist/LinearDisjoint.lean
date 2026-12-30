import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.MinpolyDegree

namespace PadicSections
namespace G
namespace ConstantLinearDisjoint

open IntermediateField

variable {c E₁ Ω : Type} [Field c] [Field E₁] [Algebra c E₁] [Field Ω] [Algebra c Ω]
  [Algebra E₁ Ω] [IsScalarTower c E₁ Ω] [IsAlgClosed Ω]

theorem linearDisjoint_adjoin_simple (hcl : ∀ x : E₁, IsAlgebraic c x → x ∈ Set.range (algebraMap c E₁))
    {θ : Ω} (hθ : IsIntegral c θ) : c⟮θ⟯.LinearDisjoint E₁ := by
  have hdeg := ConstantMinpolyDegree.deg_eq (K := E₁) hcl hθ
  apply LinearDisjoint.of_basis_left (adjoin.powerBasis hθ).basis
  have h1 : (c⟮θ⟯.val ∘ (adjoin.powerBasis hθ).basis) =
      fun i : Fin (adjoin.powerBasis hθ).dim => θ ^ (i : ℕ) := by
    funext i
    simp [PowerBasis.coe_basis, adjoin.powerBasis_gen]
  rw [h1]
  have h2 := linearIndependent_pow (K := E₁) θ
  have h3 : (adjoin.powerBasis hθ).dim = (minpoly E₁ θ).natDegree := by
    rw [adjoin.powerBasis_dim, hdeg]
  rw [h3]
  exact h2

theorem linearDisjoint_of_isAlgebraic [Finite c] (hcl : ∀ x : E₁, IsAlgebraic c x → x ∈ Set.range (algebraMap c E₁))
    (A : IntermediateField c Ω) [Algebra.IsAlgebraic c A] : A.LinearDisjoint E₁ := by
  rw [IntermediateField.linearDisjoint_iff]
  have : Algebra.IsIntegral c A.toSubalgebra := inferInstanceAs (Algebra.IsIntegral c A)
  apply Subalgebra.LinearDisjoint.of_linearDisjoint_finite_left
  intro A' _ hfin
  have hfield : IsField A' := isField_of_isIntegral_of_isField' (Field.toIsField c)
  let F' := A'.toIntermediateField' hfield
  have : FiniteDimensional c F' := hfin
  obtain ⟨α, hα⟩ := Field.exists_primitive_element c F'
  have hF : (c⟮α⟯).map F'.val = F' := by
    rw [hα]
    ext x
    simp only [mem_map]
    exact ⟨fun ⟨y, _, h⟩ => h ▸ y.2, fun h => ⟨⟨x, h⟩, trivial, rfl⟩⟩
  rw [adjoin_map, Set.image_singleton] at hF
  have hαi : IsIntegral c (F'.val α) :=
    (Algebra.IsIntegral.isIntegral α).map F'.val
  have h := linearDisjoint_adjoin_simple hcl hαi
  rw [hF] at h
  exact h

end ConstantLinearDisjoint
end G
end PadicSections
