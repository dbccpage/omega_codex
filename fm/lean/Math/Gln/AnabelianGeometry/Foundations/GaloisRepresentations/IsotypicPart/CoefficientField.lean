import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_finite_padic_extension_containing_characters (l : ℕ) [Fact l.Prime] {F : Type} [Finite F]
    (ψ χ : F → AlgebraicClosure ℚ) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
      (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E),
      ∀ x, ι (ψ x) ∈ Set.range (algebraMap E (AlgebraicClosure E)) ∧
        ι (χ x) ∈ Set.range (algebraMap E (AlgebraicClosure E)) := by
  let K := AlgebraicClosure ℚ_[l]
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let ι₀ : AlgebraicClosure ℚ →ₐ[ℚ] K := IsAlgClosed.lift
  let S : Set K := ι₀ '' (Set.range ψ ∪ Set.range χ)
  have : Finite S := ((Set.finite_range ψ).union (Set.finite_range χ)).image _ |>.to_subtype
  let E := IntermediateField.adjoin ℚ_[l] S
  have : FiniteDimensional ℚ_[l] E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := ℚ_[l]) E
  have : FaithfulSMul E (AlgebraicClosure E) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap E _).injective
  have : Module.IsTorsionFree E (AlgebraicClosure E) := FaithfulSMul.to_isTorsionFree _ _
  let j : K →ₐ[E] AlgebraicClosure E := IsAlgClosed.lift
  refine ⟨E, inferInstance, inferInstance, inferInstance, j.toRingHom.comp ι₀.toRingHom, ?_⟩
  have key : ∀ y ∈ S, j y ∈ Set.range (algebraMap E (AlgebraicClosure E)) := by
    intro y hy
    refine ⟨⟨y, IntermediateField.subset_adjoin _ _ hy⟩, ?_⟩
    rw [← j.commutes]; rfl
  intro x
  exact ⟨key _ ⟨ψ x, Or.inl ⟨x, rfl⟩, rfl⟩, key _ ⟨χ x, Or.inr ⟨x, rfl⟩, rfl⟩⟩

end G
end PadicSections
