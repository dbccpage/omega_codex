import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_finite_galois_trivializing_continuous_character {L A : Type} [Field L] [Field A] [Algebra L A] (hA : IsAlgClosed A)
    (halg : Algebra.IsAlgebraic L A) {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (χ : (A ≃ₐ[L] A) →* Q) (hχ : Continuous χ) :
    ∃ M : IntermediateField L A, FiniteDimensional L M ∧ IsGalois L M ∧
      ∀ σ : A ≃ₐ[L] A, (∀ x ∈ M, σ x = x) → χ σ = 1 := by
  have : IsAlgClosure L A := ⟨hA, halg⟩
  have : Normal L A := IsAlgClosure.normal L A
  have hmem : (χ ⁻¹' {1} : Set (A ≃ₐ[L] A)) ∈ nhds (1 : A ≃ₐ[L] A) := by
    apply hχ.continuousAt.preimage_mem_nhds
    rw [map_one]
    exact (isOpen_discrete {(1 : Q)}).mem_nhds rfl
  obtain ⟨E, hEf, hE⟩ := (krullTopology_mem_nhds_one_iff L A _).1 hmem
  set Ls := separableClosure L A
  set Es := E ⊓ Ls
  have hEsE : Es ≤ E := inf_le_left
  have : FiniteDimensional L Es :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hEsE).toLinearMap
      (IntermediateField.inclusion_injective hEsE)
  set M := IntermediateField.normalClosure L Es A
  have hMLs : M ≤ Ls := (IntermediateField.normalClosure_le_iff_of_normal).2 inf_le_right
  have : Algebra.IsSeparable L M := (le_separableClosure_iff L A M).1 hMLs
  have : IsGalois L M := ⟨⟩
  refine ⟨M, inferInstance, inferInstance, fun σ hσ => ?_⟩
  obtain ⟨q, hq⟩ := ExpChar.exists L
  have : ExpChar Ls q := expChar_of_injective_algebraMap (algebraMap L Ls).injective q
  have : ExpChar A q := expChar_of_injective_algebraMap (algebraMap L A).injective q
  have hfix : σ ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    obtain ⟨j, a, ha⟩ := IsPurelyInseparable.pow_mem Ls q x
    have h1 : x ^ q ^ j ∈ Es := by
      refine ⟨pow_mem hx _, ?_⟩
      rw [← ha]; exact a.2
    have h2 : σ (x ^ q ^ j) = x ^ q ^ j :=
      hσ _ (IntermediateField.le_normalClosure Es h1)
    apply (iterateFrobenius A q j).injective
    simp only [iterateFrobenius_def, ← map_pow, h2]
  exact hE hfix

end G
end PadicSections

end
