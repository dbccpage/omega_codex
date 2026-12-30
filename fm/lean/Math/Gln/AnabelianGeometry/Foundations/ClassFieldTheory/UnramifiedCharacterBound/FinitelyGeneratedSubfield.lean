import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.SeparableFixedElement

noncomputable section

namespace PadicSections
namespace G

open HE

theorem exists_finite_eq_subfield_closure {E : Type} [Field E] (kb : Subfield (HE.Cl E)) (T : Set (HE.Cl E))
    (hTf : T.Finite) (L L0 : Subfield (HE.Cl E))
    (hL0 : L0 = Subfield.closure (Set.range (algebraMap E (HE.Cl E)) ∪ (kb : Set (HE.Cl E)) ∪ T))
    (hLle : L ≤ L0) (hkbL : kb ≤ L) (hEL : ∀ a : E, algebraMap E (HE.Cl E) a ∈ L) :
    ∃ T' : Set (HE.Cl E), T'.Finite ∧
      L = Subfield.closure (Set.range (algebraMap E (HE.Cl E)) ∪ (kb : Set (HE.Cl E)) ∪ T') := by
  let k' : IntermediateField E (HE.Cl E) := IntermediateField.adjoin E (kb : Set (HE.Cl E))
  have hk'sub : ∀ y ∈ k', y ∈ L := by
    intro y hy
    have hle : (k'.toSubfield) ≤ L := by
      show (IntermediateField.adjoin E (kb : Set (HE.Cl E))).toSubfield ≤ L
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro z (⟨a, rfl⟩ | hz)
      · exact hEL a
      · exact hkbL hz
    exact hle hy
  have : Algebra.IsAlgebraic k' (HE.Cl E) := Algebra.IsAlgebraic.tower_top (K := E) k'
  let Lk : IntermediateField k' (HE.Cl E) :=
    L.toIntermediateField (fun y => hk'sub (y : HE.Cl E) y.2)
  let L0k : IntermediateField k' (HE.Cl E) := IntermediateField.adjoin k' T
  have : Finite T := hTf.to_subtype
  have hF0 : FiniteDimensional k' L0k :=
    IntermediateField.finiteDimensional_adjoin (fun y _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := k') y).isIntegral)
  have hle : Lk ≤ L0k := by
    intro y hy
    have hy0 : y ∈ L0 := hLle hy
    rw [hL0] at hy0
    have hcl : Subfield.closure (Set.range (algebraMap E (HE.Cl E)) ∪ (kb : Set (HE.Cl E)) ∪ T)
        ≤ L0k.toSubfield := by
      rw [Subfield.closure_le]
      rintro z ((⟨a, rfl⟩ | hz) | hz)
      · have : algebraMap E (HE.Cl E) a ∈ k' := k'.algebraMap_mem a
        exact L0k.algebraMap_mem ⟨_, this⟩
      · have : z ∈ k' := IntermediateField.subset_adjoin E _ hz
        exact L0k.algebraMap_mem ⟨z, this⟩
      · exact IntermediateField.subset_adjoin k' T hz
    exact hcl hy0
  have hFL : FiniteDimensional k' Lk :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  obtain ⟨t, ht⟩ := Lk.fg_of_fg_toSubalgebra
    (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.mp hFL))
  refine ⟨(t : Set (HE.Cl E)), t.finite_toSet, ?_⟩
  have hLk : L = Lk.toSubfield := rfl
  rw [hLk, ← ht, IntermediateField.adjoin_toSubfield]
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro z (⟨y, rfl⟩ | hz)
    · have hy : (y : HE.Cl E) ∈ Subfield.closure (Set.range (algebraMap E (HE.Cl E)) ∪ (kb : Set (HE.Cl E))) := by
        have := y.2
        rw [← IntermediateField.adjoin_toSubfield] at *
        exact this
      exact Subfield.closure_mono (Set.subset_union_left) hy
    · exact Subfield.subset_closure (Or.inr hz)
  · rw [Subfield.closure_le]
    rintro z ((⟨a, rfl⟩ | hz) | hz)
    · exact Subfield.subset_closure (Or.inl ⟨⟨_, k'.algebraMap_mem a⟩, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨⟨z, IntermediateField.subset_adjoin E _ hz⟩, rfl⟩)
    · exact Subfield.subset_closure (Or.inr hz)

end G
end PadicSections

end
