import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.FixedGenerators

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ} {Nb Om : ℕ → Type} [∀ i, Field (Nb i)] [∀ i, Field (Om i)]
  [∀ i, Algebra (Nb i) (Om i)]

theorem germExtensionGeneratorsOfLe_holds : GermExtensionGeneratorsOfLe (U := U) (Nb := Nb) (Om := Om) := by
  intro M dg d R ys R0 F0 hle hH
  obtain ⟨hG, hinv, ⟨C, hyC⟩, hys, hR, hF1, hF2⟩ := hH
  obtain ⟨hd, i0, hc0, hiso⟩ := exists_eventually_galoisGroup_mulEquiv hG
  haveI : Finite (M i0 ≃ₐ[Nb i0] M i0) := Nat.finite_of_card_ne_zero (by omega)
  have hφ := eventually_galoisGroupComparisonMap_mul (M := M) i0 hiso
  letI := GermMulSemiringAction (GaloisGroupComparisonMap i0) R0 hR hinv hφ
  have hP := germ_action_fixedField i0 R0 F0 hR hinv hφ (hG.mono fun i h => ⟨h.1, h.2.1⟩) hiso hF1 hF2
  let G0 := M i0 ≃ₐ[Nb i0] M i0
  let FP := FixedPoints.subfield G0 R0
  have le_preimage_slice_box : Subfield.closure ((F0 : Set (UP U Om)) ∪ Set.range fun t => mk U (fun i => (ys i t : Om i))) ≤ R0 := by
    rw [Subfield.closure_le]
    refine Set.union_subset (fun x hx => hle hx) ?_
    rintro x ⟨t, rfl⟩
    exact generator_mem_of_eq_boundedDegreeGerms R0 hR ys hyC t
  refine le_antisymm le_preimage_slice_box ?_
  let E := Subfield.closure ((F0 : Set (UP U Om)) ∪ Set.range fun t => mk U (fun i => (ys i t : Om i)))
  let K' : IntermediateField FP R0 := (E.comap R0.subtype).toIntermediateField (fun y => by
    show ((y : R0) : UP U Om) ∈ E
    exact Subfield.subset_closure (Or.inl ((hP y).1 y.2)))
  have hfix : IntermediateField.fixingSubgroup K' = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    obtain ⟨g, rfl⟩ := FixedPoints.toAlgAut_surjective G0 R0 σ
    have hg1 : g = 1 := by
      refine eq_one_of_fixes_generator_germs i0 R0 hR hinv hφ ys hyC hys hiso g (fun t => ?_)
      have := hσ ⟨_, generator_mem_of_eq_boundedDegreeGerms R0 hR ys hyC t⟩
        (Subfield.subset_closure (Or.inr ⟨t, rfl⟩))
      exact this
    rw [hg1, map_one]
    exact Subgroup.one_mem _
  have htop : K' = ⊤ := by
    rw [← IsGalois.fixedField_fixingSubgroup K', hfix, IntermediateField.fixedField_bot]
  intro x hx
  have : (⟨x, hx⟩ : R0) ∈ K' := htop ▸ IntermediateField.mem_top
  exact this

end UltralimitFunctionField
end G
end PadicSections
