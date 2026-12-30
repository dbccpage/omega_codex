import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem exists_apply_algebraMap_eq_of_compatible {L A F T M : Type} [Field L] [Field A] [Field F] [Field T] [Field M]
    [Algebra A F] [Algebra L F] [Algebra L T] [Algebra F M]
    (hgen : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤) (io : T →+* M)
    (hio : ∀ a : L, io (algebraMap L T a) = algebraMap F M (algebraMap L F a))
    (si : A ≃+* A) (h : T ≃+* T) (τ : M ≃+* M)
    (hh : ∀ a : L, ∃ a' : L, h (algebraMap L T a) = algebraMap L T a')
    (hτ : ∀ y, τ (io y) = io (h y))
    (hsi : ∀ b : A, τ (algebraMap F M (algebraMap A F b)) = algebraMap F M (algebraMap A F (si b)))
    (f : F) : ∃ f' : F, τ (algebraMap F M f) = algebraMap F M f' := by
  let S : Subfield F := Subfield.comap (τ.toRingHom.comp (algebraMap F M))
    (algebraMap F M).fieldRange
  have hA : ∀ b : A, algebraMap A F b ∈ S := fun b => ⟨algebraMap A F (si b), (hsi b).symm⟩
  let S' : IntermediateField A F := S.toIntermediateField hA
  have hle : IntermediateField.adjoin A (Set.range (algebraMap L F)) ≤ S' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    obtain ⟨a', ha'⟩ := hh a
    refine ⟨algebraMap L F a', ?_⟩
    show algebraMap F M (algebraMap L F a') = τ (algebraMap F M (algebraMap L F a))
    rw [← hio, ← hio, hτ, ha']
  have hf : f ∈ S' := hle (hgen ▸ IntermediateField.mem_top)
  obtain ⟨f', hf'⟩ := hf
  exact ⟨f', hf'.symm⟩

theorem aut_keeps_function_field_holds : LiftPreservesFunctionField := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB _ _ _ _ S _ io hio si h τ hh hh' hτ hsi
  have hgen := hB.2.2.2.2.2.2
  refine ⟨exists_apply_algebraMap_eq_of_compatible hgen io hio si h τ hh hτ hsi, ?_⟩
  have hτ' : ∀ y, τ.symm (io y) = io (h.symm y) := by
    intro y
    rw [RingEquiv.symm_apply_eq, hτ, RingEquiv.apply_symm_apply]
  have hsi' : ∀ b : A, τ.symm (algebraMap F _ (algebraMap A F b)) =
      algebraMap F _ (algebraMap A F (si.symm b)) := by
    intro b
    rw [RingEquiv.symm_apply_eq, hsi, RingEquiv.apply_symm_apply]
  exact exists_apply_algebraMap_eq_of_compatible hgen io hio si.symm h.symm τ.symm hh' hτ' hsi'

end G
end PadicSections
