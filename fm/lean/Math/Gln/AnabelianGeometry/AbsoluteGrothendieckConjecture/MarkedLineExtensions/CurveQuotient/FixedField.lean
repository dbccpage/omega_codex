import Mathlib

namespace AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
noncomputable section
variable {k Mf : Type} [Field k] [Field Mf] [Algebra k Mf] (H : Subgroup (RingAut Mf))

def fixedIntermediateField₃ (hk : ∀ h ∈ H, ∀ s : k, h (algebraMap k Mf s) = algebraMap k Mf s) : IntermediateField k Mf :=
  { FixedPoints.subfield H Mf with algebraMap_mem' := fun s g => hk g.1 g.2 s }

variable {H} (hk : ∀ h ∈ H, ∀ s : k, h (algebraMap k Mf s) = algebraMap k Mf s)

theorem mem_fixedIntermediateField_iff₂ (z : Mf) : z ∈ fixedIntermediateField₃ H hk ↔ ∀ h ∈ H, h z = z :=
  ⟨fun hz h hh => hz ⟨h, hh⟩, fun hz g => hz g.1 g.2⟩

theorem finrank_fixedIntermediateField_eq_card [Finite H] : Module.finrank (fixedIntermediateField₃ H hk) Mf = Nat.card H := by
  have : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card H Mf

theorem finiteDimensional_fixedIntermediateField₂ [Finite H] : FiniteDimensional (fixedIntermediateField₃ H hk) Mf :=
  FiniteDimensional.of_finrank_pos (by rw [finrank_fixedIntermediateField_eq_card hk]; exact Nat.card_pos)

theorem isGalois_fixedIntermediateField [Finite H] : IsGalois (fixedIntermediateField₃ H hk) Mf := IsGalois.of_fixed_field Mf H

theorem exists_mem_eq_fixedIntermediateField_aut [Finite H] (δ : Mf ≃ₐ[fixedIntermediateField₃ H hk] Mf) : ∃ h ∈ H, ∀ z : Mf, h z = δ z := by
  obtain ⟨g, hg⟩ := FixedPoints.toAlgAut_surjective H Mf (δ : Mf ≃ₐ[FixedPoints.subfield H Mf] Mf)
  exact ⟨g.1, g.2, fun z => by rw [← hg]; rfl⟩

theorem mem_range_fixedIntermediateField_iff (z : Mf) : z ∈ Set.range (algebraMap (fixedIntermediateField₃ H hk) Mf) ↔ ∀ h ∈ H, h z = z := by
  rw [← mem_fixedIntermediateField_iff₂ hk]
  exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
