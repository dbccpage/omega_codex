import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem connects_mono : ST.connects_mono (p := p) := by
  intro C w 𝒦 𝒦' U U' hfd hfd' hle hc E₀ hE₀
  obtain ⟨E, hE, B, ρ, hρ, hcr, hpt⟩ := hc E₀ hE₀
  have hG : 𝒦'.fixingSubgroup ≤ 𝒦.fixingSubgroup := IntermediateField.fixingSubgroup_le hle
  refine ⟨E, hE, B, fun s => ρ (Subgroup.inclusion hG s),
    ⟨fun g h => by simp only [map_mul, hρ.mul], hρ.cont.comp (continuous_subtype_val.subtype_mk _),
      fun g => hρ.res _⟩, fun b => ?_, fun V hV => ?_⟩
  · obtain ⟨V, hV, hs⟩ := hcr b
    have hop : IsOpen (𝒦'.fixingSubgroup : Set (PadicHodge.Γ p)) := IntermediateField.fixingSubgroup_isOpen 𝒦'
    have hL := PadicHodge.local_admissibility_laws p
    have r := PadicHodge.local_properties_restrict_iso hL (ρ := V) (ρ' := V) hop hG (X := 1) (by simp)
    exact ⟨V, ⟨r.1 hV.1, fun γ =>
      ((r.2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ hV.1))).2 γ _).1 (hV.2 γ)⟩, fun s => hs _⟩
  · obtain ⟨b, hb⟩ := hpt V hV
    exact ⟨b, fun s => hb _⟩

end ArtinAllFieldsProofs.CrystallinePath
