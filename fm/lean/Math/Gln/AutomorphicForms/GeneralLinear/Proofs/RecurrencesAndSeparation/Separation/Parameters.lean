import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.Separation

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces GeneralLinearForms.RecurrencesAndSeparation

theorem main : EisensteinSums.MultisetUltrafilterLimit → St_pt → St_fs → UnitaryHeckeCharacterPowers → St_e0 → St_e5a → SeparationFromLiftIdentity → St_e5c → SeparationAtDegreeOnePlaces := by
  intro hul hpt hfs hhk he0 h5a h5b h5c F K M _ _ _ _ _ _ _ _ _ o N N₁ S S₀ S₁ SM c D n n' Dl u₀ hStg hPr hSt hStg' hc hD hAu hL hfin hu₀ hPn W
  let V : Finset (Pl K) := (insert (u₀.under (𝓞 F)) (W.image fun w => w.under (𝓞 F))).biUnion fun P => (hfs F K P).1.toFinset
  have hV : ∀ w : Pl K, w ∈ V ↔ w.under (𝓞 F) = u₀.under (𝓞 F) ∨ ∃ v ∈ W, v.under (𝓞 F) = w.under (𝓞 F) := fun w => by
    simp only [V, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨P, h | ⟨v, hv, h⟩, hw⟩
      · exact Or.inl (hw.trans h)
      · exact Or.inr ⟨v, hv, h.trans hw.symm⟩
    · rintro (h | ⟨v, hv, h⟩)
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, h.symm⟩
  obtain ⟨κ, hFre, hKp⟩ := hhk K V (fun w => w.asIdeal.inertiaDeg (𝓞 F)) (fun w _ => ((hpt F K).2.1 w).2)
  obtain ⟨Y, hY, hYc⟩ := he0 F K N S c D n n' κ hStg.1 hc hD hKp (fun j => hAu _ (hKp S j))
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
  obtain ⟨⟨B, hB, -⟩, -⟩ := hul _ (hyperfilter ℕ) Y _ hYc
  have hg : ∀ g : K →ₐ[F] M, gU g u₀ ∈ V := fun g => by
    rw [hV]
    left
    letI := g.toRingHom.toAlgebra
    haveI : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
    exact ((hpt F K).2.2.2 M u₀).1
  obtain ⟨hA, hp⟩ := h5a F K M o N N₁ S S₀ S₁ SM c D κ Y Dl B (hyperfilter ℕ) u₀ V hStg hPr hSt hStg' hKp hFre hg hu₀ hPn hY hL hfin hU hB
  have hcard := h5b F K M o N N₁ S S₀ S₁ SM c D n n' Dl B u₀ hStg hc hD hL hu₀ hPn hp
  refine ⟨B, hA, fun v hvW hvS hvP => ?_⟩
  exact h5c F K N S c D n n' _ κ V Y B (hyperfilter ℕ) hStg.1 hc hD hFre hY hYc hU hB hcard v hvS hvP
    (fun w hw => (hV w).2 (Or.inr ⟨v, hvW, hw.symm⟩))

end GeneralLinearForms.Proofs₂.SeparationParameters
