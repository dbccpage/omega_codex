import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricSumsRestriction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem main : St_a0 → AutomorphicSumClosureProperties := by
  intro ha0 k _ _ S
  refine ⟨fun S' γ hSS h => ?_, fun γ γ' h h' => ?_, fun a h => ?_, fun γ γ' he h => ?_, fun m h => ⟨m, h, fun _ _ => rfl⟩⟩
  · obtain ⟨Y, hY⟩ := (ha0 k S γ).1 h
    exact (ha0 k S' γ).2 ⟨Y, fun v hv => hY v fun hc => hv (hSS hc)⟩
  · obtain ⟨m, hm, e⟩ := h
    obtain ⟨m', hm', e'⟩ := h'
    refine ⟨m + m', fun x hx => ?_, fun v hv => ?_⟩
    · rcases Multiset.mem_add.1 hx with hx | hx
      · exact hm x hx
      · exact hm' x hx
    · rw [Pi.add_apply, ← e v hv, ← e' v hv]
      exact Multiset.add_bind _ _ _
  · obtain ⟨f, hf⟩ := h
    refine ⟨{((0 : ℝ), fun v => if v ∈ S then 0 else a v)}, fun x hx => ?_, fun v hv => ?_⟩
    · rw [Multiset.mem_singleton.1 hx]
      refine ⟨⟨f, fun v hv => ?_⟩, fun v hv => ?_⟩
      · simpa [hv] using hf v hv
      · simp [hv]
    · simp [ev, hv]
  · obtain ⟨m, hm, e⟩ := h
    exact ⟨m, hm, fun v hv => (e v hv).trans (he v hv)⟩

end GeneralLinearForms.Proofs₂.IsobaricSumsRestriction
