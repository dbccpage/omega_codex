import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.FiniteFibres
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricSumsUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem main : SatakeUniqueness.IsobaricMembersHaveSystems → SatakeUniqueness.SatakeParametersUnique₂ → IsobaricSumAsSumOfTerms := by
  intro hw hU k _ _ S γ Y hY
  obtain ⟨w, hwp⟩ := hw k S Y γ hY
  let w' : Fin Y.r → Sys k := fun j v => if v ∈ S then 0 else w j v
  refine ⟨(Finset.univ : Finset (Fin Y.r)).val.map fun j => (-Y.x j, w' j), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    refine ⟨⟨Y.f j, fun v hv => ?_⟩, fun v hv => ?_⟩
    · simpa [w', hv] using hwp j v hv
    · simp [w', hv]
  · intro v hv
    obtain ⟨b, hb, hg⟩ := hY v hv
    have hbw : ∀ j, b j = w j v := fun j => hU k (Y.f j) v _ _ (hb j) (hwp j v hv)
    rw [hg, ev, Multiset.bind_map, Multiset.bind, Multiset.join, Finset.sum]
    simp [w', hv, hbw]
  · intro hu x hx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    simp [hu j]

end GeneralLinearForms.Proofs₂.IsobaricSumsUniqueness
