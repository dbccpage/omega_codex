import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.RiemannHypothesisAscent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionOfSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.LargePlaceSets GeneralLinearForms.ProductsFromTransfers

theorem main : AutomorphicSumClosureProperties → InductionsOfSumsAreSums → InductionHasNoShift → CuspidalInductionHasNoShift := by
  intro h0 hI hu k K _ _ _ _ _ S S' c hst hov hc
  obtain ⟨M, hM, hev⟩ := hI k K S S' c hst hov ((h0 K S').2.2.1 c hc)
  have hz := hu k K S S' c M hst hov hc hM hev
  refine ⟨M.map (·.2), ?_, ?_⟩
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hb
    exact (hM x hx).1
  · intro v hv
    rw [← hev v hv, ev, Multiset.bind_map]
    refine Multiset.bind_congr ?_
    intro x hx
    simp [hz x hx]

end GeneralLinearForms.Proofs₂.InductionOfSums
