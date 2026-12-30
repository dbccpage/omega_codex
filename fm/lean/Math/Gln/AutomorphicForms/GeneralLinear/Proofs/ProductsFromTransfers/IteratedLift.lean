import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IteratedLift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ProductsFromTransfers

theorem main : RecurrencesAndSeparation.St_pt → SystemLiftsInTowers := by
  intro hpt k K L _ _ _ _ _ _ _ _ _ _ a
  funext u
  obtain ⟨h1, h2⟩ := (hpt k K).2.2.2 L u
  unfold res
  rw [Multiset.map_map, h1, h2]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp, pow_mul]

end GeneralLinearForms.Proofs₂.IteratedLift
