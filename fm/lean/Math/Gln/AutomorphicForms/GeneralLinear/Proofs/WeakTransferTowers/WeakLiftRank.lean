import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.EulerProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeakLiftRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.WeakTransferTowers

theorem main : NumberFieldPlaces.St_q1 → St_rk := by
  intro hq F E _ _ _ _ _ f D hD
  have : Infinite (Pl E) := (hq E).2.1
  obtain ⟨w, a, h1, b, h2, h3⟩ := hD.exists
  have hc := congrArg Multiset.card h3
  rw [Multiset.card_map, h1.1, Multiset.card_sum] at hc
  rw [hc]
  exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map, (h2 i).1]

end GeneralLinearForms.Proofs₂.WeakLiftRank
