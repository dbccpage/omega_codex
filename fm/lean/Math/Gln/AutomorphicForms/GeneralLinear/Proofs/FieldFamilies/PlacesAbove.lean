import Gln.AutomorphicForms.GeneralLinear.FieldFamilies.TowerLiftsInductions

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.FieldFamilyPlacesAbove
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.FieldsTogether GeneralLinearForms.FieldFamilies GeneralLinearForms.WeakTransferTowers

theorem main : ProductsFromTransfers.St_tr → LiftsInductionsSolubleGalois → St_abv := by
  intro htr hS C hC K _ _ hK
  refine hK (fun K _ _ => C ℚ ∧ FieldClass.Reach K ∧ StF ℚ K) ?_ ?_
  · intro k _ _ hk
    exact ⟨hC.2.1 ℚ k hk, hC.1 k hk, hC.2.2.2 ℚ k (hC.2.1 ℚ k hk) hk⟩
  · intro k L _ _ _ _ _ _ hs ⟨h0, h1, h2⟩
    obtain ⟨h3, h4⟩ := hS k L h1 hs
    exact ⟨h0, h3, htr ℚ k L h2 h4⟩

end GeneralLinearForms.Proofs₂.FieldFamilyPlacesAbove
