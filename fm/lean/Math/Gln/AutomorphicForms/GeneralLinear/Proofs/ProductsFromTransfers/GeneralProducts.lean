import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransferGeneralProducts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem main : NumberFieldPlaces.St_q1 → St_a0 → AutomorphicSumClosureProperties → St_7b → St_8 → St_gen := by
  intro hq h0 hr h7 h8 F K _ _ _ _ _ hT hm N S hO f g a b ha hb
  have hA : Aut S a := (hr K S).2.2.1 a ⟨f, ha⟩
  have hB : Aut S b := (hr K S).2.2.1 b ⟨g, hb⟩
  obtain ⟨B, hBs, hBe⟩ := h7 F K N S a b hT hO hA hB
  refine (h0 K S (tn a b)).1 ⟨B, hBs, fun v hv => ?_⟩
  have h2 : 2 ≤ Ideal.absNorm v.asIdeal := by
    have := (hq K).1 v
    unfold q at this
    exact_mod_cast this
  obtain ⟨F', _, _, K', _, _, _, _, _, _, hS, hT', h1, h2'⟩ := hm (Ideal.absNorm v.asIdeal - 1) (by omega)
  exact h8 F K F' K' _ N S v a b B hS hT.1 hT' h1 h2' hO hv (by omega) hA hB hBs hBe

end GeneralLinearForms.Proofs₂.TransferGeneralProducts
