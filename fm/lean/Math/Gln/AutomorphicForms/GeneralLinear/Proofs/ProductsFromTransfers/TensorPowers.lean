import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.Separation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransferTensorPowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem tensor_map_pow (a b : Multiset ℂ) (f : ℕ) : (ten a b).map (· ^ f) = ten (a.map (· ^ f)) (b.map (· ^ f)) := by
  unfold ten
  rw [Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr ?_
  intro z _
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro y _
  simp only [Function.comp, mul_pow]

theorem restrict_tensorSystem {F : Type} (K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (A B : Sys F) :
    res K (tn A B) = tn (res K A) (res K B) := by
  funext w
  exact tensor_map_pow _ _ _

theorem sz_aut (h1 : St_a1) {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (c : Sys k) (hc : Aut S c) :
    ∃ n, HasNonzeroEntriesOfCard S n c := by
  obtain ⟨m, hm, he⟩ := hc
  obtain ⟨n, -, hn⟩ := h1 k S m hm
  exact ⟨n, fun v hv => by rw [← he v hv]; exact hn v hv⟩

theorem main : RecurrencesAndSeparation.PlacesOverLevelProperties → RecurrencesAndSeparation.St_sep → St_a1 → St_aT → InductionsOfSumsAreSums → ProductsOfSumsAreSums → LiftsOfSumsAreSums → St_7a := by
  intro hov hsep h1 hT hI hP hR F K _ _ _ _ _ N S₀ S c D₀ hTri h0 hS hc hD
  have hOv : Over S₀ S := hov.2.2.1 F K N S₀ S h0 hS
  have hSt : StAt S₀ S := hTri.2.1 N S₀ S h0 hS
  have hPr : ProductsExactOff S₀ := hTri.1 N S₀ h0
  obtain ⟨n, hn⟩ := sz_aut h1 S c hc
  obtain ⟨n', hn'⟩ := sz_aut h1 S₀ D₀ hD
  have hn2 : HasNonzeroEntriesOfCard S n' (res K D₀) := by
    intro w hw
    have hv : w.under (𝓞 F) ∉ S₀ := fun h => hw ((hOv w).2 h)
    obtain ⟨h1, h2⟩ := hn' _ hv
    refine ⟨by unfold res; rw [Multiset.card_map, h1], fun h => ?_⟩
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h
    exact h2 ((eq_zero_of_pow_eq_zero hz0) ▸ hz)
  refine hsep F K N S c (res K D₀) n n' hTri hS hn hn2 ?_
  intro e he
  have a1 : Aut S (SatakeSystemBackground.tw c e) := (hT K S e he).2.1 c hc
  have a2 : Aut S₀ (ind K (SatakeSystemBackground.tw c e)) := hI F K S₀ S _ hSt hOv a1
  have a3 : Aut S₀ (tn (ind K (SatakeSystemBackground.tw c e)) D₀) := hP F S₀ _ _ hPr a2 hD
  have a4 := hR F K S₀ S _ hSt hOv a3
  rw [restrict_tensorSystem] at a4
  obtain ⟨m, hm, hev⟩ := a4
  exact ⟨m, hm, fun v hv _ => hev v hv⟩

end GeneralLinearForms.Proofs₂.TransferTensorPowers
