import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.Separation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransferTensorProducts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem multiset_tensor_comm₂ (a b : Multiset ℂ) : ten a b = ten b a := by
  unfold ten
  rw [Multiset.bind_map_comm]
  apply Multiset.bind_congr
  intro w _
  apply Multiset.map_congr rfl
  intro z _
  ring

theorem tensorSystem_comm₂ {k : Type} [Field k] [NumberField k] (a b : Sys k) : tn a b = tn b a := by
  funext v; exact multiset_tensor_comm₂ _ _

theorem sz_of_aut (ha1 : St_a1) {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (c : Sys k) (hc : Aut S c) : ∃ n, HasNonzeroEntriesOfCard S n c := by
  obtain ⟨m, hm, hev⟩ := hc
  obtain ⟨n, _, hn⟩ := ha1 k S m hm
  exact ⟨n, fun v hv => by rw [← hev v hv]; exact hn v hv⟩

theorem main : RecurrencesAndSeparation.PlacesOverLevelProperties → RecurrencesAndSeparation.St_sep → St_a1 → St_aT → InductionsOfSumsAreSums → St_7a → St_7b := by
  intro hov hsep ha1 haT haI h7a F K _ _ _ _ _ N S c d hT hS hc hd
  obtain ⟨n, hn⟩ := sz_of_aut ha1 S c hc
  obtain ⟨n', hn'⟩ := sz_of_aut ha1 S d hd
  obtain ⟨S₀, hS₀⟩ := hov.1 F N hS.1 (hov.2.1 F K N hS.2.1)
  have hSt : StAt S₀ S := hT.2.1 N S₀ S hS₀ hS
  have hOv : Over S₀ S := hov.2.2.1 F K N S₀ S hS₀ hS
  rw [tensorSystem_comm₂]
  refine hsep F K N S d c n' n hT hS hn' hn (fun e he => ?_)
  have h1 : Aut S (tw d e) := (haT K S e he).2.1 d hd
  have h2 := haI F K S₀ S _ hSt hOv h1
  have h3 := h7a F K N S₀ S c _ hT hS₀ hS hc h2
  rw [tensorSystem_comm₂]
  exact h3

end GeneralLinearForms.Proofs₂.TransferTensorProducts
