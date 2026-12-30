import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Separation.TermEvaluation
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.RecurrencesAndSeparation

theorem main : ProductsFromTransfers.St_aT → ProductsFromTransfers.St_a1 → PlacesOverLevelProperties → St_pt → InfinitelyManyPrimeNormPlaces → St_fs → St_e0 := by
  intro haT ha1 hov hpt hpm hfs F K _ _ _ _ _ N S c D n n' κ hN hc hD hκ hA
  choose m hm hev using hA
  have hs : ∀ j x, x ∈ m j → IsSum satakeSystemTheory S {x} := fun j x hx y hy => by
    rw [Multiset.mem_singleton.1 hy]; exact hm j x hx
  have hT := fun j => haT K S (κ ^ j) (hκ S j)
  choose T hTT using fun j => (hT j).2.2
  have hres : ∀ (b : Sys F) (v : Pl K), HasResidueDegreeOne F v → res K b v = b (v.under (𝓞 F)) := by
    intro b v hp
    rw [res, show v.asIdeal.inertiaDeg (𝓞 F) = 1 from hp]
    simp
  refine ⟨fun j => ((m j).attach.map fun x => (⟨x.1, hs j x.1 x.2⟩ : ShiftedCuspidalTerm S)).map (T j).symm, ?_, ?_⟩
  · intro j v hv hp
    rw [evalTerms_map_symm _ (T j) (κ ^ j) (fun x => ⟨(hTT j x).1, (hTT j x).2.1⟩) v hv ((hT j).1 v hv), evalTerms_attach,
      hev j v hv hp, ProductsFromTransfers.tn, tensor_map_div_left, Pi.pow_apply, hres _ v hp]
  · intro j
    rw [Multiset.card_map, Multiset.card_map, Multiset.card_attach]
    obtain ⟨r, hr1, hr2⟩ := ha1 K S (m j) (hm j)
    obtain ⟨v, hv1, hv2⟩ := (hpm K).exists_notMem_finset S
    have hp : HasResidueDegreeOne F v := (hpt F K).2.2.1 v hv1
    obtain ⟨SF, hSF⟩ := hov.1 F N hN.1 (hov.2.1 F K N hN.2.1)
    have hO : Over SF S := hov.2.2.1 F K N SF S hSF hN
    have hP : v.under (𝓞 F) ∉ SF := fun h => hv2 ((hO v).2 h)
    have h1 := (hr2 v hv2).1
    rw [hev j v hv2 hp, ProductsFromTransfers.tn, card_tensor₃, hres _ v hp, (hD v hv2).1] at h1
    have h2 := card_ind_le (F := F) (tw c (κ ^ j)) (v.under (𝓞 F)) n (hfs F K _).1 (hfs F K _).2 (by
      intro w hw
      have hwS : w ∉ S := fun h => hP (hw ▸ (hO w).1 h)
      rw [SatakeSystemBackground.tw, Multiset.card_map, (hc w hwS).1])
    calc (m j).card ≤ r := hr1
      _ = _ := h1.symm
      _ ≤ _ := Nat.mul_le_mul_right _ h2

end GeneralLinearForms.Proofs₂.SeparationFirstPart
