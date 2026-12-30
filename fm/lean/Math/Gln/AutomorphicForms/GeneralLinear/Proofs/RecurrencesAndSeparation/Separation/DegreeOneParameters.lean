import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.Separation

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DegreeOnePlaceParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces GeneralLinearForms.RecurrencesAndSeparation

theorem card_multisetTensor₂ (A B : Multiset ℂ) : (ten A B).card = A.card * B.card := by
  simp [ten, Multiset.card_bind, Function.comp_def]

theorem evalTerms_mono {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)} {B Y : Multiset (ShiftedCuspidalTerm S)} (h : B ≤ Y) (v : Pl k) :
    evO B v ≤ evO Y v := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp only [evO, ev, Multiset.map_add, Multiset.add_bind]
  exact Multiset.le_add_right _ _

theorem main : EisensteinSums.MultisetUltrafilterLimit → RecurrencesAndSeparation.MultisetEqOfEscapingBounds → RecurrencesAndSeparation.St_e4b → RecurrencesAndSeparation.St_e5c := by
  intro hul h4 h4b F K _ _ _ _ _ N S c D n n' r κ V Y B 𝒰 hov hc hD hfre hY hr hU hlim hcard v hv hpn hV
  obtain ⟨O, hfin, hO⟩ := h4b F K N S c D n n' κ V hov hc hD hfre v hv hpn hV
  have hev := ((hul _ 𝒰 Y r hr).2 B hlim).1
  have hinf : {j | B ≤ Y j}.Infinite := by
    intro hf
    have h1 : {j | B ≤ Y j}ᶜ ∈ (𝒰 : Filter ℕ) := hU hf.compl_mem_cofinite
    have h2 := Filter.inter_mem hev h1
    have h3 : ({j | B ≤ Y j} ∩ {j | B ≤ Y j}ᶜ : Set ℕ) = ∅ := Set.inter_compl_self _
    rw [h3] at h2
    exact 𝒰.neBot.ne (Filter.empty_mem_iff_bot.mp h2)
  refine h4 _ _ O {j | B ≤ Y j} hinf (fun j hj => ?_) ?_ hfin
  · rw [← hO j, ← hY j v hv hpn]
    exact evalTerms_mono hj v
  · rw [hcard v hv, card_multisetTensor₂, (hc v hv).1, (hD v hv).1]

end GeneralLinearForms.Proofs₂.DegreeOnePlaceParameters
