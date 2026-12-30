import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationTermLift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces GeneralLinearForms.RecurrencesAndSeparation

theorem main : ProductsFromTransfers.AutomorphicSumClosureProperties → ProductsFromTransfers.LiftsOfSumsAreSums → ProductsFromTransfers.St_a1 → RecurrencesAndSeparation.InfinitelyManyPrimeNormPlaces → RecurrencesAndSeparation.FiniteFibresOfLift → RecurrencesAndSeparation.TermLiftsExist := by
  intro h0 hR h1 hpm hfb k K _ _ _ _ _ S T T' hST hSt hOv
  have hex : ∀ x : ShiftedCuspidalTerm S, ∃ m, IsSum satakeSystemTheory T' m ∧ ∀ w ∉ T', ev m w = res K (ev {x.1}) w := fun x =>
    hR k K T T' _ hSt hOv ((h0 k S).1 T _ hST ((h0 k S).2.2.2.2 _ x.2))
  choose m hm hev using hex
  have hs : ∀ x, ∀ b ∈ m x, IsSum satakeSystemTheory T' {b} := by
    intro x b hb y hy
    rw [Multiset.mem_singleton] at hy
    subst hy
    exact hm x y hb
  have hval : ∀ x, ((m x).pmap (fun b hb => (⟨b, hb⟩ : ShiftedCuspidalTerm T')) (hs x)).map Subtype.val = m x := by
    intro x
    rw [Multiset.map_pmap]
    simp [Multiset.pmap_eq_map]
  refine ⟨fun x => (m x).pmap (fun b hb => (⟨b, hb⟩ : ShiftedCuspidalTerm T')) (hs x), ?_, ?_, ?_⟩
  · intro x w hw
    show ev (((m x).pmap _ (hs x)).map Subtype.val) w = _
    rw [hval x]
    exact hev x w hw
  · intro y
    refine (hfb k K S T T' y.1 hST hSt hOv y.2).subset ?_
    intro x hx
    refine ⟨m x, hm x, hev x, ?_⟩
    rw [← hval x]
    exact Multiset.mem_map_of_mem _ hx
  · intro x hx
    have hm0 : m x = 0 := by
      rw [← hval x]
      simp only at hx
      rw [hx]; rfl
    obtain ⟨w, -, hw⟩ := (hpm K).exists_notMem_finset T'
    have hv : w.under (𝓞 k) ∉ S := fun h => hw ((hOv w).2 (hST h))
    obtain ⟨n, hn, hsz⟩ := h1 k S {x.1} x.2
    have h2 := hev x w hw
    rw [hm0] at h2
    have h3 : (res K (ev {x.1}) w).card = n := by
      unfold res
      rw [Multiset.card_map]
      exact (hsz _ hv).1
    rw [← h2] at h3
    simp [ev] at h3
    subst h3
    simp at hn

end GeneralLinearForms.Proofs₂.SeparationTermLift
