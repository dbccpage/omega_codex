import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.PlacesOfCMField
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.Continuation
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_as
open DworkFamily.St ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k]

theorem mem_placesOver_ch_iff (w : (places k).V) (u : RamanujanSelberg.Pl k) :
    u ∈ AutomorphicRepresentationsGL.placesOver₃ k (ch w) ↔ u = w.1 ∨ u = conjOf w.1 := by
  rw [CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq]
  constructor
  · intro h
    rcases under_eq w.1 u h with e | e
    · exact Or.inl e
    · exact Or.inr (by rw [ArtinGaloisProofs.g1true.conjOf_eq]; exact e)
  · rintro (rfl | rfl)
    · rfl
    · show (conjOf w.1).under _ = _; rw [ArtinGaloisProofs.g1true.conjOf_eq, under_conj_place]; rfl

theorem plOv_ch_eq_pair_conjOf (w : (places k).V) : AutomorphicRepresentationsGL.placesOver₃ k (ch w) = {w.1, conjOf w.1} := by
  ext u; rw [mem_placesOver_ch_iff, Finset.mem_insert, Finset.mem_singleton]

theorem cls_split (w : (places k).V) (hv : CMBaseChange.Spl k (ch w) ∨ CMBaseChange.Ine k (ch w)) (hs : (places k).split w) :
    AutomorphicRepresentationsGL.placesOver₃ k (ch w) = {w.1, conjOf w.1} ∧ SymplecticTransfer.qv w.1 = SymplecticTransfer.qv (ch w) := by
  have hs' : w.1 ≠ conjOf w.1 := fun h => hs h.symm
  have hc : (AutomorphicRepresentationsGL.placesOver₃ k (ch w)).card = 2 := by rw [plOv_ch_eq_pair_conjOf, Finset.card_pair hs']
  refine ⟨plOv_ch_eq_pair_conjOf w, ?_⟩
  rcases hv with h | h
  · exact (h.2 ⟨w.1, (mem_placesOver_ch_iff w w.1).2 (Or.inl rfl)⟩).1
  · rw [h.1] at hc; exact absurd hc (by norm_num)

theorem cls_inert (w : (places k).V) (hv : CMBaseChange.Spl k (ch w) ∨ CMBaseChange.Ine k (ch w)) (hs : ¬ (places k).split w) :
    AutomorphicRepresentationsGL.placesOver₃ k (ch w) = {w.1} ∧ SymplecticTransfer.qv w.1 = SymplecticTransfer.qv (ch w) ^ 2 := by
  have he : conjOf w.1 = w.1 := not_not.1 hs
  have hp : AutomorphicRepresentationsGL.placesOver₃ k (ch w) = {w.1} := by rw [plOv_ch_eq_pair_conjOf, he, Finset.pair_eq_singleton]
  have hc : (AutomorphicRepresentationsGL.placesOver₃ k (ch w)).card = 1 := by rw [hp, Finset.card_singleton]
  refine ⟨hp, ?_⟩
  rcases hv with h | h
  · rw [h.1] at hc; exact absurd hc (by norm_num)
  · exact (h.2 ⟨w.1, (mem_placesOver_ch_iff w w.1).2 (Or.inl rfl)⟩).1

end ArtinGaloisProofs.a12_as
