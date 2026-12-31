import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Places
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem placeComapAut_mem_constantAndGenericPlaces {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field F] [Algebra A F] [Algebra L F] (S : Set (HPlace k L))
    (ψ : F ≃+* F) (s : A ≃+* A) (σ' : L ≃+* L)
    (hA : ∀ a, ψ (algebraMap A F a) = algebraMap A F (s a))
    (hL : ∀ a, ψ (algebraMap L F a) = algebraMap L F (σ' a))
    (hs : ∀ a, s (algebraMap L A a) = algebraMap L A (σ' a))
    (hσk : ∀ c : k, ∃ c' : k, σ' (algebraMap k L c) = algebraMap k L c')
    (hS : ∀ V0 ∈ S, PlaceComapAut σ' hσk V0 ∈ S)
    (V : HPlace A F) (hV : V ∈ ConstantAndGenericPlaces k L A F S) :
    PlaceComapAut ψ (fun c => ⟨s c, hA c⟩) V ∈ ConstantAndGenericPlaces k L A F S := by
  rcases hV with ⟨V0, hV0, hc⟩ | he
  · refine Or.inl ⟨PlaceComapAut σ' hσk V0, hS V0 hV0, ?_⟩
    ext a
    rw [ValuationSubring.mem_comap, placeComapAut_mem, placeComapAut_mem, hL, ← hc]
    exact ValuationSubring.mem_comap.symm
  · refine Or.inr fun a => ?_
    show (V.1.comap ψ.toRingHom).valuation _ < 1
    rw [placeComapAut_comap_lt, map_sub, hL, hA, hs]
    exact he (σ' a)

end G
end PadicSections
