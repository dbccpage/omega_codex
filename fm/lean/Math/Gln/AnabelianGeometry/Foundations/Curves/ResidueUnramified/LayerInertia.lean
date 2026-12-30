import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.FixedPlaceDefs
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.UnramifiedOutside
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerIsInertia

noncomputable section

namespace PadicSections
namespace G

open B

private theorem mem_galoisInertiaSet_of_stabilizes {k L E : Type} [Field k] [Field L] [Algebra k L] [Field E]
    [Algebra L E] [IsAlgClosed k] [Algebra.IsAlgebraic L E] (hL : IsFunField k L)
    (v : ValuationSubring E) (hv : v ≠ ⊤) (hk : ∀ c : k, algebraMap L E (algebraMap k L c) ∈ v)
    (σ : E ≃ₐ[L] E) (hσ : ∀ a, σ a ∈ v ↔ a ∈ v) : σ ∈ galoisInertiaSet L E v := by
  set f := algebraMap L E
  let V0 : HPlace k L := ⟨v.comap f, fun c => hk c, comap_ne_top_of_isAlgebraic₂ v hv⟩
  have hdeg : V0.deg = 1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hL V0
  refine ⟨hσ, fun a ha => ?_⟩
  have hres : ∀ x : L, v.valuation (f x) ≤ 1 →
      ∃ c : k, v.valuation (f x - f (algebraMap k L c)) < 1 := by
    intro x hx
    have hx' : x ∈ V0.1 := (v.valuation_le_one_iff _).1 hx
    obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one_of_deg_one₂ V0 hdeg hx'
    refine ⟨c, ?_⟩
    have := (valuation_comap_lt_one_iff₁₆ f v _).1 hc
    rwa [map_sub] at this
  obtain ⟨c, hc⟩ := towersResA_main (k := k) v hk hres a
    (Algebra.IsAlgebraic.isAlgebraic a) ha
  have h1 := valuation_map_lt_one_of_stabilizes v σ hσ hc
  have hcc : σ (f (algebraMap k L c)) = f (algebraMap k L c) := σ.commutes _
  rw [map_sub, hcc] at h1
  have h2 : σ a - a = (σ a - f (algebraMap k L c)) - (a - f (algebraMap k L c)) := by ring
  rw [h2]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hc)

theorem layer_fixedPlaces_over_cusps : LayerFixedPlaceLiesOverCusp := by
  intro hT hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt y hy N hN σ hσ v hv
  obtain ⟨hvt, hvk, hvσ⟩ := hv
  have hL : IsFunField k₁ L := hC.1
  have : FiniteDimensional L N := hN.1
  have : Algebra.IsAlgebraic L N := Algebra.IsAlgebraic.of_finite L N
  have hI : σ ∈ galoisInertiaSet L N v := mem_galoisInertiaSet_of_stabilizes hL v hvt hvk σ hvσ
  have hR : (⟨v.comap (algebraMap L N), fun c => hvk c, comap_ne_top_of_isAlgebraic₂ v hvt⟩ : HPlace k₁ L)
      ∈ towerLayerRamifiedPlaces N := by
    refine ⟨v, hvt, rfl, fun h => hσ ?_⟩
    have : σ ∈ ({1} : Set (N ≃ₐ[L] N)) := h ▸ hI
    exact this
  obtain ⟨i, hi⟩ := layerUnramifiedOffCusps_holds hT hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt N hN hR
  exact ⟨i, ⟨hvt, hvk, hvσ⟩, by rw [hi]⟩

end G
end PadicSections

end
