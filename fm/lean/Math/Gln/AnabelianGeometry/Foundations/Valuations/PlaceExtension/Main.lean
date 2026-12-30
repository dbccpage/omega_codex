import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.MaximalGraph
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.ValuationDomain

noncomputable section

namespace PadicSections.G.ThetaVarieties

open PadicSections.G.FunctionalGraphSubring

theorem ringHomExtendsToSpecialization_holds : RingHomExtendsToSpecialization := by
  intro Ω _ R L' τ hL hτ
  let τ' : R →+* L' := τ.codRestrict L' hτ
  obtain ⟨G, hG0, hG, hmax⟩ := zorn_fn (graph R τ') (graph_fn R τ')
  let w : ValuationSubring Ω :=
    { toSubring := dom G
      mem_or_inv_mem' := fun x => by
        by_cases hx : x = 0
        · left; rw [hx]; exact (dom G).zero_mem
        · exact val_or hG hmax x hx }
  let ρ : w →+* Ω := L'.subtype.comp (val hG)
  have hloc : IsLocalHom ρ := by
    refine ⟨fun a ha => ?_⟩
    have h1 : val hG a ≠ 0 := by
      intro h0
      have : ρ a = 0 := by
        show ((val hG a : L') : Ω) = 0
        rw [h0]; rfl
      exact ha.ne_zero this
    exact unit_of_val hG hmax a h1
  refine ⟨⟨w, ρ, hloc⟩, fun a => ?_, fun a b hab => ?_⟩
  · have hm : ((a : Ω), τ' a) ∈ G := hG0 (mem_graph.mpr ⟨a, rfl, rfl⟩)
    have ha : (a : Ω) ∈ dom G := mem_dom.mpr ⟨_, hm⟩
    refine ⟨ha, ?_⟩
    show ((val hG ⟨a, ha⟩ : L') : Ω) = τ a
    rw [val_eq hG ⟨a, ha⟩ hm]
    rfl
  · obtain ⟨h, rfl⟩ := hab
    exact (val hG ⟨a, h⟩).2

end PadicSections.G.ThetaVarieties
