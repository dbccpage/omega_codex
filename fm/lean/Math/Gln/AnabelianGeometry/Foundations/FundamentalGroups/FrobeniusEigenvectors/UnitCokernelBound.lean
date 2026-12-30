import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.LayerReduction

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem layer_places_over_stable (H : Subgroup (towerGaloisGroup₂ k L A l S)) (Ψ : twT k L A l S ≃+* twT k L A l S)
    (hΨ : ∀ W : ValuationSubring (twT k L A l S),
      (twOverSet k L S _ W ↔ twOverSet k L S _ (W.comap Ψ.toRingHom))) :
    letI := layerConstantAlgebra H
    ∀ τ : ConstantPreservingAut₃ k (towerLayerField H), (∀ x : towerLayerField H, ((τ.σ x : towerLayerField H) : twT k L A l S) = Ψ x) →
      ∀ V, HPlace.push τ V ∈ layerPlaces₂ H ↔ V ∈ layerPlaces₂ H := by
  let _ := layerConstantAlgebra H
  intro τ hτ V
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₈ (algebraMap (towerLayerField H) (twT k L A l S)) (HPlace.push τ V).1
  have h1 := layerFrobenius_over H _ W hW
  have hW2 : (W.comap Ψ.toRingHom).comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1 := by
    ext x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    show Ψ (x : twT k L A l S) ∈ W ↔ x ∈ V.1
    rw [← hτ]
    have e : ((τ.σ x : towerLayerField H) : twT k L A l S) ∈ W ↔ τ.σ x ∈ (HPlace.push τ V).1 := by
      rw [← hW]; rfl
    rw [e]
    show τ.σ.symm (τ.σ x) ∈ V.1 ↔ x ∈ V.1
    rw [RingEquiv.symm_apply_apply]
  have h2 := layerFrobenius_over H V (W.comap Ψ.toRingHom) hW2
  rw [h1, h2]
  exact hΨ W

theorem unit_coker_bound_of_function_field (hF : FrobeniusUnitCokernelBounded) (hSH : LayerPlacesOverCuspsFinite) : LayerUnitCokernelBounded := by
  intro k L A _ _ _ _ _ l S hT Q ph hph ga s hs z hz H hH hst1 hst2
  let _ := layerConstantAlgebra H
  have : IsAlgClosed k := hT.1
  have hΨF : twFrob (Q ^ s) (twistedFrobeniusTowerAut ph ga s) := frobenius_pow_trans_galois Q ph hph ga s hs
  have hstab : ptStab H (twistedFrobeniusTowerAut ph ga s) := fun y =>
    ⟨hst1 y, fun h => by simpa using hst2 _ h⟩
  have hc := twistedFrobenius_apply_const ph ga Q s hph.2.2.2.1
  have hpos : 0 < Q ^ s := by
    rcases Nat.eq_zero_or_pos (Q ^ s) with h0 | h0
    · have := hc 0
      rw [h0, pow_zero, map_zero, map_zero, map_zero] at this
      exact absurd this zero_ne_one
    · exact h0
  have hτ : ∀ x : towerLayerField H,
      (((layerRestrictAut H (twistedFrobeniusTowerAut ph ga s) hstab (Q ^ s) hpos hc).σ x : towerLayerField H) :
        twT k L A l S) = twistedFrobeniusTowerAut ph ga s x := fun x => rfl
  have hFun := (ptFun_holds k L A l S hT H hH).1
  obtain ⟨e, he⟩ := hF k (towerLayerField H) hT.1 hFun (Q ^ s)
    (layerRestrictAut H (twistedFrobeniusTowerAut ph ga s) hstab (Q ^ s) hpos hc) hΨF.1
    (fun c => Subtype.ext (by rw [IntermediateField.coe_pow]; exact hc c))
    (finite_orbit_towerLayerField H (twistedFrobeniusTowerAut ph ga s) _ hτ (fun y => exists_frobenius_iterate_eq_self hΨF hT.2.2.2.2.1 y))
    (layerPlaces₂ H) (hSH k L A l S hT H hH) (layer_places_over_stable H _ hΨF.2.2.2.2.2 _ hτ)
    l hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.1
  refine ⟨e, fun c f hf => ?_⟩
  obtain ⟨g, hg, g', hg', hgg', w, hw⟩ := he c f hf
  refine ⟨g', hg', g, hg, ?_, w, hw⟩
  rw [RingEquiv.eq_symm_apply, ← hτ, hgg']

end G
end PadicSections

end
