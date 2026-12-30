import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.PlaceTransport.Orders
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.GoodReductionLogForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (X : Cv k)

theorem semilinear_preserves_place_orders : SemilinearPreservesPlaceOrders X := by
  intro τ σ hs
  have hs' : ∀ c : k, (σ : X.F ≃+* X.F) (algebraMap k X.F c) = algebraMap k X.F (τ c) := hs
  have hm := map_mem_semilinearPlacePerm_iff hs'
  have h1 : ∀ Q Q' : Place k X.F, Tr σ Q Q' ↔ Q' = semilinearPlacePerm hs' Q := fun Q Q' => by
    rw [place_transport_iff_map_mem]
    refine ⟨fun h => Subtype.ext (SetLike.ext fun a => ?_), fun h => h ▸ hm Q⟩
    obtain ⟨b, rfl⟩ := (σ : X.F ≃+* X.F).surjective a
    rw [h, hm]
  refine ⟨semilinearPlacePerm hs', h1, fun Q f => ⟨ord_map_eq_of_place_transport (hm Q) f, hm Q f, val_map_iff_of_place_transport hs' (hm Q) f, isUnif_map_iff_of_place_transport (hm Q) f,
    fun u A => taylorExpansion_map_of_place_transport hs' (hm Q) u f A⟩, fun f D hD => ⟨(map_ne_zero _).mpr hD.1, fun V => ?_⟩,
    fun ψ hψ x E hE => hψ x E _ hE fun W => ?_⟩
  · obtain ⟨Q, rfl⟩ := (semilinearPlacePerm hs').surjective V
    rw [Finsupp.mapDomain_apply_of_injective (semilinearPlacePerm hs').injective, hD.2, ord_map_eq_of_place_transport (hm Q)]
  · obtain ⟨Q, rfl⟩ := (semilinearPlacePerm hs').surjective W
    refine ⟨fun V t hV ht => ?_, fun h => absurd ((h1 Q _).mpr rfl) (h Q)⟩
    have e : V = Q := ((semilinearPlacePerm hs').injective ((h1 V _).mp hV)).symm
    subst e
    have e2 : ord (semilinearPlacePerm hs' V) ((σ : X.F ≃+* X.F).toRingHom t) = 1 :=
      (ord_map_eq_of_place_transport (hm V) t).trans (ClassGroupPTorsion.C.ord_unif V ht)
    rw [Finsupp.mapDomain_apply_of_injective (semilinearPlacePerm hs').injective, e2, one_mul]

end
end AbsoluteGrothendieck.GoodReductionLogForms
