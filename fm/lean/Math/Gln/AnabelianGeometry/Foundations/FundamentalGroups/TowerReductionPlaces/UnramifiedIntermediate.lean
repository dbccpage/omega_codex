import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.PlacesInTower

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem isUnramifiedOffPlaces_over_intermediate {E F K F' : Type} [Field E] [Field F] [Field K] [Field F'] [Algebra E F]
    [Algebra F K] [Algebra K F'] [Algebra F F'] [Algebra E K] [Algebra E F']
    [IsScalarTower F K F'] [IsScalarTower E F K] (S : Set (HPlace E F))
    (hu : ∀ P : HPlace E F, ∃ t, IsUnif P t) (hint : ∀ x : K, IsIntegral F x)
    (h : IsUnramifiedOffPlaces S F') :
    IsUnramifiedOffPlaces (K := E) (F := K) (PlacesOverSet (K := E) (F := F) (F' := K) S) F' := by
  intro W V hVS hV t ht
  let P : HPlace E F := PadicSections.H.YFixQuotA.res hint V
  have hPV : P.1 = V.1.comap (algebraMap F K) := rfl
  have hPS : P ∉ S := fun hP => hVS ⟨P, hP, hPV.symm⟩
  have hPW : P.1 = W.1.comap (algebraMap F F') := by
    rw [hPV, hV, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  obtain ⟨t0, ht0⟩ := hu P
  have h0 := h W P hPS hPW t0 ht0
  rw [IsScalarTower.algebraMap_apply F K F'] at h0
  exact isUnif_algebraMap_of_isUnif_algebraMap W V hV _ h0 t ht

end G
end PadicSections
