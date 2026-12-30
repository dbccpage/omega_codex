import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.FreeComplexes

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.DoldKanSimplicialTraces
open CategoryTheory Opposite

variable {W : Type} [CommRing W] {C D E : ChainComplex (ModuleCat.{0} W) ℕ}

theorem coh_map_eq_of_homotopy {u v : C ⟶ D} (h : Homotopy u v) (i : ℕ) :
    (ArtinAllFields.Tr.coh W i).map u.op = (ArtinAllFields.Tr.coh W i).map v.op :=
  (((linearYoneda W (ModuleCat.{0} W)).obj (ModuleCat.of W W)).mapHomotopy (Homotopy.op h)).homologyMap_eq i

theorem cohIso_of_homotopy_inverse (u : C ⟶ D) (w : D ⟶ C) (h₁ : Homotopy (u ≫ w) (𝟙 C))
    (h₂ : Homotopy (w ≫ u) (𝟙 D)) : ArtinAllFields.Tr.CohIso u := by
  intro i
  refine ⟨⟨(ArtinAllFields.Tr.coh W i).map w.op, ?_, ?_⟩⟩
  · rw [← Functor.map_comp, ← op_comp, coh_map_eq_of_homotopy h₂ i, op_id, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, ← op_comp, coh_map_eq_of_homotopy h₁ i, op_id, CategoryTheory.Functor.map_id]

theorem cohIso_of_homotopyEquiv (e : HomotopyEquiv C D) : ArtinAllFields.Tr.CohIso e.hom :=
  cohIso_of_homotopy_inverse e.hom e.inv e.homotopyHomInvId e.homotopyInvHomId

theorem cohIso_comp {u : C ⟶ D} {v : D ⟶ E} (hu : ArtinAllFields.Tr.CohIso u) (hv : ArtinAllFields.Tr.CohIso v) :
    ArtinAllFields.Tr.CohIso (u ≫ v) := by
  intro i
  have := hu i
  have := hv i
  rw [op_comp, Functor.map_comp]
  infer_instance

theorem cohIso_of_homotopy {u v : C ⟶ D} (h : Homotopy u v) (hu : ArtinAllFields.Tr.CohIso u) : ArtinAllFields.Tr.CohIso v := by
  intro i
  rw [← coh_map_eq_of_homotopy h i]
  exact hu i

theorem cohIso_of_isIso (u : C ⟶ D) [IsIso u] : ArtinAllFields.Tr.CohIso u := by
  intro i
  infer_instance

end ArtinAllFieldsProofs.DoldKanSimplicialTraces
