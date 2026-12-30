import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

namespace ArtinAllFieldsProofs.RankAtFactorization
open CategoryTheory

theorem rankAt_map {A R : Type} [CommRing A] [CommRing R] {x : A →+* R} {C : Type*} [Category C]
    (Φ : C ⥤ ArtinAllFields.OperatorCalculus.Cx A) {W Y Y' W' : C} {F : W ⟶ W'} {f : Y ⟶ Y'} {i : ℤ} {r : ℕ} (k : W ⟶ Y) (l : Y' ⟶ W')
    (e : F = k ≫ f ≫ l) (h : ArtinAllFields.OperatorCalculus.RankAt x (Φ.map f) i r) : ArtinAllFields.OperatorCalculus.RankAt x (Φ.map F) i r := by
  rw [e, Φ.map_comp, Φ.map_comp]
  exact (h.postcomp _).precomp _

end ArtinAllFieldsProofs.RankAtFactorization
