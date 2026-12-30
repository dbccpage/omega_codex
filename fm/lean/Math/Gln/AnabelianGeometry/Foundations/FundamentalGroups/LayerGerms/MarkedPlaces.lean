import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerInduction.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerGerms.LayerExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerGerms.BoundedDegreeGerms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerGerms.DegreeProperties

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

theorem ultraproduct_mk_eq_mk_iff_of_field {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ i, Field (R i)] (f g : ∀ i, R i) :
    mk U f = mk U g ↔ ∀ᶠ i in (U : Filter ℕ), f i = g i := by
  rw [Ideal.Quotient.eq]
  show (∀ᶠ i in (U : Filter ℕ), (f - g) i = 0) ↔ _
  simp only [Pi.sub_apply, sub_eq_zero]

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)] {l n s : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i)) (P : Fin s → ∀ i, HPlace (k i) (L i))

abbrev markedPlacesAt (i : ℕ) : Set (HPlace (k i) (L i)) := FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)

abbrev towerUltraproductHom (U : Ultrafilter ℕ) (l : ℕ) : UP U (fun i => twT (k i) (L i) (A i) l (markedPlacesAt S P i)) →+* UP U A :=
  ultraproductMapRingHom U (fun i => (twT (k i) (L i) (A i) l (markedPlacesAt S P i)).val.toRingHom)

theorem layerBoundedGerms_markedPlaces (jj : ℕ) :
    LayerBoundedGerms (U := U) (A := A) (l := l) S P jj =
      towerUltraproductHom S P U l '' boundedDegreeGermSet (U := U) (fun i (a : twT (k i) (L i) (A i) l (markedPlacesAt S P i)) =>
        a ∈ FrattiniLayerField (k i) (L i) (A i) l jj (markedPlacesAt S P i)) (fun i => layerDegree₂ (k i) (L i) (A i) l jj (markedPlacesAt S P i)) := by
  ext x
  constructor
  · rintro ⟨yi, h1, h2, rfl⟩
    exact ⟨mk U yi, ⟨yi, h1, h2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, h1, h2, rfl⟩, rfl⟩
    exact ⟨w, h1, h2, rfl⟩

theorem mdeg_markedPlacesAt_spec (jj : ℕ) (hf : ∀ i, K5Facts (k i) (L i) (A i) l jj (markedPlacesAt S P i)) :
    eventuallySubadditiveSubfields U (fun i (a : twT (k i) (L i) (A i) l (markedPlacesAt S P i)) =>
        a ∈ FrattiniLayerField (k i) (L i) (A i) l jj (markedPlacesAt S P i)) (fun i => layerDegree₂ (k i) (L i) (A i) l jj (markedPlacesAt S P i)) := by
  refine Filter.Eventually.of_forall fun i => ?_
  obtain ⟨h0, h1, h⟩ := hf i
  refine ⟨zero_mem _, one_mem _, h0, h1, fun a b ha hb => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := h a b ha hb
  exact ⟨add_mem ha hb, mul_mem ha hb, neg_mem ha, inv_mem ha, e1, e2, e3, e4.le⟩

end UltralimitFunctionField
end G
end PadicSections
