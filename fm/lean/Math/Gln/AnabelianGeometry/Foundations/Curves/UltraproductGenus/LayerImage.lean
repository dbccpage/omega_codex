import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralInduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusHypotheses
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.LayerBounds
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.CoordinatewiseMap
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.RiemannRochGenus
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem limitLayer_range_eq_boundedDegreeGerms (J : As →+* UP U A) {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ)
    (hL : LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j) :
    letI : ∀ i, Algebra (k i) (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) :=
      fun i => ((algebraMap (L i) _).comp (algebraMap (k i) (L i))).toAlgebra
    Set.range (J.comp (((IntermediateField.val _).toRingHom).comp
        ((FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))).val.toRingHom))) =
      {x | ∃ f : ∀ i, FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
        (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ),
          functionDegree₂ (k i) (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (f i) ≤ N) ∧
        x = mk U (fun i => (((IntermediateField.val _).toRingHom).comp
          ((FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))).val.toRingHom)) (f i))} := by
  let _ : ∀ i, Algebra (k i) (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) :=
    fun i => ((algebraMap (L i) _).comp (algebraMap (k i) (L i))).toAlgebra
  have h1 : Set.range (J.comp (((IntermediateField.val _).toRingHom).comp
        ((FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))).val.toRingHom))) =
      LimitLayerImage (l := l) S Sf pl As J P j := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      unfold LimitLayerImage
      exact ⟨y.1.1, ⟨y.1.2, y.2⟩, rfl⟩
    · rintro ⟨y, ⟨h, hm⟩, rfl⟩
      exact ⟨⟨⟨y, h⟩, hm⟩, rfl⟩
  rw [h1, hL]
  classical
  ext x
  constructor
  · rintro ⟨yi, hmem, ⟨N, hN⟩, rfl⟩
    let f : ∀ i, FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := fun i =>
      if h : yi i ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) then ⟨yi i, h⟩ else 0
    refine ⟨f, ⟨N, ?_⟩, ?_⟩
    · filter_upwards [hmem, hN] with i h1 h2
      simp only [layerDegree₂, dif_pos h1] at h2
      simp only [f, dif_pos h1]
      exact h2
    · apply Ideal.Quotient.eq.mpr
      show ∀ᶠ i in (U : Filter ℕ), _ = _
      filter_upwards [hmem] with i hi
      simp only [f, dif_pos hi, Pi.sub_apply]
      exact sub_self _
  · rintro ⟨f, ⟨N, hN⟩, rfl⟩
    refine ⟨fun i => (f i : twT _ _ _ _ _), Filter.Eventually.of_forall fun i => (f i).2, ⟨N, ?_⟩, rfl⟩
    filter_upwards [hN] with i hi
    simp only [layerDegree₂, dif_pos (f i).2]
    exact hi

end UltralimitFunctionField
end G
end PadicSections
