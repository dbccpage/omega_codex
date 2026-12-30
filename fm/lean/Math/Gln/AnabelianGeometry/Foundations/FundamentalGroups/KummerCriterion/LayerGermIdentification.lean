import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralInduction
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.Uniformizers

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {l n s : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i)) (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ)

abbrev layerFamily (i : ℕ) : Type :=
  ↥(FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))

instance instAlgebra_layerFamily (i : ℕ) : Algebra (k i) (layerFamily (A := A) (l := l) S P j i) :=
  ((algebraMap (L i) _).comp (algebraMap (k i) (L i))).toAlgebra

instance instField_layerFamily (i : ℕ) : Field (layerFamily (A := A) (l := l) S P j i) := inferInstance

instance instCommRing_pi_layerFamily : CommRing (∀ i, layerFamily (A := A) (l := l) S P j i) := Pi.commRing

def layerFamilyInclusion (i : ℕ) : layerFamily (A := A) (l := l) S P j i →+* A i :=
  (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))).val.toRingHom.comp
    (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))).val.toRingHom

def layerUltraproductHom : UP U (layerFamily (A := A) (l := l) S P j) →+* UP U A :=
  Ideal.quotientMap (eventuallyZeroIdeal U A)
    (RingHom.pi fun i => (layerFamilyInclusion (A := A) (l := l) S P j i).comp (Pi.evalRingHom _ i)) (by
      intro f hf
      show ∀ᶠ i in (U : Filter ℕ), _ = (0 : A i)
      filter_upwards [hf] with i hi
      show layerFamilyInclusion (A := A) (l := l) S P j i (f i) = 0
      rw [hi, map_zero])

theorem layerUltraproductHom_mk (f : ∀ i, layerFamily (A := A) (l := l) S P j i) :
    layerUltraproductHom (U := U) S P j (mk U f) = mk U (fun i => layerFamilyInclusion (A := A) (l := l) S P j i (f i)) := by
  rw [layerUltraproductHom, Ideal.quotientMap_mk]; rfl


variable (Sf : Type) [Field Sf] [Algebra (UP U k) Sf]
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

abbrev limitLayerField : Type := ↥(FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))))

theorem limitLayerImage_range_first (J : As →+* UP U A)
    (hL : LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j)
    (S' : IntermediateField (UP U k) (UP U (layerFamily (A := A) (l := l) S P j)))
    (hS' : (S' : Set (UP U (layerFamily (A := A) (l := l) S P j))) = BoundedDegreeClasses (k := k) U)
    (x : limitLayerField (l := l) S P j Sf pl As) :
    ∃ z : S', layerUltraproductHom (U := U) S P j (z : UP U (layerFamily (A := A) (l := l) S P j)) = J x.1.1 := by
  classical
  have hx : J x.1.1 ∈ LimitLayerImage (l := l) S Sf pl As J P j := ⟨x.1.1, ⟨x.1.2, x.2⟩, rfl⟩
  rw [hL] at hx
  obtain ⟨yi, hyM, ⟨N, hN⟩, hxy⟩ := hx
  let f : ∀ i, layerFamily (A := A) (l := l) S P j i := fun i =>
    if h : yi i ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) then ⟨yi i, h⟩ else 0
  have hf : ∀ i (h : yi i ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))),
      f i = ⟨yi i, h⟩ := fun i h => dif_pos h
  have hmem : mk U f ∈ (S' : Set (UP U (layerFamily (A := A) (l := l) S P j))) := by
    rw [hS']
    refine ⟨f, rfl, N, ?_⟩
    filter_upwards [hyM, hN] with i h1 h2
    rw [hf i h1]
    unfold layerDegree₂ at h2
    rw [dif_pos h1] at h2
    exact h2
  refine ⟨⟨mk U f, hmem⟩, ?_⟩
  show layerUltraproductHom S P j (mk U f) = _
  rw [layerUltraproductHom_mk, hxy]
  refine ultraproduct_mk_eq_mk_iff₂.2 ?_
  filter_upwards [hyM] with i h1
  rw [hf i h1]
  rfl

theorem limitLayerImage_range_second (J : As →+* UP U A)
    (hL : LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j)
    (S' : IntermediateField (UP U k) (UP U (layerFamily (A := A) (l := l) S P j)))
    (hS' : (S' : Set (UP U (layerFamily (A := A) (l := l) S P j))) = BoundedDegreeClasses (k := k) U) (z : S') :
    ∃ x : limitLayerField (l := l) S P j Sf pl As, J x.1.1 = layerUltraproductHom (U := U) S P j (z : UP U (layerFamily (A := A) (l := l) S P j)) := by
  have hz : (z : UP U (layerFamily (A := A) (l := l) S P j)) ∈ BoundedDegreeClasses (k := k) U := hS' ▸ z.2
  obtain ⟨f, hf, N, hN⟩ := hz
  have hr : layerUltraproductHom (U := U) S P j (z : UP U (layerFamily (A := A) (l := l) S P j)) ∈ LayerBoundedGerms (A := A) (l := l) S P j := by
    refine ⟨fun i => (f i).1, Filter.Eventually.of_forall fun i => (f i).2, ⟨N, ?_⟩, ?_⟩
    · filter_upwards [hN] with i hi
      unfold layerDegree₂
      rw [dif_pos (f i).2]
      exact hi
    · rw [← hf, layerUltraproductHom_mk]; rfl
  rw [← hL] at hr
  obtain ⟨y, ⟨h1, h2⟩, hy⟩ := hr
  exact ⟨⟨⟨y, h1⟩, h2⟩, hy⟩


theorem exists_identification_of_limitLayerImage (J : As →+* UP U A)
    (hL : LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j)
    (S' : IntermediateField (UP U k) (UP U (layerFamily (A := A) (l := l) S P j)))
    (hS' : (S' : Set (UP U (layerFamily (A := A) (l := l) S P j))) = BoundedDegreeClasses (k := k) U) :
    ∃ e : limitLayerField (l := l) S P j Sf pl As ≃+* S', ∀ x,
      layerUltraproductHom (U := U) S P j (e x : UP U (layerFamily (A := A) (l := l) S P j)) = J x.1.1 := by
  classical
  choose g hg using limitLayerImage_range_first S P j Sf pl As J hL S' hS'
  have inj : ∀ a b : S', layerUltraproductHom (U := U) S P j (a : UP U (layerFamily (A := A) (l := l) S P j)) =
      layerUltraproductHom (U := U) S P j (b : UP U (layerFamily (A := A) (l := l) S P j)) → a = b := fun a b h =>
    Subtype.ext ((layerUltraproductHom (U := U) S P j).injective h)
  let gh : limitLayerField (l := l) S P j Sf pl As →+* S' :=
    { toFun := g
      map_one' := inj _ _ (by rw [hg]; exact (map_one J).trans (map_one _).symm)
      map_mul' := fun x y => inj _ _ (by
        simp only [hg, MulMemClass.coe_mul, map_mul])
      map_zero' := inj _ _ (by rw [hg]; exact (map_zero J).trans (map_zero _).symm)
      map_add' := fun x y => inj _ _ (by
        simp only [hg, AddMemClass.coe_add, map_add]) }
  have hinj : Function.Injective gh := by
    intro x y hxy
    have h1 : J x.1.1 = J y.1.1 := by rw [← hg, ← hg]; exact congrArg _ (congrArg Subtype.val hxy)
    exact Subtype.ext (Subtype.ext (J.injective h1))
  have hsurj : Function.Surjective gh := by
    intro z
    obtain ⟨x, hx⟩ := limitLayerImage_range_second S P j Sf pl As J hL S' hS' z
    exact ⟨x, inj _ _ ((hg x).trans hx)⟩
  exact ⟨RingEquiv.ofBijective gh ⟨hinj, hsurj⟩, fun x => hg x⟩

end UltralimitFunctionField
end G
end PadicSections
