import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerInduction.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.GeneralStatement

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

theorem limitLayerImage_class_eq (J : As →+* UP U A) {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ) :
    LimitLayerImage (l := l) S Sf pl As J P j =
      J '' ((FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))).map
        (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))).val : Set As) := by
  unfold LimitLayerImage
  rw [setOf_mem_frattiniLayerField_eq_map]

theorem algebraMap_ultraproduct_constants_mk (f : ∀ i, k i) :
    algebraMap (UP U L) (UP U A) (algebraMap (UP U k) (UP U L) (mk U f)) =
      mk U (fun i => algebraMap (L i) (A i) (algebraMap (k i) (L i) (f i))) := rfl

theorem ultraproduct_mk_eq_of_eventually_eq {R : ℕ → Type} [∀ i, CommRing (R i)] {f h : ∀ i, R i}
    (hfh : ∀ᶠ i in (U : Filter ℕ), f i = h i) : mk U f = mk U h := by
  apply Ideal.Quotient.eq.mpr
  show ∀ᶠ i in (U : Filter ℕ), _ = _
  filter_upwards [hfh] with i hi
  rw [Pi.sub_apply, hi, sub_self]

theorem ae_of_mk {R : ℕ → Type} [∀ i, CommRing (R i)] {f h : ∀ i, R i}
    (hfh : mk U f = mk U h) : ∀ᶠ i in (U : Filter ℕ), f i = h i := by
  have h1 : f - h ∈ eventuallyZeroIdeal U R := Ideal.Quotient.eq.mp hfh
  have h2 : ∀ᶠ i in (U : Filter ℕ), (f - h) i = 0 := h1
  filter_upwards [h2] with i hi
  rw [Pi.sub_apply] at hi
  exact sub_eq_zero.mp hi

end UltralimitFunctionField
end G
end PadicSections
