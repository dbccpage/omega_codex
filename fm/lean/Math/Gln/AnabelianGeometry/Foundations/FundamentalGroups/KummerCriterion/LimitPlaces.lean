import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.LayerGermIdentification
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.ValuationSubrings

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

theorem ultrafilter_eventually_exists_iff_of_finite {U : Ultrafilter ℕ} {ι : Type} [Finite ι] (p : ι → ℕ → Prop) :
    (∀ᶠ i in (U : Filter ℕ), ∃ c, p c i) ↔ ∃ c, ∀ᶠ i in (U : Filter ℕ), p c i := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have h2 : ∀ᶠ i in (U : Filter ℕ), ∀ c, ¬ p c i :=
      Filter.eventually_all.2 hn
    obtain ⟨i, ⟨c, hc⟩, h3⟩ := (h.and h2).exists
    exact h3 c hc
  · rintro ⟨c, h⟩
    exact h.mono fun i hi => ⟨c, hi⟩

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {l n s : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i)) (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ)

instance instField_ultraproduct_layerFamily : Field (UP U (layerFamily (A := A) (l := l) S P j)) := instFieldUltraproduct U _

instance instAlgebra_ultraproduct_layerFamily : Algebra (UP U k) (UP U (layerFamily (A := A) (l := l) S P j)) :=
  instAlgebraUltraproduct U (k := k) (L := layerFamily (A := A) (l := l) S P j)

instance instModule_ultraproduct_layerFamily : Module (UP U k) (UP U (layerFamily (A := A) (l := l) S P j)) := Algebra.toModule

instance instMulAction_ultraproduct_layerFamily : MulAction (UP U k) (UP U (layerFamily (A := A) (l := l) S P j)) :=
  (Module.toDistribMulAction (R := UP U k)).toMulAction

theorem layerFamily_alg (i : ℕ) (hA : Algebra.IsAlgebraic (L i) (A i)) :
    Algebra.IsAlgebraic (L i) (layerFamily (A := A) (l := l) S P j i) :=
  Algebra.IsAlgebraic.of_injective
    ((twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))).val.comp
      (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))).val)
    (fun _ _ h => Subtype.ext (Subtype.ext h))

def layerPlaceTrace (W : ∀ i, HPlace (k i) (layerFamily (A := A) (l := l) S P j i))
    (hA : ∀ i, Algebra.IsAlgebraic (L i) (A i)) (i : ℕ) : HPlace (k i) (L i) :=
  ⟨(W i).1.comap (algebraMap (L i) (layerFamily (A := A) (l := l) S P j i)), fun c => (W i).2.1 c, by
    have := layerFamily_alg (l := l) S P j i (hA i)
    exact valuationSubring_comap_ne_top_of_isAlgebraic₅ _ (W i).2.2⟩

variable (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]
  (J : As →+* UP U A)
  (S' : IntermediateField (UP U k) (UP U (layerFamily (A := A) (l := l) S P j)))
  (e : limitLayerField (l := l) S P j Sf pl As ≃+* S')

theorem limitPlace_rep_alg (hJ : IsEmb Sf iota As J)
    (he : ∀ x, layerUltraproductHom (U := U) S P j (e x : UP U (layerFamily (A := A) (l := l) S P j)) = J x.1.1)
    (t : Sf) (f : ∀ i, L i) (hf : iota t = mk U f) :
    ((e (algebraMap Sf (limitLayerField (l := l) S P j Sf pl As) t) : S') : UP U (layerFamily (A := A) (l := l) S P j)) =
      mk U (fun i => algebraMap (L i) (layerFamily (A := A) (l := l) S P j i) (f i)) := by
  apply (layerUltraproductHom (U := U) S P j).injective
  rw [he, layerUltraproductHom_mk]
  show J (algebraMap Sf As t) = _
  rw [hJ t, hf, ultraproduct_algebraMap_mk]
  rfl


theorem limitPlace_comap_mem (hJ : IsEmb Sf iota As J)
    (he : ∀ x, layerUltraproductHom (U := U) S P j (e x : UP U (layerFamily (A := A) (l := l) S P j)) = J x.1.1)
    (hS' : (S' : Set (UP U (layerFamily (A := A) (l := l) S P j))) = BoundedDegreeClasses (k := k) U)
    (pl' : (∀ i, HPlace (k i) (layerFamily (A := A) (l := l) S P j i)) → HPlace (UP U k) S') (hA3 : A3 S' pl')
    (hio : ∀ Q (x : Sf), x ∈ (pl Q).1 ↔ iota x ∈ limitPlaceSet (U := U) Q) (hR : Set.range iota = BoundedDegreeClasses (k := k) U)
    (W : ∀ i, HPlace (k i) (layerFamily (A := A) (l := l) S P j i)) (hA : ∀ i, Algebra.IsAlgebraic (L i) (A i))
    (t : Sf) :
    e (algebraMap Sf (limitLayerField (l := l) S P j Sf pl As) t) ∈ (pl' W).1 ↔ t ∈ (pl (layerPlaceTrace S P j W hA)).1 := by
  have ht : iota t ∈ BoundedDegreeClasses (k := k) U := hR ▸ ⟨t, rfl⟩
  obtain ⟨f, hf, N, hN⟩ := ht
  rw [mem_limitPlace_iff hS' hA3 W _ (limitPlace_rep_alg S P j Sf iota pl As J S' e hJ he t f hf.symm).symm,
    hio, ← hf, mk_mem_limit_place_iff ⟨f, rfl, N, hN⟩]
  rfl

theorem limitPlace_over_iff (hJ : IsEmb Sf iota As J)
    (he : ∀ x, layerUltraproductHom (U := U) S P j (e x : UP U (layerFamily (A := A) (l := l) S P j)) = J x.1.1)
    (hS' : (S' : Set (UP U (layerFamily (A := A) (l := l) S P j))) = BoundedDegreeClasses (k := k) U)
    (pl' : (∀ i, HPlace (k i) (layerFamily (A := A) (l := l) S P j i)) → HPlace (UP U k) S') (hA3 : A3 S' pl')
    (hio : ∀ Q (x : Sf), x ∈ (pl Q).1 ↔ iota x ∈ limitPlaceSet (U := U) Q) (hR : Set.range iota = BoundedDegreeClasses (k := k) U)
    (hplE : ∀ Q Q', pl Q = pl Q' ↔ ∀ᶠ i in (U : Filter ℕ), Q i = Q' i)
    (W : ∀ i, HPlace (k i) (layerFamily (A := A) (l := l) S P j i)) (hA : ∀ i, Algebra.IsAlgebraic (L i) (A i)) :
    twOverSet (UP U k) Sf (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) (limitLayerField (l := l) S P j Sf pl As)
        ((pl' W).1.comap e.toRingHom) ↔
      ∀ᶠ i in (U : Filter ℕ), twOverSet (k i) (L i) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))
        (layerFamily (A := A) (l := l) S P j i) (W i).1 := by
  have hc : ((pl' W).1.comap e.toRingHom).comap (algebraMap Sf (limitLayerField (l := l) S P j Sf pl As)) =
      (pl (layerPlaceTrace S P j W hA)).1 := by
    ext t
    exact limitPlace_comap_mem S P j Sf iota pl As J S' e hJ he hS' pl' hA3 hio hR W hA t
  unfold twOverSet
  rw [hc]
  constructor
  · rintro ⟨V, hV, hE⟩
    rcases hV with ⟨c, rfl⟩ | ⟨a, rfl⟩
    · filter_upwards [(hplE _ _).1 (Subtype.ext hE)] with i hi
      exact ⟨S c i, Or.inl ⟨c, rfl⟩, congrArg Subtype.val hi⟩
    · filter_upwards [(hplE _ _).1 (Subtype.ext hE)] with i hi
      exact ⟨P a i, Or.inr ⟨a, rfl⟩, congrArg Subtype.val hi⟩
  · intro h
    have h' : ∀ᶠ i in (U : Filter ℕ), (∃ c, layerPlaceTrace S P j W hA i = S c i) ∨
        (∃ a, layerPlaceTrace S P j W hA i = P a i) := by
      filter_upwards [h] with i hi
      obtain ⟨V, hV, hE⟩ := hi
      rcases hV with ⟨c, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl ⟨c, Subtype.ext hE⟩
      · exact Or.inr ⟨a, Subtype.ext hE⟩
    rcases Ultrafilter.eventually_or.1 h' with h1 | h1
    · obtain ⟨c, hc⟩ := (ultrafilter_eventually_exists_iff_of_finite _).1 h1
      exact ⟨pl (S c), Or.inl ⟨c, rfl⟩, congrArg Subtype.val ((hplE _ _).2 hc)⟩
    · obtain ⟨a, ha⟩ := (ultrafilter_eventually_exists_iff_of_finite _).1 h1
      exact ⟨pl (P a), Or.inr ⟨a, rfl⟩, congrArg Subtype.val ((hplE _ _).2 ha)⟩

end UltralimitFunctionField
end G
end PadicSections
