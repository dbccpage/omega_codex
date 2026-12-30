import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerGerms.MarkedPlaces
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.ActionStatement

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

theorem layerGerms_of_uniformLayerBounds (hK2 : UniformLayerBounds)
    (hGG : ∀ (Nb Om : ℕ → Type) [∀ i, Field (Nb i)] [∀ i, Field (Om i)] [∀ i, Algebra (Nb i) (Om i)],
      GermExtensionGeneratorsOfLe (U := U) (Nb := Nb) (Om := Om)) :
    LayerGeneratorsGermForm (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp s P hP j R ys hys hdeg hgen
  obtain ⟨hStd, -, -, hCI, hlP, hl0, hA, hSi, -⟩ := hyp
  have hfin : ∀ i, (markedPlacesAt S P i).Finite := fun i => (Set.finite_range _).union (Set.finite_range _)
  have hcard : ∀ i, (markedPlacesAt S P i).ncard ≤ n + s := fun i => by
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [Set.ncard_range_of_injective (hSi i).1, Nat.card_eq_fintype_card, Fintype.card_fin]
    · rw [Set.ncard_range_of_injective (hP i).1, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨N1, hN1⟩ := hK2 g l (n + s) (j + 1) hlP
  obtain ⟨N0, hN0⟩ := hK2 g l (n + s) j hlP
  have H1 := fun i => hN1 (k i) (L i) (A i) (markedPlacesAt S P i) (hStd i).1 (hStd i).2.1 (hStd i).2.2 (hCI i)
    (hA i).1 (hA i).2 (hl0 i) (hfin i) (hcard i)
  have H0 := fun i => hN0 (k i) (L i) (A i) (markedPlacesAt S P i) (hStd i).1 (hStd i).2.1 (hStd i).2.2 (hCI i)
    (hA i).1 (hA i).2 (hl0 i) (hfin i) (hcard i)
  have hf1 : ∀ i, K5Facts (k i) (L i) (A i) l (j + 1) (markedPlacesAt S P i) := fun i => by
    obtain ⟨a, -, ⟨gM, -, hg⟩, -⟩ := H1 i
    exact layerDegree_properties _ _ _ l (j + 1) _ (hStd i).1 (hStd i).2.1 a gM hg
  have hf0 : ∀ i, K5Facts (k i) (L i) (A i) l j (markedPlacesAt S P i) := fun i => by
    obtain ⟨a, -, ⟨gM, -, hg⟩, -⟩ := H0 i
    exact layerDegree_properties _ _ _ l j _ (hStd i).1 (hStd i).2.1 a gM hg
  have hF1 : ∀ i, FiniteDimensional (FrattiniLayerField (k i) (L i) (A i) l j (markedPlacesAt S P i))
      (frattiniLayerSuccExtension (k i) (L i) (A i) l j (markedPlacesAt S P i)) ∧
      Module.finrank (FrattiniLayerField (k i) (L i) (A i) l j (markedPlacesAt S P i)) (frattiniLayerSuccExtension (k i) (L i) (A i) l j (markedPlacesAt S P i)) ≤ N1 :=
    fun i => ⟨(finrank_frattiniLayerSuccExtension_le _ _ _ l j _ (H1 i).1).1, (finrank_frattiniLayerSuccExtension_le _ _ _ l j _ (H1 i).1).2.trans (H1 i).2.1⟩
  obtain ⟨d, hd⟩ := exists_eventually_eq_const_of_eventually_le (U := U) (Filter.Eventually.of_forall fun i => (hF1 i).2)
  classical
  let ys' : ∀ i, Fin R → frattiniLayerSuccExtension (k i) (L i) (A i) l j (markedPlacesAt S P i) := fun i t =>
    if h : ys i t ∈ FrattiniLayerField (k i) (L i) (A i) l (j + 1) (markedPlacesAt S P i) then ⟨ys i t, h⟩ else 0
  have hys' : ∀ᶠ i in (U : Filter ℕ), ∀ t,
      ((ys' i t : frattiniLayerSuccExtension (k i) (L i) (A i) l j (markedPlacesAt S P i)) : twT (k i) (L i) (A i) l (markedPlacesAt S P i)) = ys i t := by
    filter_upwards [hys] with i hi t
    simp only [ys', dif_pos (hi t)]
  let R0 := boundedDegreeGermSubfield (U := U) (fun i (a : twT (k i) (L i) (A i) l (markedPlacesAt S P i)) =>
        a ∈ FrattiniLayerField (k i) (L i) (A i) l (j + 1) (markedPlacesAt S P i)) (fun i => layerDegree₂ (k i) (L i) (A i) l (j + 1) (markedPlacesAt S P i))
    (mdeg_markedPlacesAt_spec S P (j + 1) hf1)
  let F0 := boundedDegreeGermSubfield (U := U) (fun i (a : twT (k i) (L i) (A i) l (markedPlacesAt S P i)) =>
        a ∈ FrattiniLayerField (k i) (L i) (A i) l j (markedPlacesAt S P i)) (fun i => layerDegree₂ (k i) (L i) (A i) l j (markedPlacesAt S P i))
    (mdeg_markedPlacesAt_spec S P j hf0)
  have hle : F0 ≤ R0 := by
    rintro x ⟨w, hw, ⟨C, hC⟩, rfl⟩
    refine ⟨w, ?_, ⟨N1 * C, ?_⟩, rfl⟩
    · filter_upwards [hw] with i hi
      exact frattiniLayerField_le_succ _ _ _ l j _ hi
    · filter_upwards [hw, hC] with i hi hc
      show layerDegree₂ (k i) (L i) (A i) l (j + 1) (markedPlacesAt S P i) (w i) ≤ N1 * C
      rw [layerDegree_succ_eq_finrank_mul _ _ _ l j _ (w i) hi]
      exact Nat.mul_le_mul (hF1 i).2 hc
  have hH : GaloisGermHypotheses (U := U) (fun i => frattiniLayerSuccExtension (k i) (L i) (A i) l j (markedPlacesAt S P i))
      (fun i => layerDegree₂ (k i) (L i) (A i) l (j + 1) (markedPlacesAt S P i)) d R ys' R0 F0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hd] with i hi
      exact ⟨(hF1 i).1, isGalois_frattiniLayerSuccExtension _ _ _ l j _, hi⟩
    · exact Filter.Eventually.of_forall fun i σ y => layerDegree_succ_algEquiv_apply _ _ _ l j _ σ y
    · obtain ⟨C, hC⟩ := hdeg
      refine ⟨C, ?_⟩
      filter_upwards [hC, hys'] with i h1 h2
      intro t
      rw [h2 t]
      exact h1 t
    · filter_upwards [hys, hgen] with i h1 h2
      intro σ hσ
      refine algEquiv_eq_one_of_fixes_layer_generators₂ _ _ _ l j _ (ys i) h1 h2 σ (fun t => ?_)
      have := hσ t
      simp only [ys', dif_pos (h1 t)] at this
      exact this
    · rfl
    · rintro x ⟨w, hw, -, rfl⟩
      refine ⟨w, ?_, rfl⟩
      filter_upwards [hw] with i hi
      exact IntermediateField.mem_bot.2 ⟨⟨w i, hi⟩, rfl⟩
    · rintro w hw ⟨v, hv, ⟨C, hC⟩, hvw⟩
      have hwv := (ultraproduct_mk_eq_mk_iff_of_field w v).1 hvw
      have hw' : ∀ᶠ i in (U : Filter ℕ), w i ∈ FrattiniLayerField (k i) (L i) (A i) l j (markedPlacesAt S P i) := by
        filter_upwards [hw] with i hi
        obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 hi
        rw [← hb]
        exact b.2
      refine ⟨w, hw', ⟨C, ?_⟩, rfl⟩
      filter_upwards [hw', hwv, hC] with i hi he hc
      haveI := (hF1 i).1
      have hpos : 0 < Module.finrank (FrattiniLayerField (k i) (L i) (A i) l j (markedPlacesAt S P i))
          (frattiniLayerSuccExtension (k i) (L i) (A i) l j (markedPlacesAt S P i)) := Module.finrank_pos
      have ht := layerDegree_succ_eq_finrank_mul _ _ _ l j _ (w i) hi
      calc layerDegree₂ (k i) (L i) (A i) l j (markedPlacesAt S P i) (w i)
          ≤ Module.finrank (FrattiniLayerField (k i) (L i) (A i) l j (markedPlacesAt S P i))
              (frattiniLayerSuccExtension (k i) (L i) (A i) l j (markedPlacesAt S P i)) * layerDegree₂ (k i) (L i) (A i) l j (markedPlacesAt S P i) (w i) :=
            Nat.le_mul_of_pos_left _ hpos
        _ = layerDegree₂ (k i) (L i) (A i) l (j + 1) (markedPlacesAt S P i) (w i) := ht.symm
        _ = layerDegree₂ (k i) (L i) (A i) l (j + 1) (markedPlacesAt S P i) (v i) := by rw [he]
        _ ≤ C := hc
  have hG := hGG _ _ _ _ d R ys' R0 F0 hle hH
  have hY : towerUltraproductHom S P U l '' (Set.range fun t => mk U (fun i =>
        ((ys' i t : frattiniLayerSuccExtension (k i) (L i) (A i) l j (markedPlacesAt S P i)) : twT (k i) (L i) (A i) l (markedPlacesAt S P i)))) =
      Set.range fun t => mk U (fun i => ((ys i t : twT (k i) (L i) (A i) l (markedPlacesAt S P i)) : A i)) := by
    rw [← Set.range_comp]
    congr 1
    funext t
    show towerUltraproductHom S P U l (mk U _) = _
    rw [ultraproductMapRingHom_mk]
    refine (ultraproduct_mk_eq_mk_iff_of_field _ _).2 ?_
    filter_upwards [hys'] with i hi
    show (((ys' i t : frattiniLayerSuccExtension (k i) (L i) (A i) l j (markedPlacesAt S P i)) : twT (k i) (L i) (A i) l (markedPlacesAt S P i)) : A i) = _
    rw [hi t]
  have key : towerUltraproductHom S P U l '' (R0 : Set _) =
      (Subfield.closure (towerUltraproductHom S P U l '' (F0 : Set _) ∪
        Set.range fun t => mk U (fun i => ((ys i t : twT (k i) (L i) (A i) l (markedPlacesAt S P i)) : A i))) : Set (UP U A)) := by
    rw [← hY, ← Set.image_union, ← RingHom.map_field_closure, Subfield.coe_map, hG]
  rw [layerBoundedGerms_markedPlaces S P (j + 1), layerBoundedGerms_markedPlaces S P j]
  exact key

end UltralimitFunctionField
end G
end PadicSections
