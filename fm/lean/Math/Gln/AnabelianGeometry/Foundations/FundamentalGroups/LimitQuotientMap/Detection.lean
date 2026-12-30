import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Induction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

theorem algEquiv_fixes_adjoin_of_fixes₂ {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E)
    (s : Set E) (h : ∀ x ∈ s, σ x = x) : ∀ x ∈ IntermediateField.adjoin F s, σ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem isClosed_frattini_subgroup_series (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    ∀ j, IsClosed (FrattiniFrame.frattiniSeries₂ G l j : Set G)
  | 0 => by rw [FrattiniFrame.frattiniSeries₂]; exact isClosed_univ
  | _ + 1 => by rw [FrattiniFrame.frattiniSeries₂]; exact Subgroup.isClosed_topologicalClosure _

theorem frattini_term_succ_le (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l j : ℕ) :
    FrattiniFrame.frattiniSeries₂ G l (j + 1) ≤ FrattiniFrame.frattiniSeries₂ G l j := by
  have hc := isClosed_frattini_subgroup_series G l j
  rw [FrattiniFrame.frattiniSeries₂]
  refine Subgroup.topologicalClosure_minimal _ ?_ hc
  refine Subgroup.normalClosure_le_normal ?_
  rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc', rfl⟩)
  · exact Subgroup.pow_mem _ hy l
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hc') (Subgroup.inv_mem _ ha))
      (Subgroup.inv_mem _ hc')

theorem frattini_term_le_of_le (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ)
    {j m : ℕ} (h : j ≤ m) : FrattiniFrame.frattiniSeries₂ G l m ≤ FrattiniFrame.frattiniSeries₂ G l j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (frattini_term_succ_le G l _).trans ih

theorem mem_frattiniLayerField_congr_places {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    (l j : ℕ) {T T' : Set (HPlace K F)} (e : T = T') (x : E) (h : x ∈ twT K F E l T)
    (h' : x ∈ twT K F E l T') :
    (⟨x, h⟩ : twT K F E l T) ∈ FrattiniLayerField K F E l j T ↔ (⟨x, h'⟩ : twT K F E l T') ∈ FrattiniLayerField K F E l j T' := by
  subst e; rfl

theorem layerDegree_congr_places {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    (l j : ℕ) {T T' : Set (HPlace K F)} (e : T = T') (x : E) (h : x ∈ twT K F E l T)
    (h' : x ∈ twT K F E l T') :
    layerDegree₂ K F E l j T ⟨x, h⟩ = layerDegree₂ K F E l j T' ⟨x, h'⟩ := by
  subst e; rfl

theorem frattini_layer_mono {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    (l : ℕ) (T : Set (HPlace K F)) {j m : ℕ} (h : j ≤ m) :
    FrattiniLayerField K F E l j T ≤ FrattiniLayerField K F E l m T := fun _ hx =>
  (IntermediateField.mem_fixedField_iff _ _).2 fun f hf =>
    (IntermediateField.mem_fixedField_iff _ _).1 hx f (frattini_term_le_of_le _ l h hf)

theorem mem_frattini_of_fixes_layer {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    (l j : ℕ) (T : Set (HPlace K F)) (a : towerGaloisGroup₂ K F E l T)
    (h : ∀ x ∈ FrattiniLayerField K F E l j T, a x = x) : a ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l T) l j := by
  have := isGalois_proLTower K F E l T
  have hc := InfiniteGalois.fixingSubgroup_fixedField
    (⟨FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l T) l j, isClosed_frattini_subgroup_series _ l j⟩ : ClosedSubgroup (towerGaloisGroup₂ K F E l T))
  have h2 : a ∈ (IntermediateField.fixedField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l T) l j)).fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 h
  have hc' : (IntermediateField.fixedField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l T) l j)).fixingSubgroup =
      FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l T) l j := hc
  rw [hc'] at h2
  exact h2

theorem eventually_eq_of_ultraproduct_mk_eq {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ i, CommRing (R i)] (f g : ∀ i, R i)
    (h : mk U f = mk U g) : ∀ᶠ i in (U : Filter ℕ), f i = g i := by
  have h1 : f - g ∈ eventuallyZeroIdeal U R := Ideal.Quotient.eq.1 h
  have h2 : ∀ᶠ i in (U : Filter ℕ), (f - g) i = 0 := h1
  filter_upwards [h2] with i hi
  exact sub_eq_zero.1 hi

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem germsDetectFrattiniGeneral_holds (h0 : LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hK2 : UniformLayerBounds) :
    GermsDetectFrattiniGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J hJ a ha
  obtain ⟨hStd, -, -, hCI, hl, hl0, hA, hS, -⟩ := id hyp
  let P0 : Fin 0 → ∀ i, HPlace (k i) (L i) := fun t => t.elim0
  have hP0 : ∀ i, Function.Injective (fun a => P0 a i) ∧ ∀ a c, P0 a i ≠ S c i :=
    fun _ => ⟨fun t => t.elim0, fun t => t.elim0⟩
  have eI : ∀ i, FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P0 a i) = Set.range fun c => S c i := by
    intro i; ext x; simp [FrattiniFrame.labelledPlaces, Set.range_eq_empty]
  have eS : FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P0 a)) = Sst S Sf pl := by
    ext x; simp [FrattiniFrame.labelledPlaces, Sst, Set.range_eq_empty]
  have key : ∀ j, j ≤ m → ∀ᶠ i in (U : Filter ℕ),
      ∀ x ∈ FrattiniLayerField (k i) (L i) (A i) l j (Set.range fun c => S c i), a i x = x := by
    intro j
    induction j with
    | zero =>
      intro _
      refine Filter.Eventually.of_forall fun i x hx => ?_
      exact (IntermediateField.mem_fixedField_iff _ _).1 hx (a i)
        (by rw [FrattiniFrame.frattiniSeries₂]; exact Subgroup.mem_top _)
    | succ j ih =>
      intro hj
      obtain ⟨N, hN⟩ := hK2 g l n j hl
      have hi : ∀ i, ∃ ys : Fin N → twT (k i) (L i) (A i) l (Set.range fun c => S c i),
          (∀ t, ys t ^ l ∈ FrattiniLayerField (k i) (L i) (A i) l j (Set.range fun c => S c i) ∧
            layerDegree₂ (k i) (L i) (A i) l j (Set.range fun c => S c i) (ys t ^ l) ≤ N ∧
            layerDegree₂ (k i) (L i) (A i) l (j + 1) (Set.range fun c => S c i) (ys t) ≤ N) ∧
          FrattiniLayerField (k i) (L i) (A i) l (j + 1) (Set.range fun c => S c i) =
            IntermediateField.adjoin (L i)
              ((FrattiniLayerField (k i) (L i) (A i) l j (Set.range fun c => S c i) :
                Set (twT (k i) (L i) (A i) l (Set.range fun c => S c i))) ∪ Set.range ys) := by
        intro i
        have hcard : (Set.range fun c => S c i).ncard ≤ n := by
          rw [Set.ncard_range_of_injective (hS i).1, Nat.card_eq_fintype_card, Fintype.card_fin]
        exact (hN (k i) (L i) (A i) (Set.range fun c => S c i) (hStd i).1 (hStd i).2.1 (hStd i).2.2
          (hCI i) (hA i).1 (hA i).2 (hl0 i) (Set.finite_range _) hcard).2.2.2
      choose ys hys using hi
      have hgen : ∀ t : Fin N, ∀ᶠ i in (U : Filter ℕ), a i (ys i t) = ys i t := by
        intro t
        have hmem : ∀ i, ys i t ∈ FrattiniLayerField (k i) (L i) (A i) l (j + 1) (Set.range fun c => S c i) := by
          intro i
          rw [(hys i).2]
          exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨t, rfl⟩)
        let yi : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P0 a i)) :=
          fun i => ⟨(ys i t : A i), by rw [eI i]; exact (ys i t).2⟩
        have hx : mk U (fun i => (ys i t : A i)) ∈ J '' {y : As | ∃ h : y ∈ twT (UP U k) Sf As l
              (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P0 a))),
            (⟨y, h⟩ : twT (UP U k) Sf As l _) ∈
              FrattiniLayerField (UP U k) Sf As l (j + 1) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P0 a)))} := by
          rw [(h0 hyp J hJ 0 P0 hP0 (j + 1)).1]
          refine ⟨yi, Filter.Eventually.of_forall fun i => ?_,
            ⟨N, Filter.Eventually.of_forall fun i => ?_⟩, rfl⟩
          · exact (mem_frattiniLayerField_congr_places l (j + 1) (eI i) _ _ _).2 (hmem i)
          · rw [layerDegree_congr_places l (j + 1) (eI i) _ _ (ys i t).2]
            exact ((hys i).1 t).2.2
        obtain ⟨y, ⟨hy, hyM⟩, hJy⟩ := hx
        have hy' : y ∈ twT (UP U k) Sf As l (Sst S Sf pl) := by rw [← eS]; exact hy
        have hyM' := (mem_frattiniLayerField_congr_places l (j + 1) eS y hy hy').1 hyM
        have hyMm : (⟨y, hy'⟩ : twT (UP U k) Sf As l (Sst S Sf pl)) ∈
            FrattiniLayerField (UP U k) Sf As l m (Sst S Sf pl) := frattini_layer_mono l _ hj hyM'
        have hyiM : ∀ᶠ i in (U : Filter ℕ),
            ys i t ∈ FrattiniLayerField (k i) (L i) (A i) l m (Set.range fun c => S c i) :=
          Filter.Eventually.of_forall fun i => frattini_layer_mono l _ hj (hmem i)
        have hfix := ha ⟨y, hy'⟩ (fun i => ys i t) hyMm hyiM hJy
        filter_upwards [eventually_eq_of_ultraproduct_mk_eq _ _ hfix] with i hi
        exact Subtype.ext hi
      filter_upwards [ih (Nat.le_of_succ_le hj), Filter.eventually_all.2 hgen] with i h1 h2
      intro x hx
      rw [(hys i).2] at hx
      refine algEquiv_fixes_adjoin_of_fixes₂ (a i) _ ?_ x hx
      rintro z (hz | ⟨t, rfl⟩)
      · exact h1 z hz
      · exact h2 t
  filter_upwards [key m le_rfl] with i hi
  exact mem_frattini_of_fixes_layer l m _ (a i) hi

end UltralimitFunctionField
end G
end PadicSections
