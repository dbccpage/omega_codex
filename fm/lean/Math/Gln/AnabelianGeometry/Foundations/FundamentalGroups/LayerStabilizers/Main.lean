import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.Transfer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.LimitPlaces
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.PicardCounts
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.LayerFunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.PlaceCorrespondence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.LayerFunctionField

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData LimitLayerStabilizers

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem limitLayerPlaceCorrespondence_ofLayerFunctionField (hFF : LayerIsFunctionFieldAlgFinite)
    (hL0 : LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LimitLayerPlaceCorrespondence (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J hemb s P hP N
  obtain ⟨hL0a, d, -, -, gM, hgM, -⟩ := hL0 hyp J hemb s P hP N
  obtain ⟨hStd, -, -, hCI, hl, hl0, hA, -, hR, hio, -, hplE, -, hAs⟩ := hyp
  have hfinS : ∀ i, (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)).Finite := fun i =>
    (Set.finite_range _).union (Set.finite_range _)
  have hStdM : EventualGenusHypotheses (k := k) (L := layerFamily (A := A) (l := l) S P N) U gM :=
    ⟨fun i => ⟨(hStd i).1, hFF (k i) (L i) (A i) l _ (hCI i) (hStd i).1 (hStd i).2.1
      (hA i).1 (hA i).2 hl (hl0 i) (hfinS i) N⟩, hgM⟩
  obtain ⟨S', pl', hS', -, hA3, -⟩ :=
    ultralimitFunFieldAE_holds (k := k) (L := layerFamily (A := A) (l := l) S P N) U gM hStdM
  obtain ⟨e, he⟩ := exists_identification_of_limitLayerImage S P N Sf pl As J hL0a S' hS'

  have hrepM : ∀ (y : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) (hy : y ∈ FrattiniLayerField (UP U k) Sf As l N (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) (yi : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))),
      (∀ᶠ i in (U : Filter ℕ), yi i ∈ FrattiniLayerField (k i) (L i) (A i) l N (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) → J (y : As) = mk U (fun i => (yi i : A i)) →
      ∃ h : ∀ i, layerFamily (A := A) (l := l) S P N i,
        mk U h = ((e ⟨y, hy⟩ : S') : UP U (layerFamily (A := A) (l := l) S P N)) ∧
        ∀ᶠ i in (U : Filter ℕ), ((h i : twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))) = yi i := by
    intro y hy yi hyM hJ
    classical
    let h : ∀ i, layerFamily (A := A) (l := l) S P N i := fun i =>
      if hh : yi i ∈ FrattiniLayerField (k i) (L i) (A i) l N (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) then ⟨yi i, hh⟩ else 0
    have hh : ∀ᶠ i in (U : Filter ℕ), ((h i : twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))) = yi i := by
      filter_upwards [hyM] with i hi
      have : h i = ⟨yi i, hi⟩ := dif_pos hi
      rw [this]
    refine ⟨h, ?_, hh⟩
    apply (layerUltraproductHom (U := U) S P N).injective
    rw [he, layerUltraproductHom_mk]
    show _ = J (y : As)
    rw [hJ]
    refine ultraproduct_mk_eq_mk_iff₂.2 ?_
    filter_upwards [hh] with i hi
    show (((h i : twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))) : A i) = _
    rw [hi]
  have hconst : ∀ c : UP U k, e (algebraMap Sf (limitLayerField (l := l) S P N Sf pl As) (algebraMap (UP U k) Sf c)) =
      algebraMap (UP U k) S' c := by
    intro c
    obtain ⟨ci, rfl⟩ := Ideal.Quotient.mk_surjective c
    apply Subtype.ext
    have hf : iota (algebraMap (UP U k) Sf (mk U ci)) =
        mk U (fun i => algebraMap (k i) (L i) (ci i)) := by
      rw [AlgHom.commutes, ultraproduct_algebraMap_mk]
    rw [limitPlace_rep_alg S P N Sf iota pl As J S' e hemb he _ _ hf]
    show _ = algebraMap (UP U k) (UP U (layerFamily (A := A) (l := l) S P N)) (mk U ci)
    rw [ultraproduct_algebraMap_mk]
    rfl

  have hTalg : Algebra.IsAlgebraic (FrattiniLayerField (UP U k) Sf As l N (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) := by
    have h1 : Algebra.IsAlgebraic Sf (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) :=
      Algebra.IsAlgebraic.of_injective (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))).val Subtype.val_injective
    exact Algebra.IsAlgebraic.tower_top (K := Sf) _
  have hRp : ∀ Ws : towerPlace (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
      ∃ R : HPlace (UP U k) S', ∀ x : limitLayerField (l := l) S P N Sf pl As, e x ∈ R.1 ↔ (x : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) ∈ Ws.1 := by
    intro Ws
    refine ⟨⟨(Ws.1.comap (algebraMap (limitLayerField (l := l) S P N Sf pl As) (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))))).comap e.symm.toRingHom, fun c => ?_, ?_⟩,
      fun x => ?_⟩
    · show algebraMap (limitLayerField (l := l) S P N Sf pl As) (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) (e.symm (algebraMap (UP U k) S' c)) ∈ Ws.1
      rw [← hconst c, RingEquiv.symm_apply_apply]
      exact Ws.2.2 c
    · intro htop
      apply valuationSubring_comap_ne_top_of_isAlgebraic₅ (F := limitLayerField (l := l) S P N Sf pl As) Ws.1 Ws.2.1
      ext z
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have h2 : e z ∈ (Ws.1.comap (algebraMap (limitLayerField (l := l) S P N Sf pl As) (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))))).comap e.symm.toRingHom := by
        rw [htop]; trivial
      have h3 : algebraMap (limitLayerField (l := l) S P N Sf pl As) (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) (e.symm (e z)) ∈ Ws.1 := h2
      rw [RingEquiv.symm_apply_apply] at h3
      exact h3
    · show algebraMap (limitLayerField (l := l) S P N Sf pl As) (twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) (e.symm (e x)) ∈ Ws.1 ↔ _
      rw [RingEquiv.symm_apply_apply]
      rfl

  have hAalg : ∀ i, Algebra.IsAlgebraic (L i) (A i) := fun i => (hA i).2
  have hKM : ∀ i (c : k i), algebraMap (k i) (layerFamily (A := A) (l := l) S P N i) c =
      algebraMap (L i) (FrattiniLayerField (k i) (L i) (A i) l N (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (algebraMap (k i) (L i) c) := fun _ _ => rfl
  have hrep : ∀ y : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))), y ∈ FrattiniLayerField (UP U k) Sf As l N (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) → ∃ yi, IsRepL (l := l) S As J P N (y : As) yi := by
    intro y hy
    have hx : J (y : As) ∈ J '' {y : As | ∃ h : y ∈ twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
        (⟨y, h⟩ : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) ∈ FrattiniLayerField (UP U k) Sf As l N (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))} := ⟨y, ⟨y.2, hy⟩, rfl⟩
    rw [hL0a] at hx
    obtain ⟨yi, h1, h2, h3⟩ := hx
    exact ⟨yi, h1, h2, h3⟩
  refine ⟨fun Ws => ?_, fun W' W'' hWW => ?_⟩
  · obtain ⟨R, hRm⟩ := hRp Ws
    obtain ⟨Wm, hWm⟩ := hA3.2.1 R
    choose Wi hWi using fun i => exists_tower_place_over_layer_place (K := k i) (F := L i) (E := A i) (l := l)
      (S := FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) N (hKM i) (Wm i)
    refine ⟨Wi, fun Vf hV => ?_, fun y hy yi hyi => ?_⟩
    · have hres : pl (layerPlaceTrace S P N Wm hAalg) = pl Vf := by
        apply Subtype.ext
        ext t
        rw [← limitPlace_comap_mem S P N Sf iota pl As J S' e hemb he hS' pl' hA3 hio hR Wm hAalg t, hWm,
          hRm, ← hV]
        rfl
      filter_upwards [(hplE _ _).1 hres] with i hi
      rw [← hi]
      show _ = (Wm i).1.comap _
      rw [← hWi i, ValuationSubring.comap_comap]
      rfl
    · obtain ⟨h, hmk, hh⟩ := hrepM y hy yi hyi.1 hyi.2.2
      rw [← hRm ⟨y, hy⟩, ← hWm, mem_limitPlace_iff hS' hA3 Wm _ hmk]
      constructor
      · intro h1
        filter_upwards [h1, hh] with i h2 h3
        rw [← hWi i] at h2
        rw [← h3]
        exact h2
      · intro h1
        filter_upwards [h1, hh] with i h2 h3
        rw [← h3] at h2
        rw [← hWi i]
        exact h2
  · have hTi : ∀ i, Algebra.IsAlgebraic (FrattiniLayerField (k i) (L i) (A i) l N (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) := by
      intro i
      have h1 : Algebra.IsAlgebraic (L i) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) :=
        by
          have := hAalg i
          exact Algebra.IsAlgebraic.of_injective (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))).val Subtype.val_injective
      exact Algebra.IsAlgebraic.tower_top (K := L i) _
    let res : (∀ i, towerPlace (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) →
        ∀ i, HPlace (k i) (layerFamily (A := A) (l := l) S P N i) := fun W i =>
      ⟨(W i).1.comap (algebraMap (FrattiniLayerField (k i) (L i) (A i) l N (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))), fun c => (W i).2.2 c,
        valuationSubring_comap_ne_top_of_isAlgebraic₅ (F := FrattiniLayerField (k i) (L i) (A i) l N (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) _ (W i).2.1⟩
    have hmemr : ∀ (W : ∀ i, towerPlace (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))
        (y : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) (hy : y ∈ FrattiniLayerField (UP U k) Sf As l N (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) (yi : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))),
        IsRepL (l := l) S As J P N (y : As) yi →
        (e ⟨y, hy⟩ ∈ (pl' (res W)).1 ↔ ∀ᶠ i in (U : Filter ℕ), yi i ∈ (W i).1) := by
      intro W y hy yi hyi
      obtain ⟨h, hmk, hh⟩ := hrepM y hy yi hyi.1 hyi.2.2
      rw [mem_limitPlace_iff hS' hA3 (res W) _ hmk]
      constructor
      · intro h1
        filter_upwards [h1, hh] with i h2 h3
        rw [← h3]
        exact h2
      · intro h1
        filter_upwards [h1, hh] with i h2 h3
        rw [← h3] at h2
        exact h2
    have heq : pl' (res W') = pl' (res W'') := by
      apply Subtype.ext
      ext x
      obtain ⟨z, rfl⟩ := e.surjective x
      obtain ⟨yi, hyi⟩ := hrep z.1 z.2
      exact (hmemr W' z.1 z.2 yi hyi).trans ((hWW z.1 z.2 yi hyi).trans (hmemr W'' z.1 z.2 yi hyi).symm)
    filter_upwards [(hA3.2.2 _ _).1 heq] with i hi y hy
    exact Iff.of_eq (congrArg (fun R : HPlace (k i) (layerFamily (A := A) (l := l) S P N i) =>
      (⟨y, hy⟩ : layerFamily (A := A) (l := l) S P N i) ∈ R.1) hi)

theorem inducedPreservesStabilizersGeneral_topCycle (hFF : LayerIsFunctionFieldAlgFinite)
    (hL0 : LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    InducedPreservesStabilizersGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As :=
  layerStabilizers_of_place_correspondence S nu ze Sf iota pl As hL0 (limitLayerPlaceCorrespondence_ofLayerFunctionField S nu ze Sf iota pl As hFF hL0)

theorem inducedPreservesStabilizersGeneral_top'
    (hL0 : LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    InducedPreservesStabilizersGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As :=
  inducedPreservesStabilizersGeneral_topCycle S nu ze Sf iota pl As layer_isFunctionField_of_algebraic_over_finite hL0

theorem limitLayerPlaceCorrespondence_of'
    (hL0 : LimitLayerEqGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LimitLayerPlaceCorrespondence (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As :=
  limitLayerPlaceCorrespondence_ofLayerFunctionField S nu ze Sf iota pl As layer_isFunctionField_of_algebraic_over_finite hL0

end UltralimitFunctionField
end G
end PadicSections
