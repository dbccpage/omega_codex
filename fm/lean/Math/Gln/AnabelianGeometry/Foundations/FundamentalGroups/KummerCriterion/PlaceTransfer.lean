import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.LimitValues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.GeneralStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.PicardCounts
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.BoundedUniformizer
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Closed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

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

theorem placeTransfer_of_limitLayerGenusOfGermsGeneral (hGen : LimitLayerGenusOfGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LimitOrderDvdTransferGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro _hPA hyp J hJ s P hP j hL x xi hxiM _hxiN hxJ hx0
  have hyp0 := hyp
  obtain ⟨hStd, -, -, hCI, hl, hl0, hA, -, hR, hio, -, hplE, -, -⟩ := hyp0
  obtain ⟨gM, hg1, -⟩ := hGen hyp J hJ s P hP j hL
  have hfin : ∀ i, (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)).Finite := fun i =>
    (Set.finite_range _).union (Set.finite_range _)
  have hr : ∀ {X : Type} {m : ℕ} (f : Fin m → X), (Set.range f).ncard ≤ m := fun f => by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
  obtain ⟨N2, hN2⟩ := uniformLayerBounds_holds g l (n + s) j hl
  have hFFi : ∀ i, IsFunField (k i) (layerFamily (A := A) (l := l) S P j i) := fun i =>
    genRigFun (k i) (L i) _ (hStd i).1 (hStd i).2.1 _
      (hN2 (k i) (L i) (A i) _ (hStd i).1 (hStd i).2.1 (hStd i).2.2 (hCI i) (hA i).1 (hA i).2 (hl0 i) (hfin i)
        ((Set.ncard_union_le _ _).trans (add_le_add (hr _) (hr _)))).1
  have hAE : EventualGenusHypotheses (k := k) (L := layerFamily (A := A) (l := l) S P j) U gM :=
    ⟨fun i => ⟨(hStd i).1, hFFi i⟩, hg1⟩
  obtain ⟨S', pl', hS', hA2, hA3, -, -, -⟩ :=
    ultralimitFunFieldAE_holds U (k := k) (L := layerFamily (A := A) (l := l) S P j) gM hAE
  obtain ⟨e, he⟩ := exists_identification_of_limitLayerImage S P j Sf pl As J hL S' hS'
  classical
  let xi' : ∀ i, layerFamily (A := A) (l := l) S P j i := fun i =>
    if h : xi i ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) then ⟨xi i, h⟩ else 0
  have hxi' : ∀ i (h : xi i ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))),
      xi' i = ⟨xi i, h⟩ := fun i h => dif_pos h
  have hex : mk U xi' = (e x : UP U (layerFamily (A := A) (l := l) S P j)) := by
    apply (layerUltraproductHom (U := U) S P j).injective
    rw [he, hxJ, layerUltraproductHom_mk]
    refine ultraproduct_mk_eq_mk_iff₂.2 ?_
    filter_upwards [hxiM] with i h
    rw [hxi' i h]
    rfl
  have eq_zero_of_refineMap_eq_zero_of_cocycle : e x ≠ 0 := (map_ne_zero e).2 hx0
  have hxi0 : ∀ᶠ i in (U : Filter ℕ), xi' i ≠ 0 := by
    have hm : mk U xi' ≠ 0 := fun h => eq_zero_of_refineMap_eq_zero_of_cocycle (Subtype.ext (hex.symm.trans h))
    by_contra h
    rw [← Ultrafilter.eventually_not] at h
    simp only [not_not] at h
    exact hm ((Ideal.Quotient.eq_zero_iff_mem).2 h)
  have hRHS : (∀ᶠ i in (U : Filter ℕ),
      ∃ h : xi i ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
        OrderDvdOffPlaces (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) ⟨xi i, h⟩) ↔
      ∀ᶠ i in (U : Filter ℕ), OrderDvdOffPlaces (k i) (L i) (A i) l j
        (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) (xi' i) := by
    constructor
    · intro H
      filter_upwards [H] with i hi
      obtain ⟨h, hd⟩ := hi
      rw [hxi' i h]
      exact hd
    · intro H
      filter_upwards [H, hxiM] with i hd h
      exact ⟨h, hxi' i h ▸ hd⟩
  rw [hRHS]
  haveI : IsAlgClosed (UP U k) := ultraproductAlgClosed_U1 U k (fun i => (hStd i).1)
  have hbase := V.CBaseT_base (UP U k) S' hA2.1
  have hbi : ∀ i, _ := fun i => by
    have := (hStd i).1
    exact V.CBaseT_base (k i) (layerFamily (A := A) (l := l) S P j i) (hFFi i)
  have hAl : ∀ i, Algebra.IsAlgebraic (L i) (A i) := fun i => (hA i).2
  constructor
  · intro hD
    by_contra hn
    rw [← Ultrafilter.eventually_not] at hn
    let bad : ∀ i, ValuationSubring (layerFamily (A := A) (l := l) S P j i) → Prop := fun i V =>
      V ≠ ⊤ ∧ (∀ c : k i, algebraMap (L i) (layerFamily (A := A) (l := l) S P j i) (algebraMap (k i) (L i) c) ∈ V) ∧
        ¬ twOverSet (k i) (L i) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) (layerFamily (A := A) (l := l) S P j i) V ∧
        ¬ ∃ h : layerFamily (A := A) (l := l) S P j i, h ≠ 0 ∧ V.valuation (xi' i) = V.valuation h ^ l
    have hbad : ∀ᶠ i in (U : Filter ℕ), ∃ V, bad i V := by
      filter_upwards [hn] with i hi
      by_contra hnot
      apply hi
      intro V h1 h2 h3
      by_contra h4
      exact hnot ⟨V, h1, h2, h3, h4⟩
    have hne : ∀ i, Nonempty (HPlace (k i) (layerFamily (A := A) (l := l) S P j i)) := fun i =>
      @Infinite.nonempty _ (hbi i).2.2.2.2.1
    let W : ∀ i, HPlace (k i) (layerFamily (A := A) (l := l) S P j i) := fun i =>
      if hb : ∃ V, bad i V then ⟨hb.choose, hb.choose_spec.2.1, hb.choose_spec.1⟩ else Classical.choice (hne i)
    have hWbad : ∀ᶠ i in (U : Filter ℕ), bad i (W i).1 := by
      filter_upwards [hbad] with i hb
      have hWi : W i = ⟨hb.choose, hb.choose_spec.2.1, hb.choose_spec.1⟩ := dif_pos hb
      rw [hWi]
      exact hb.choose_spec
    have hcomapNeTop : (pl' W).1.comap e.toRingHom ≠ ⊤ := by
      intro h
      apply (pl' W).2.2
      rw [eq_top_iff]
      intro z _
      have hz : e.symm z ∈ (pl' W).1.comap e.toRingHom := h ▸ (trivial : e.symm z ∈ (⊤ : ValuationSubring _))
      have : e (e.symm z) ∈ (pl' W).1 := hz
      rwa [RingEquiv.apply_symm_apply] at this
    have hContinuous_Ws : ∀ c : UP U k, algebraMap Sf (limitLayerField (l := l) S P j Sf pl As) (algebraMap (UP U k) Sf c) ∈
        (pl' W).1.comap e.toRingHom := fun c =>
      (limitPlace_comap_mem S P j Sf iota pl As J S' e hJ he hS' pl' hA3 hio hR W hAl _).2
        ((pl (layerPlaceTrace S P j W hAl)).2.1 c)
    have hnotOverSet : ¬ twOverSet (UP U k) Sf (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))
        (limitLayerField (l := l) S P j Sf pl As) ((pl' W).1.comap e.toRingHom) := by
      rw [limitPlace_over_iff S P j Sf iota pl As J S' e hJ he hS' pl' hA3 hio hR hplE W hAl]
      intro h
      obtain ⟨i, h1, h2⟩ := (h.and hWbad).exists
      exact h2.2.2.1 h1
    obtain ⟨hh, hh0, hv⟩ := hD _ hcomapNeTop hContinuous_Ws hnotOverSet
    rw [← map_pow, limitLayer_val_comap S P j Sf pl As S' e _ x (hh ^ l) hx0 (pow_ne_zero _ hh0)] at hv
    obtain ⟨hi', hhi⟩ := ultraproduct_exists_mk_eq (U := U) ((e hh : S') : UP U (layerFamily (A := A) (l := l) S P j))
    have hr2 : mk U (fun i => hi' i ^ l) = ((e (hh ^ l) : S') : UP U (layerFamily (A := A) (l := l) S P j)) := by
      rw [map_pow, SubmonoidClass.coe_pow, ← hhi]
      exact map_pow (Ideal.Quotient.mk (eventuallyZeroIdeal U (layerFamily (A := A) (l := l) S P j))) hi' l
    have htr := (limitLayer_val_tr S P j S' hS' pl' hA3 W (e x) (e (hh ^ l)) eq_zero_of_refineMap_eq_zero_of_cocycle
      ((map_ne_zero e).2 (pow_ne_zero _ hh0)) xi' (fun i => hi' i ^ l) hex hr2).1 hv
    have hhi0 : ∀ᶠ i in (U : Filter ℕ), hi' i ≠ 0 := by
      have hm : mk U hi' ≠ 0 := fun h => (map_ne_zero e).2 hh0 (Subtype.ext (hhi.symm.trans h))
      by_contra h
      rw [← Ultrafilter.eventually_not] at h
      simp only [not_not] at h
      exact hm ((Ideal.Quotient.eq_zero_iff_mem).2 h)
    obtain ⟨i, ⟨h1, h2⟩, h3⟩ := ((htr.and hWbad).and hhi0).exists
    exact h2.2.2.2 ⟨hi' i, h3, by rw [h1, map_pow]⟩
  · intro hD Ws hne hc hover
    obtain ⟨W, rfl⟩ := limitLayer_place_surj S P j Sf iota pl As J S' e hJ he pl' hA3 Ws hne hc
    have hWover : ∀ᶠ i in (U : Filter ℕ), ¬ twOverSet (k i) (L i) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))
        (layerFamily (A := A) (l := l) S P j i) (W i).1 := by
      have h := mt (limitPlace_over_iff S P j Sf iota pl As J S' e hJ he hS' pl' hA3 hio hR hplE W hAl).2 hover
      rwa [← Ultrafilter.eventually_not] at h
    let u : ∀ i, layerFamily (A := A) (l := l) S P j i := fun i =>
      if hg : IsGenus (k i) (layerFamily (A := A) (l := l) S P j i) gM then
        ((hasBoundedDegreeUniformizers_of_isGenus (hStd i).1 (hFFi i) hg).2 (W i)).choose
      else ((hbi i).2.1 (W i)).choose
    have hu : ∀ i, IsUnif (W i) (u i) := fun i => by
      by_cases hg : IsGenus (k i) (layerFamily (A := A) (l := l) S P j i) gM
      · have hui : u i = ((hasBoundedDegreeUniformizers_of_isGenus (hStd i).1 (hFFi i) hg).2 (W i)).choose := dif_pos hg
        rw [hui]
        exact ((hasBoundedDegreeUniformizers_of_isGenus (hStd i).1 (hFFi i) hg).2 (W i)).choose_spec.1
      · have hui : u i = ((hbi i).2.1 (W i)).choose := dif_neg hg
        rw [hui]
        exact ((hbi i).2.1 (W i)).choose_spec
    have huN : ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (layerFamily (A := A) (l := l) S P j i) (u i) ≤ (2 * gM + 1).toNat := by
      filter_upwards [hg1] with i hg
      have hui : u i = ((hasBoundedDegreeUniformizers_of_isGenus (hStd i).1 (hFFi i) hg).2 (W i)).choose := dif_pos hg
      have := ((hasBoundedDegreeUniformizers_of_isGenus (hStd i).1 (hFFi i) hg).2 (W i)).choose_spec.2
      rw [hui]
      omega
    let ts : S' := ⟨mk U u, by rw [← SetLike.mem_coe, hS']; exact ⟨u, rfl, _, huN⟩⟩
    have hts : IsUnif (pl' W) ts := uniformizer_limit_place hS' hA3 W ts rfl hu
    have hts0 : ts ≠ 0 := uniformizer_ne_zero₆ hts
    obtain ⟨D, hD'⟩ := hbase.2.2.1 (e x) eq_zero_of_refineMap_eq_zero_of_cocycle
    have hva : (pl' W).1.valuation (e x) = (pl' W).1.valuation (ts ^ D (pl' W)) := by
      rw [map_zpow₀]; exact hD' _ _ hts
    have hr3 : mk U (fun i => u i ^ D (pl' W)) = ((ts ^ D (pl' W) : S') : UP U (layerFamily (A := A) (l := l) S P j)) := by
      rw [intermediateField_ultraproduct_coe_zpow, ultraproduct_mk_zpow]
    have hae := (limitLayer_val_tr S P j S' hS' pl' hA3 W (e x) (ts ^ D (pl' W)) eq_zero_of_refineMap_eq_zero_of_cocycle (zpow_ne_zero _ hts0) xi'
      (fun i => u i ^ D (pl' W)) hex hr3).1 hva
    obtain ⟨i, ⟨h1, h2⟩, h3⟩ := ((hae.and hD).and hWover).exists
    obtain ⟨h, hh0, hvh⟩ := h2 (W i).1 (W i).2.2 (W i).2.1 h3
    obtain ⟨Dh, hDh⟩ := (hbi i).2.2.1 h hh0
    have hu0 : (W i).1.valuation (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (uniformizer_ne_zero₆ (hu i))
    have hpow : (W i).1.valuation (u i) ^ D (pl' W) = (W i).1.valuation (u i) ^ (Dh (W i) * (l : ℤ)) := by
      rw [← map_zpow₀, ← h1, hvh, hDh _ _ (hu i), zpow_mul, zpow_natCast]
    have hal : D (pl' W) = Dh (W i) * (l : ℤ) := zpow_right_injective₀ (zero_lt_iff.2 hu0) (hu i).1.ne hpow
    refine ⟨e.symm (ts ^ Dh (W i)), (map_ne_zero _).2 (zpow_ne_zero _ hts0), ?_⟩
    rw [← map_pow, limitLayer_val_comap S P j Sf pl As S' e _ x _ hx0 (pow_ne_zero _ ((map_ne_zero _).2 (zpow_ne_zero _ hts0))),
      map_pow, RingEquiv.apply_symm_apply, ← zpow_natCast, ← zpow_mul, ← hal]
    exact hva

end UltralimitFunctionField
end G
end PadicSections
