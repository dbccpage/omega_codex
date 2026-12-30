import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.BadValues
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.SpecialFibreReduction
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.ComparisonChartReduction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem comparisonChartWithRoots_holds (h2 : M2) (h6 : M6) : ComparisonChartWithRoots := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε M k₁ r E _ _ p q cc a' i v c₀ c M' x y xc yc u x' y' m p₀ δ T₀ hA hS hk hs hc₀ hff hrel hδ hT₀ hL hMod hL' hR hCb T hgood
  intro t h hav hsame
  refine ⟨k₁, le_rfl, fun k' ρ f R _ P E' _ _ rr S X => ?_⟩
  have hac : IsAlgClosed κ := b.ok.1.2.1
  have hE := specialFibreParamValues_holds h2
  set Cb := {cv : κ | ∃ w : M'.SpecialFibrePlace, (¬ M'.Gd w ∨ ∃ Q, M'.PlaceReducesTo₂ Q w ∧ (x ∉ Q.1 ∨ y ∉ Q.1 ∨ ∃ ι i₀, M'.V w.1 = M.V i₀ ∧ (x' ι i₀ ∉ Q.1 ∨ y' ι i₀ ∉ Q.1))) ∧
    Val w.2 (M'.red w.1 M'.t) cv} with hCbdef
  have hXT : ∀ j, X.w j ∉ T := fun j hj => (X.pl.2.2.2.1 (X.w j)).2 ⟨j, rfl⟩ (hav (X.w j) hj)
  have G := fun j => hgood (X.w j) (hXT j)
  choose wj hwjV hwjOv hwjreg hwjoff using fun j => (G j).2.1
  choose Sj hSj hSjP using fun j => (G j).2.2.1
  let vv : M'.SpecialFibrePlace → κ := fun w => if hh : ∃ cv, Val w.2 (M'.red w.1 M'.t) cv then hh.choose else 0
  have hvv : ∀ w : M'.SpecialFibrePlace, M'.red w.1 M'.t ∈ w.2.1 → Val w.2 (M'.red w.1 M'.t) (vv w) := by
    intro w hw
    have hex : ∃ cv, Val w.2 (M'.red w.1 M'.t) cv :=
      (hE l Ω κ F b M' (Polynomial.X : Polynomial b.O) Polynomial.monic_X (by simp) w).1 hw
    have e : vv w = hex.choose := dif_pos hex
    rw [e]; exact hex.choose_spec
  obtain ⟨cs, hcs⟩ := hCb.infinite_compl.nonempty
  let roots : Finset κ := insert cs ((Finset.univ.image fun j => vv (wj j)) ∪ Finset.univ.biUnion fun j => (Sj j).image vv)
  have hroots : ∀ cv ∈ roots, cv ∉ Cb := by
    intro cv hcv
    simp only [roots, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion] at hcv
    rcases hcv with rfl | ⟨j, rfl⟩ | ⟨j, w, hw, rfl⟩
    · exact hcs
    · exact hwjoff j _ (hvv _ (hwjreg j))
    · exact (hSj j w hw).2 _ (hvv _ (hSj j w hw).1)
  let d : κ → b.O := fun cv => (b.ok.2.1 cv).choose
  have hd : ∀ cv, b.r (d cv) = cv := fun cv => (b.ok.2.1 cv).choose_spec
  set m' : Polynomial b.O := ∏ cv ∈ roots, (Polynomial.X - Polynomial.C (d cv)) with hm'def
  have hm' : m'.Monic := Polynomial.monic_prod_of_monic _ _ fun cv _ => Polynomial.monic_X_sub_C _
  have hdeg : 0 < m'.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun cv _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_pos.2 ⟨cs, Finset.mem_insert_self _ _⟩
  have hev : ∀ cv, (m'.map b.r).eval cv = 0 ↔ cv ∈ roots := by
    intro cv
    simp only [m', Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hd, Finset.prod_eq_zero_iff, sub_eq_zero]
    exact ⟨fun ⟨c', hc', e⟩ => e ▸ hc', fun h => ⟨cv, h, rfl⟩⟩
  obtain ⟨h', hsame'⟩ := h6 l Ω κ F b M' m' hm' hdeg
  have E := fun w => hE l Ω κ F b M' m' hm' hdeg w
  have hpole : ∀ w : M'.SpecialFibrePlace, M'.red w.1 M'.t ∈ w.2.1 → vv w ∈ roots → M'.red w.1 (m'.eval₂ (ArtinSchreierPicard.up b.O) M'.t)⁻¹ ∉ w.2.1 :=
    fun w hw hr hin => ((E w).2.2 _ (hvv w hw)).1 hin ((hev _).2 hr)
  have hpole' : ∀ w : M'.SpecialFibrePlace, M'.red w.1 (m'.eval₂ (ArtinSchreierPicard.up b.O) M'.t)⁻¹ ∉ w.2.1 → M'.red w.1 M'.t ∈ w.2.1 ∧ vv w ∈ roots := by
    intro w hw
    by_cases ht : M'.red w.1 M'.t ∈ w.2.1
    · refine ⟨ht, (hev _).1 ?_⟩
      by_contra hne
      exact hw (((E w).2.2 _ (hvv w ht)).2 hne)
    · exact absurd ((E w).2.1 ht) hw
  refine ⟨(m'.eval₂ (ArtinSchreierPicard.up b.O) M'.t)⁻¹, h', fun w hw => ?_, hsame', fun j => ⟨wj j, hwjV j, hwjOv j, hpole _ (hwjreg j) ?_⟩,
    fun w hw P₁ hP₁ => ?_, fun j P₁ hP₁ ι D' hD' Q' hQ' => ?_, fun j P₁ P₀ hP₁ hP₀ ι D' D₀ hD' hD₀ w'' _ => (G j).2.2.2 P₁ P₀ hP₁ hP₀ ι D' D₀ hD' hD₀ w''⟩
  · by_contra hin
    obtain ⟨ht, hr⟩ := hpole' w hin
    exact hroots _ hr ⟨w, Or.inl hw, hvv w ht⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))
  · obtain ⟨ht, hr⟩ := hpole' w hw
    have hnot := hroots _ hr
    refine ⟨?_, ?_, fun ι i₀ hi₀ => ⟨?_, ?_⟩⟩
    · by_contra hc
      exact hnot ⟨w, Or.inr ⟨P₁, hP₁, Or.inl hc⟩, hvv w ht⟩
    · by_contra hc
      exact hnot ⟨w, Or.inr ⟨P₁, hP₁, Or.inr (Or.inl hc)⟩, hvv w ht⟩
    · by_contra hc
      exact hnot ⟨w, Or.inr ⟨P₁, hP₁, Or.inr (Or.inr ⟨ι, i₀, hi₀, Or.inl hc⟩)⟩, hvv w ht⟩
    · by_contra hc
      exact hnot ⟨w, Or.inr ⟨P₁, hP₁, Or.inr (Or.inr ⟨ι, i₀, hi₀, Or.inr hc⟩)⟩, hvv w ht⟩
  · obtain ⟨P₂, hP₂, w'', hw'', hOv⟩ := hSjP j P₁ hP₁ ι D' hD' Q' hQ'
    refine ⟨P₂, hP₂, w'', hpole _ (hSj j w'' hw'').1 ?_, hOv⟩
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image.2 ⟨w'', hw'', rfl⟩⟩))
theorem comparisonLevelExists_of_almostAllPlaces (hD1 : D1) (hC1 : C1) (hG3 : G3) (hP4 : P4) (h2 : M2) (h3 : M3) (h6 : M6)
    (ha : BadAndPoleValuesFinite) (hb : MatchingPlaceForAlmostAll) (hc : PullbackImagesOverFinitePlaces) (hd : PullbacksEqualDegree) : ComparisonLevelExists :=
  comparisonLevelExists_of_pullbackImages hD1 hC1 hG3 hP4 (pullbackImagesOverPoles_of h3 ha hb hc hd (comparisonChartWithRoots_holds h2 h6))
end PadicSections.G.LocalCurveModels
