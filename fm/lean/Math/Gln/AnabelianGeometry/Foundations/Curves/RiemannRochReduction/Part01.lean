import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochReduction.SpanningReductions
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.DimensionSemicontinuity
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DivisorValuation
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.DivisorPushforward

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem leastOrderLiftsFromReduction_holds : PadicSections.G.RiemannRochReductionParts.LeastOrderLiftsFromReduction := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC s u rd rp hs hR D f y hfL hnot x hx τ hτ
  have hF := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base Ω C.F hF
  have hrdL : rd f ∈ B.LSp (Finsupp.mapDomain rp D) := C.reduction_mem_riemannRochSpace_mapDomain hdiv hunif hR f hfL
  have hr0 : rd f ≠ 0 := by
    intro h0; apply hnot; rw [h0]; exact Submodule.zero_mem _
  have hf0 : (f : C.F) ≠ 0 := by
    intro h0; apply hr0
    rw [show f = 0 from Subtype.ext h0, map_zero]
  obtain ⟨Df, hDf⟩ := hdiv _ hf0
  obtain ⟨Dr, hDr⟩ := hdiv _ hr0
  have h7 : Dr = Finsupp.mapDomain rp Df := hR.2.2.2.2.2.2.1 f Df Dr hr0 hDf hDr
  set M : C.Dv := Finsupp.mapDomain rp D with hM
  set Y : C.Dv := M - Finsupp.single y 1 with hY
  have hm1 := (mem_riemannRochSpace_iff_neg_le_div hF hDf D).1 hfL
  have hm2 := (mem_riemannRochSpace_iff_neg_le_div hF hDr M).1 hrdL
  have hm3 : ¬ ∀ V, -Y V ≤ Dr V :=
    fun h => hnot ((mem_riemannRochSpace_iff_neg_le_div hF hDr Y).2 h)
  have hYne : ∀ V, V ≠ y → Y V = M V := by
    intro V hne
    rw [hY, Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]
  have hYy : Y y = M y - 1 := by
    rw [hY, Finsupp.sub_apply, Finsupp.single_eq_same]
  have hyeq : Dr y = -(M y) := by
    by_contra hne
    apply hm3
    intro V
    by_cases hV : V = y
    · subst hV; rw [hYy]; have := hm2 V; omega
    · rw [hYne V hV]; exact hm2 V
  set S : C.Dv := Df + D with hSdef
  have hS : ∀ W, 0 ≤ S W := by
    intro W; have := hm1 W; rw [hSdef, Finsupp.add_apply]; omega
  have hSy : Finsupp.mapDomain rp S y = 0 := by
    rw [hSdef, Finsupp.mapDomain_add, Finsupp.add_apply, ← h7, hyeq, ← hM]
    ring
  rw [mapDomain_divisor_apply_eq_sum_filter] at hSy
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hS i)).1 hSy
  have hSx : S x = 0 := by
    by_cases hxs : x ∈ S.support
    · exact hz x (Finset.mem_filter.2 ⟨hxs, hx⟩)
    · exact Finsupp.notMem_support_iff.1 hxs
  have hdx : Df x = -(D x) := by
    rw [hSdef, Finsupp.add_apply] at hSx; omega
  rw [hDf x τ hτ, hdx]

end PadicSections.G.Mv
