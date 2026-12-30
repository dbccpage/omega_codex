import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.MeasureParts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem treeCocycleSpans_holds : TreeCocycleSpans p := by
  intro F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT hM hN v w hw hwc
  refine ⟨hwc, hN v w hw, fun u hu => ?_⟩
  obtain ⟨d, hsp⟩ := crossedMap_eq_sum_parts_add_coboundary p g a b c hP hS hM
  obtain ⟨l, m2, h2⟩ := hsp w hwc
  obtain ⟨r, m1, h1⟩ := hsp u hu
  have hpr : ∀ s x, measureOrbitPart p c s (w x) = l s • measureOrbitPart p c s (d x) + measureCoboundary p (measureOrbitPart p c s m2) x := by
    intro s x
    rw [h2 x, measurePart_add, measurePart_sum, measurePart_coboundary, Finset.sum_eq_single s]
    · rw [measurePart_smul, measurePart_idem]
    · intro j _ hj
      rw [measurePart_smul, measurePart_measurePart_of_ne p c s j hj, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ s) h
  have hl : ∀ s, l s ≠ 0 := by
    intro s h0
    exact hN v w hw s ⟨measureOrbitPart p c s m2, fun x => by rw [hpr s x, h0, zero_smul, zero_add]⟩
  refine ⟨fun i => r i * (l i)⁻¹, ∑ i, (r i * (-(l i)⁻¹)) • measureOrbitPart p c i m2 + m1, fun x => ?_⟩
  have hd : ∀ s, r s • measureOrbitPart p c s (d x) = (r s * (l s)⁻¹) • measureOrbitPart p c s (w x) +
      (r s * (-(l s)⁻¹)) • measureCoboundary p (measureOrbitPart p c s m2) x := by
    intro s
    rw [hpr s x, smul_add, smul_smul, mul_assoc, inv_mul_cancel₀ (hl s), mul_one, add_assoc,
      ← add_smul, mul_neg, add_neg_cancel, zero_smul, add_zero]
  rw [h1 x, measure_coboundary_add, edgeMeasure_coboundary_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd i, measure_coboundary_smul]
end
end AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
