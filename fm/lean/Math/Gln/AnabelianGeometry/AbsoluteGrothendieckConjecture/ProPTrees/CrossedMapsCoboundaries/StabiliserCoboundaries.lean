import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.MeasureParts

namespace AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isTreeCrossedMap_apply_eq_zero_of_smul_eq {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ}
    (c : Fin k → F) {V : Type} [TopologicalSpace V] [MulAction F V] (o t : procyclicCosetSpace c → V)
    (hT : isProfiniteTreeModP p c V o t) {v : V} {u : F → measureModP p (procyclicCosetSpace c)} (hu : IsTreeCrossedMap p c o t v u) (g : F)
    (hg : g • v = v) : u g = 0 := by
  ext f
  obtain ⟨A, hA⟩ := hT.2.2.2.2.2.2 f
  rw [hu g f A hA, hg, sub_self]
  rfl

theorem coboundaryOnStabilisers_of_coboundaryFixesVertex (hF : CoboundaryFixesVertex p) : CoboundaryOnStabilisers p := by
  intro F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT hM hN u hu v
  obtain ⟨⟨w, hw, hwc⟩, -⟩ := hF F k c V o t hP hT v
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
  refine ⟨∑ i, (r i * (-(l i)⁻¹)) • measureOrbitPart p c i m2 + m1, fun x hx => ?_⟩
  have hw0 : w x = 0 := isTreeCrossedMap_apply_eq_zero_of_smul_eq p c o t hT hw x hx
  have hd : ∀ s, measureOrbitPart p c s (d x) = (-(l s)⁻¹) • measureCoboundary p (measureOrbitPart p c s m2) x := by
    intro s
    have h3 := hpr s x
    rw [hw0, measurePart_zero] at h3
    have h4 : l s • measureOrbitPart p c s (d x) = - measureCoboundary p (measureOrbitPart p c s m2) x := eq_neg_of_add_eq_zero_left h3.symm
    calc measureOrbitPart p c s (d x) = (l s)⁻¹ • (l s • measureOrbitPart p c s (d x)) := by
          rw [smul_smul, inv_mul_cancel₀ (hl s), one_smul]
      _ = _ := by rw [h4, smul_neg, neg_smul]
  rw [h1 x, measure_coboundary_add, edgeMeasure_coboundary_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd i, measure_coboundary_smul, smul_smul]
end
end AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
