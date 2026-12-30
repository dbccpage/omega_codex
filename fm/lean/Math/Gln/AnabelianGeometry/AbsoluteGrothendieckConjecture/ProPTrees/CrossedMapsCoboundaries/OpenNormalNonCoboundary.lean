import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.OpenNormalOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.InvariantMeasuresVanish
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.OpenNormalStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem measureCoboundary_finset_sum {X G : Type} [TopologicalSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X]
    {ι : Type} (s : Finset ι) (μ : ι → measureModP p X) (x : G) :
    measureCoboundary p (∑ i ∈ s, μ i) x = ∑ i ∈ s, measureCoboundary p (μ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    show (0 : measureModP p X) - measureSmul p x 0 = 0
    rw [measureTranslate_zero, sub_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, measure_coboundary_add, ih]

theorem lvlB_of (hF : CoboundaryFixesVertex p) : TreeNoCoboundaryOverOpenNormal p := by
  intro F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT hM hR hN W hWn hWo k' y η hη
  classical
  have := hWn
  refine ⟨lvl_tree p c W y η o t hT hη, ?_⟩
  intro v0 u hu j ⟨m, hm⟩
  obtain ⟨⟨D, hD, hDc⟩, -⟩ := hF F k c V o t hP hT v0
  obtain ⟨s, hs⟩ : ∃ s, (η (baseEdge y j)).1 = s := ⟨_, rfl⟩
  have hA : ∀ w ∈ W, measureMul p (homeomorphPullback₂ p η.symm (edgeOrbitIndicator p y j)) (D w) =
      measureCoboundary p (measureTransport p η.symm m) w := by
    intro w hw
    have e1 : measureTransport p η (measureMul p (homeomorphPullback₂ p η.symm (edgeOrbitIndicator p y j)) (D w)) = measureOrbitPart p y j (u ⟨w, hw⟩) := by
      rw [measureTransport_measureMul, homeomorphPullback_pullback_symm, isTreeCrossedMap_eq_measureTransport p c W y η o t hT hD hu ⟨w, hw⟩]
      rfl
    have e2 := measureTransport_coboundary p η (fun x : W => (x : F)) hη ⟨w, hw⟩ (measureTransport p η.symm m)
    rw [measureTransport_measureTransport_symm] at e2
    apply eq_of_measureTransport_eq p η
    rw [e1, hm ⟨w, hw⟩]
    exact e2.symm
  have hC : ∀ j', (η (baseEdge y j')).1 = s → ∃ m' : measureModP p (procyclicCosetSpace c), ∀ w ∈ W,
      measureMul p (homeomorphPullback₂ p η.symm (edgeOrbitIndicator p y j')) (D w) = measureCoboundary p m' w := by
    intro j' hj'
    obtain ⟨g0, hg0⟩ := exists_smul_symm_fst_eq_iff c W y η hη hWn j j' (hs.trans hj'.symm)
    refine ⟨_, measureMul_eq_coboundary_of_translate p W D hDc.1 _ _ g0 (fun e => ?_) (fun w hw e => ?_) _ hA⟩
    · show (if (η.symm (g0 • e)).1 = j' then (1 : ZMod p) else 0) =
        if (η.symm e).1 = j then 1 else 0
      simp only [hg0 e]
    · show (if (η.symm (w • e)).1 = j' then (1 : ZMod p) else 0) =
        if (η.symm e).1 = j' then 1 else 0
      have h5 : η.symm (w • e) = (⟨w, hw⟩ : W) • η.symm e := by
        rw [Homeomorph.symm_apply_eq, hη, Homeomorph.apply_symm_apply]
      have h6 : (η.symm (w • e)).1 = (η.symm e).1 := by
        rw [h5]
        rfl
      rw [h6]
  choose! mm hmm using hC
  have hW : ∀ w ∈ W, measureOrbitPart p c s (D w) =
      measureCoboundary p (∑ j' ∈ Finset.univ.filter (fun j' => (η (baseEdge y j')).1 = s), mm j') w := by
    intro w hw
    rw [measurePart_eq_mul_indicator, indicator_eq_sum_homeomorphPullback p c W y η hη s, measureMul_sum, measureCoboundary_finset_sum]
    exact Finset.sum_congr rfl fun j' hj' => hmm j' (Finset.mem_filter.1 hj').2 w hw
  obtain ⟨M, hM'⟩ : ∃ M, M = ∑ j' ∈ Finset.univ.filter (fun j' => (η (baseEdge y j')).1 = s), mm j' :=
    ⟨_, rfl⟩
  rw [← hM'] at hW
  have hδ : ∀ x z : F, (measureOrbitPart p c s (D (x * z)) - measureCoboundary p M (x * z)) =
      (measureOrbitPart p c s (D x) - measureCoboundary p M x) + measureSmul p x (measureOrbitPart p c s (D z) - measureCoboundary p M z) := by
    intro x z
    rw [hDc.1, measurePart_add, measurePart_measureTranslate, measure_coboundary_mul, measureSmul_sub]
    abel
  have h0 : ∀ w ∈ W, measureOrbitPart p c s (D w) - measureCoboundary p M w = 0 := fun w hw => by rw [hW w hw, sub_self]
  obtain ⟨t0, ht0, -⟩ := (hR s).1
  apply hN v0 D hD s
  refine ⟨measureOrbitPart p c s M, fun x => ?_⟩
  have h7 := measure_part_eq_zero_of_openNormal_invariant p g a b hP hS c s (hM s) t0 ht0 W hWn hWo _
    (fun w hw => crossedMap_invariant_of_vanish_on_normal p W (fun x => measureOrbitPart p c s (D x) - measureCoboundary p M x) hδ h0 x w hw)
  rw [measurePart_sub, measurePart_idem, measurePart_coboundary] at h7
  exact sub_eq_zero.1 h7

theorem lvl_of' (hF : CoboundaryFixesVertex p) (hA : ClassSpaceOverOpenNormal p) : TreeForOpenNormalSubgroup p := treeForOpenNormalSubgroup_of_classSpace_of_noCoboundary p hA (lvlB_of p hF)
end
end AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
