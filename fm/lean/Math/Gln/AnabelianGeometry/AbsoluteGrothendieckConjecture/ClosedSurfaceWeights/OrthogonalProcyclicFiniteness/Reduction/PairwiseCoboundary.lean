import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.SingleClassCrossedMaps

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def pairwiseRestrictionH1Zero : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ (i j : Fin k) (u : F → measureModP p (F ⧸ Cyc (c i))), isCrossedMeasureMap p u →
      ∃ m : measureModP p (F ⧸ Cyc (c i)), ∀ x ∈ Cyc (c j), u x = measureCoboundary p m x

theorem crossed_measureRes {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ}
    (c : Fin k → F) (i : Fin k) (u : F → measureModP p (procyclicCosetSpace c)) (hu : isCrossedMeasureMap p u) :
    isCrossedMeasureMap p (fun x => edgeMeasureRestrict p c i (u x)) :=
  ⟨fun x y => by simp only [hu.1 x y, edgeMeasureRestrict_add, measureRes_measureSmul], fun f => hu.2 (edgeZeroExtension p c i f)⟩

theorem crossedMap_restriction_of_pairwiseRestrictionH1Zero (h1 : pairwiseRestrictionH1Zero p) : cocyclePartsCoboundaryOnProcyclic p := by
  intro F _ _ _ _ _ _ g a b k c H d hd
  have hm : ∀ j i, ∃ m : measureModP p (F ⧸ Cyc (c i)), ∀ x ∈ Cyc (c j), edgeMeasureRestrict p c i (d x) = measureCoboundary p m x :=
    fun j i => h1 F g a b k c H i j _ (crossed_measureRes p c i d hd.1)
  choose m hm using hm
  refine ⟨fun j => ∑ i, edgeMeasurePushforward p c i (m j i), fun j x hx => ?_⟩
  rw [edgeMeasure_coboundary_sum, ← sum_push_res p c (d x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hm j i x hx, edgeMeasurePushforward_coboundary]
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
