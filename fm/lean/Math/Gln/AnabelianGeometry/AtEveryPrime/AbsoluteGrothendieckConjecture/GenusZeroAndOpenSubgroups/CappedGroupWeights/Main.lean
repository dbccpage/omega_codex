import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main


namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem cusps_malnormal_openSubgroup_atEveryPrime (hp : 2 ≤ p) (hP : ProP p F) (W : Subgroup F) (hW : IsOpen (W : Set F))
    {g' n' : ℕ} (α' β' : Fin g' → W) (y : Fin n' → W) (hM : MarkSys p α' β' y) :
    (∀ e, (y e : F) ≠ 1) ∧ ∀ e e' (s z : F), s ∈ W → z ≠ 1 → z ∈ Cyc (y e : F) →
      s * z * s⁻¹ ∈ Cyc (y e' : F) → e = e' ∧ s ∈ Cyc (y e : F) := by
  have hWc : IsClosed (W : Set F) := W.isClosed_of_isOpen hW
  have : CompactSpace W := isCompact_iff_compactSpace.1 hWc.isCompact
  obtain ⟨h1, -, h3⟩ := cuspDifferenceLowersWeight_holds₂_atEveryPrime p hp W g' n' α' β' y (OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hW) hM
  refine ⟨fun e h => (h1 e).1 (Subtype.ext h), fun e e' s z hs hz hze hsz => ?_⟩
  have hzW : z ∈ W :=
    (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (y e).2) hWc) hze
  let s' : W := ⟨s, hs⟩
  let z' : W := ⟨z, hzW⟩
  obtain ⟨h4, h5⟩ := h3 e e' s' z' (fun h => hz (congrArg Subtype.val h))
    (OpenSubgroupRestriction₂.mem_cyc_of_coe_mem_cyc (y e) z' hze) (OpenSubgroupRestriction₂.mem_cyc_of_coe_mem_cyc (y e') (s' * z' * s'⁻¹) hsz)
  exact ⟨h4, coe_mem_cyc_of_mem_cyc (y e) s' h5⟩

end

end

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
