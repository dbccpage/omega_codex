import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.ClosedCyclicSubgroups
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.DeterminantFactorization
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem procyclic_of_inf_le_cyc_of_pow_mem (hGi : SurfaceSubgroupFirstProperty p) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hSG : IsProPSurfaceGroup₂ p F) {F1 : Subgroup F}
    (hpow : ∀ z : F, z ^ p ∈ F1) {N : Subgroup F} {c1 : F} (h : ∀ z ∈ N, z ∈ F1 → z ∈ Cyc c1) :
    ∃ c : F, N ≤ Cyc c := by
  by_cases h0 : ∃ y ∈ N, y ∈ F1 ∧ y ≠ 1
  · obtain ⟨y, hyN, hyF, hy1⟩ := h0
    obtain ⟨-, c, -, -, hmax⟩ := hGi F hSG y hy1
    have hyc : Cyc c1 ≤ Cyc c := hmax c1 (h y hyN hyF)
    refine ⟨c, fun z hz => ?_⟩
    by_cases hz1 : z = 1
    · rw [hz1]; exact one_mem _
    have hzp : z ^ p ≠ 1 := (hGi F hSG z hz1).1 p (Fact.out : p.Prime).pos
    obtain ⟨-, c'', descentField1, -, hmax''⟩ := hGi F hSG (z ^ p) hzp
    have h1 : z ^ p ∈ Cyc c := hyc (h _ (N.pow_mem hz p) (hpow z))
    have h2 : Cyc c ≤ Cyc c'' := hmax'' c h1
    have h3 : Cyc c'' ≤ Cyc c := hmax c'' (h2 (hyc (h y hyN hyF)))
    have hzc : z ∈ Cyc c'' := by
      rw [← descentField1]
      refine Subgroup.mem_centralizer_iff.mpr (fun w hw => ?_)
      rw [Set.mem_singleton_iff] at hw
      rw [hw, ← pow_succ, pow_succ']
    exact h3 hzc
  · push Not at h0
    refine ⟨1, fun z hz => ?_⟩
    by_cases hz1 : z = 1
    · rw [hz1]; exact one_mem _
    exfalso
    exact (hGi F hSG z hz1).1 p (Fact.out : p.Prime).pos (h0 _ (N.pow_mem hz p) (hpow z))

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
