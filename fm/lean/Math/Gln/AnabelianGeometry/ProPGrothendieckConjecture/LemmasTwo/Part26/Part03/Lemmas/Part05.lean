import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
theorem fg_holds : FirstProLGroupStatement := by
  classical
  intro p _ g Ω P _ _ _ _ _ _ _ _ _ M h _ gn mc
  obtain ⟨a, b, y, pb⟩ := sq_pre gn mc
  refine ⟨Finset.univ.image a ∪ Finset.univ.image b, fun f => ?_⟩
  exact sq_dn pb (Subgroup.closure _).topologicalClosure (Subgroup.isClosed_topologicalClosure _)
    (fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp)))
    (fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))) (fun i => i.elim0) f
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
