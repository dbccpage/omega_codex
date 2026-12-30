import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.OrderOneVanishingShort
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.FamilyStatement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
variable (p : ℕ) [Fact p.Prime]

theorem familyVanishingWithoutRank_of_short (hO : OrderOneCellMassBound p) (hP1 : P1_Cut p) (hS : S_Cut p) (hCL : NonEigenvectorSetOpen p) :
    FamilyVanishingWithoutRank p := by
  intro F _ _ _ _ _ _ I φ χ Q j hφ hP hχ hV hconj f hf
  have h1 : HasOrderOneGrowthAtPrimitive p Q j := hP1 hO F Q j (fun V hVo =>
    ⟨(hV V hVo).1, (hV V hVo).2.1, (hV V hVo).2.2.1, (hV V hVo).2.2.2.1⟩) hconj
  apply dist_eq_zero_of_local_vanishing p Q hP (fun V hVo => (hV V hVo).1) f
  intro d hd
  have hdZ : ∃ a, d ∉ EigenclassElements p (φ a) := by
    by_contra hn
    push_neg at hn
    exact hd (hf d hn)
  obtain ⟨a, hdZ⟩ := hdZ
  have hTH : Top2Hyp p (φ a) (χ a) Q j :=
    ⟨hφ a, hP, hχ a, fun V hVo => ⟨(hV V hVo).1, (hV V hVo).2.1, (hV V hVo).2.2.1,
      (hV V hVo).2.2.2.1, ((hV V hVo).2.2.2.2 a).1, ((hV V hVo).2.2.2.2 a).2⟩, hconj⟩
  exact g5_van_of_short p (non_eigenvectors_open_of_powerNearlyFixesHoms p hCL) hS hTH h1 d hdZ

end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
