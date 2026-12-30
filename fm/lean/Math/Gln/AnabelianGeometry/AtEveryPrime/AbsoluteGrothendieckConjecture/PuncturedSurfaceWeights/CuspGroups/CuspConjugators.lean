import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)

theorem cuspConjugatorsInNormalSubgroup_of_markSys_atEveryPrime (hDBL : ExistsSurfaceDouble p) (hp : 2 ≤ p) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)))
    (hP : ProP p F) {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x)
    (hA : isJointlyContinuousAction p H0 F ρ) (hMk : Marked p ρ x)
    (e : Fin n → Multiplicative ℤ_[p] →* F) (he : ∀ c, Continuous (e c))
    (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c) (N : Subgroup F) (hN : N.Normal)
    (hNo : IsOpen (N : Set F)) : cuspConjugatorsInNormalSubgroup p ρ e N := by
  refine grp_loc_core p ρ x hH0 hA hMk ?_ e he he1 N hN hNo
  intro c s hs
  have h1 : x c ≠ 1 := (grp_cusp_max_atEveryPrime p hp hP hM c).1
  have h2 := cusp_malnormal₂_atEveryPrime p hDBL hp hP hM c c s (x c) h1 (grp_self _) (by rw [hs]; exact grp_self _)
  exact h2.2

end

theorem loc_main_of_atEveryPrime (hDBL : ExistsSurfaceDouble p) : LocalPropertyAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hMH e he he1 N hN hNo
  obtain ⟨hG, hM, hMk⟩ := hMH
  exact cuspConjugatorsInNormalSubgroup_of_markSys_atEveryPrime p ρ hDBL hG.1 hG.2.1 hG.2.2.1 hM hG.2.2.2.2.1 hMk e he he1 N hN hNo

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
