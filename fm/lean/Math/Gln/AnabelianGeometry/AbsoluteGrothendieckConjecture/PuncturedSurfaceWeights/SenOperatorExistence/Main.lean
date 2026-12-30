import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.Main

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OpenSubgroupSenOperator
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def existsSenOperator : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    GalHyp p H0 F ρ →
    ∀ V : Subgroup F, IsOpen (V : Set F) →
      ∃ Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p V), ThSpec p ρ V Th

theorem th_exists : existsSenOperator p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hyp V hVo
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd ρ hyp V hVo
  have hD0 := diffQuotientLimitZero_of_ne_two hyp.1
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_basis ρ hyp.2.2.2.2.2 V hVo
  exact ⟨_, AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_spec hD0 ρ V bs w H hH hHH0 hK hw⟩

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OpenSubgroupSenOperator
