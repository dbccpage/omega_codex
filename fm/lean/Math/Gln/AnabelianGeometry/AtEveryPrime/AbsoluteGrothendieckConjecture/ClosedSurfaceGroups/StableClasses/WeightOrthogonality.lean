import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.WeightOrthogonality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.StableClasses
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OrthogonalWeightsDouble AbsoluteGrothendieck.ProPTreeDecomposition

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem weightsOrthogonal_closed_holds_atEveryPrime : WeightsOrthogonalOfSumNeOne₂AtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hC c c' w w' hw hw' hww W hWn hWo g' a' b' hS y y' hy hy' l hl hdual
  obtain ⟨hG, hS0, hH2⟩ := hC
  have hA : isJointlyContinuousAction p H0 F ρ := hG.2.2.2.2.1
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, e, hLS⟩ :=
    AbsoluteGrothendieck.InertiaProjectiveLifting.special_lift_exists p H0 F ρ g a b hG.2.1 hG.2.2.1 hS0 hA hH2
  obtain ⟨H3, hH3o, hH3H0, hK3, h3⟩ := u0_h2_h2g_atEveryPrime p H0 F ρ hG Ph g gen pr ρt e hLS W hWo g' a' b' hS
  obtain ⟨H1, a1, hH1o, hH1H0, -, ha, h1⟩ := hw W hWn hWo y hy
  obtain ⟨H2, a2, hH2o, hH2H0, -, ha2, h2⟩ := hw' W hWn hWo y' hy'
  have hyW' : y' ∈ W := mem_of_isLift hy'
  by_contra hne
  refine tate_false_of_mul_eq_chiZ_of_weights_sum_ne_one p (H0 := H0) (diffQuotientLimitZero_holds_atEveryPrime hG.1) (H := H1 ⊓ H2 ⊓ H3) ?_ ?_ ha ha2 hww ?_
  · simp only [Subgroup.coe_inf]; exact (hH1o.inter hH2o).inter hH3o
  · exact fun z hz => hH1H0 hz.1.1
  intro σ hσ
  obtain ⟨u, hua, hu⟩ := h1 σ hσ.1.1
  obtain ⟨u', hua', hu'⟩ := h2 σ hσ.1.2
  refine ⟨u, u', hua, hua', ?_⟩
  have hφWm : ∀ z ∈ W, ρ σ z ∈ W := fun z hz => (hK3 σ hσ.2 z).2 hz
  have hφh : ∀ l, IsHom p W l → IsHom p W (fun z => l (ρ σ z)) := fun l hl =>
    ⟨hl.1.comp (continuous_action_mulAut p hA σ).continuousOn hφWm, fun z hz z' hz' => by
      simp only [map_mul]; exact hl.2 _ (hφWm z hz) _ (hφWm z' hz')⟩
  have key := mul_sub_cyclotomic_mul_dual_eq_zero p hS (ρ σ) hφWm hφh (χ := cyclotomicCharPadicInt₃ p σ) (Units.ne_zero _) (h3 σ hσ.2) hyW'
    hu hu' hl hdual
  rcases mul_eq_zero.1 key with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hne

theorem cs_bound_atEveryPrime {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hC : ClosedSurfaceGroupHypothesesAtEveryPrime p ρ a b)
    (Q : ℤ → Prop) (hQ : ∀ w w', Q w → Q w' → w + w' ≠ 1) (k : ℕ) (f : Fin k → F)
    (hmax : ∀ j, MaxCyc (f j)) (hwt : ∀ j, ∃ w, Q w ∧ WtC p ρ (f j) w)
    (hnc : ∀ j l, j ≠ l → ¬ ConjCyc (f j) (f l)) : k + 2 ≤ 4 * g := by
  refine AbsoluteGrothendieck.ProcyclicUniformWeights.Top.orthogonalProcyclicFiniteness_holds p F g a b k f hC.1.2.2.1 hC.2.1 hmax hnc
    fun W hWn hWo g' a' b' hS j l y y' hy hy' => ?_
  obtain ⟨w, hQw, hw⟩ := hwt j
  obtain ⟨w', hQw', hw'⟩ := hwt l
  exact weightsOrthogonal_closed_holds_atEveryPrime p H0 F ρ g a b hC _ _ w w' hw hw' (hQ w w' hQw hQw') W hWn hWo g' a' b' hS y y' hy hy'

end

end AbsoluteGrothendieck.ClosedSurfaceGroups.StableClasses
