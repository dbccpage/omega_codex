import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Implications
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.CosetEigenvectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.TruncatedMagnusSeries.Top
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {ρ : H →* MulAut V} {R : ℕ}
  {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}

theorem isDiagonalisableIntEigen_of_untwisted (hB : IsFreeProPContinuousAction p H V ρ b) (hμ : IsMagnusSeries₂ p b μ) {Θ : W0 R 2 → W0 R 2 → ℂ_[p]}
    (hΘ : Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ) (hK : KK p Θ = ⊤) : isDiagonalisableIntEigen p Θ := by
  classical
  obtain ⟨A, hA⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusCoordRepAnyBasis_holds p H V ρ R b hB μ hμ 2
  obtain ⟨Θ', hΘ'⟩ := continuousRep_has_derivative (p := p) (nonemptyWordLe R 2) H A hB.1 hB.2.1 hA.2.2
  obtain ⟨h2a, h2b⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.derivTensorSumAnyBasis_holds p H V ρ R b μ A Θ' ⟨hB, hμ, hA, hΘ'⟩
  have happ := top_bridge p hμ hA hB.2.1 hΘ' hΘ
  have hss : isDiagonalisableIntEigen p Θ' := isDiagonalisableIntEigen_of_letter_span p Θ' h2a h2b (by
    rw [eq_top_iff, ← hK]
    refine Submodule.span_mono ?_
    rintro y ⟨u, k, hu, rfl⟩
    exact ⟨fun j => u (topInc j), k, by rw [happ, hu]; rfl, rfl⟩)
  obtain ⟨N, E, k, hE, hsp⟩ := hss
  have hb := cuspSections_basicProperties_holds p H V ρ _ _ μ hμ
  apply isDiagonalisableIntEigen_of_span_eq_top
  rw [eq_top_iff]
  intro v _
  obtain ⟨t, ht⟩ := hsp fun j => v (topInc j)
  have hv : v = v emptyWord • truncOne + ∑ l, t l • extendZeroEmptyWord p (E l) := by
    refine series_ext_emptyWord_nonempty p (by simp [truncOne, Finset.sum_apply, extendZeroEmptyWord_emptyWord]) fun j => ?_
    have h1 : (topInc j).1 ≠ [] := by
      intro h
      have h2 := j.2.1
      rw [show j.1 = [] from h] at h2
      simp at h2
    simp only [Pi.add_apply, Pi.smul_apply, truncOne, if_neg h1, smul_zero, zero_add, Finset.sum_apply,
      extendZeroEmptyWord_nonempty]
    simpa [Finset.sum_apply] using congrFun ht j
  rw [hv]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, ?_⟩))
    (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k l, ?_⟩))
  · have h2 := hb.2.2.1 2 _ _ _ hΘ 1 (top_near_all p hB.2.1 fun σ => by simp)
    rw [magnusTruncation_one p hμ] at h2
    rw [h2]; simp
  · refine series_ext_emptyWord_nonempty p (by rw [hb.2.1 2 _ _ _ hΘ]; simp [extendZeroEmptyWord_emptyWord]) fun j => ?_
    have h2 := congrFun (happ (extendZeroEmptyWord p (E l))) j
    simp only [extendZeroEmptyWord_nonempty] at h2
    rw [← h2, show (fun j => E l j) = E l from rfl, hE]
    simp [extendZeroEmptyWord_nonempty]

theorem isDiagonalisableIntEigen_of_twisted_derivative (hμ : IsMagnusSeries₂ p b μ) {f : H → V} {Θ0 Θ : W0 R 2 → W0 R 2 → ℂ_[p]}
    (h0 : Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ0) (hs : isDiagonalisableIntEigen p Θ0)
    (h1 : Der p ρ μ 2 f (fun _ => 1) Θ) {u : W0 R 2 → ℂ_[p]} (hu0 : u emptyWord = 1)
    (hu : infiniteMatrixMulVec p Θ u = 0) : isDiagonalisableIntEigen p Θ := by
  obtain ⟨N, E, k, hE, hsp⟩ := hs
  obtain ⟨u', -, hm, -⟩ := exists_truncMul_inverse u hu0
  have hL := derivativeLeibnizRule_holds p H V ρ R b μ hμ 2 _ _ _ Θ Θ0 Θ h1 h0 h1
  refine ⟨N, fun l => truncMul u (E l), k, fun l => ?_, fun v => ?_⟩
  · rw [hL, hu, zero_truncMul, zero_add, hE, truncMul_smul]
  · obtain ⟨t, ht⟩ := hsp (truncMul u' v)
    refine ⟨t, ?_⟩
    have e1 : v = truncMul u (truncMul u' v) := by rw [← truncMul_assoc, hm, truncOne_truncMul]
    rw [e1, ht, truncMul_sum]
    exact Finset.sum_congr rfl fun l _ => truncMul_smul _ _ _

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.CosetEigenvectors
