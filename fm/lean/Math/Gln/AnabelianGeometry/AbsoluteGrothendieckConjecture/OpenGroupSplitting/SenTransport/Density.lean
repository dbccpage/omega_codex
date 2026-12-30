import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenEquivariance.Density
namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariance
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R R' g : ℕ}

theorem matrix_eq_zero_of_approximating_family {r : ℝ} (hr0 : 0 < r) (M : Matrix (Fin R') (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (hM : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] g r) (Q : (Fin R → MvPowerSeries (Fin g) ℂ_[p]) → Prop)
    (hQ : ∀ u, Q u → (∀ i, u i ∈ tateAlgebraEqualRadius ℂ_[p] g r) ∧ M.mulVec u = 0)
    (hd : ∀ j : Fin R, ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : Fin k → ℂ_[p])
        (u : Fin k → Fin R → MvPowerSeries (Fin g) ℂ_[p]),
        (∀ l, Q (u l)) ∧ vectorGaussNorm r (fun i => (Pi.single j 1 : Fin R → MvPowerSeries (Fin g) ℂ_[p]) i -
          ∑ l, C (a l) * u l i) < ε) : M = 0 := by
  obtain ⟨B, hB0, hB⟩ := eq_bd hr0 M hM
  have hcol : ∀ j, M.mulVec (Pi.single j 1) = 0 := by
    intro j
    set e : Fin R → MvPowerSeries (Fin g) ℂ_[p] := Pi.single j 1 with he
    have hem : ∀ i, e i ∈ tateAlgebraEqualRadius ℂ_[p] g r := by
      intro i
      rw [he]
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same]; exact Subring.one_mem _
      · rw [Pi.single_eq_of_ne hij]; exact Subring.zero_mem _
    have hsmall : ∀ ε : ℝ, 0 < ε → vectorGaussNorm r (M.mulVec e) ≤ B * ε := by
      intro ε hε
      obtain ⟨k, b, u, hu, hlt⟩ := hd j ε hε
      set s : Fin R → MvPowerSeries (Fin g) ℂ_[p] := fun i => ∑ l, C (b l) * u l i with hs
      have hsm : ∀ i, s i ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i =>
        Subring.sum_mem _ fun l _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _) ((hQ _ (hu l)).1 i)
      have hMs : M.mulVec s = 0 := by
        funext i
        simp only [Matrix.mulVec, dotProduct, hs, Finset.mul_sum, Pi.zero_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        have := congrFun (hQ _ (hu l)).2 i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [show (∑ x, M i x * (C (b l) * u l x)) = C (b l) * ∑ x, M i x * u l x by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring, this, mul_zero]
      have hexm : ∀ i, (e - s) i ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i => by
        rw [Pi.sub_apply]; exact Subring.sub_mem _ (hem i) (hsm i)
      have hMe : M.mulVec e = M.mulVec (e - s) := by
        rw [Matrix.mulVec_sub, hMs, sub_zero]
      rw [hMe]
      exact (hB (e - s) hexm).2.trans (mul_le_mul_of_nonneg_left hlt.le hB0)
    have hzero : vectorGaussNorm r (M.mulVec e) ≤ 0 := by
      by_contra hc
      push Not at hc
      set x := vectorGaussNorm r (M.mulVec e)
      have h := hsmall (x / (2 * (B + 1))) (div_pos hc (by linarith))
      have : B * (x / (2 * (B + 1))) < x := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    funext i
    exact eq_zero_of_polyradiusGaussNorm_nonpos₃ hr0 ((hB e hem).1 i) ((polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans hzero)
  ext i j
  have := congrFun (hcol j) i
  simp only [Matrix.mulVec, dotProduct_single, mul_one, Pi.zero_apply] at this
  rw [this]
  rfl
end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
