import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.PinnedOperatorCommutation
namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariance
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R R' g : ℕ}

theorem eq_bd {r : ℝ} (hr0 : 0 < r) (M : Matrix (Fin R') (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (hM : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] g r) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ x : Fin R → MvPowerSeries (Fin g) ℂ_[p], (∀ i, x i ∈ tateAlgebraEqualRadius ℂ_[p] g r) →
      (∀ i, M.mulVec x i ∈ tateAlgebraEqualRadius ℂ_[p] g r) ∧
        vectorGaussNorm r (M.mulVec x) ≤ B * vectorGaussNorm r x := by
  have hgn : ∀ f : MvPowerSeries (Fin g) ℂ_[p], 0 ≤ polyradiusGaussNorm (fun _ : Fin g => r) f :=
    fun f => polyradiusGaussNorm_nonneg _ f
  have hB0 : 0 ≤ ∑ i, ∑ j, polyradiusGaussNorm (fun _ : Fin g => r) (M i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hgn _
  have hB : ∀ i j, polyradiusGaussNorm (fun _ : Fin g => r) (M i j) ≤
      ∑ i, ∑ j, polyradiusGaussNorm (fun _ : Fin g => r) (M i j) := by
    intro i j
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hgn (M i j))
      (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => polyradiusGaussNorm (fun _ : Fin g => r) (M i j))
      (fun j _ => hgn _) (Finset.mem_univ j)
  refine ⟨_, hB0, fun x hx => ⟨fun i => ?_, vectorGaussNorm_le_of_forall_le₂ (mul_nonneg hB0 (vectorGaussNorm_nonneg₂ _)) fun i => ?_⟩⟩
  · show (∑ j, M i j * x j) ∈ tateAlgebraEqualRadius ℂ_[p] g r
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hM i j) (hx j)
  · show polyradiusGaussNorm (fun _ : Fin g => r) (∑ j, M i j * x j) ≤ _
    refine der_gauss_sum hr0 _ _ (fun j _ => Subring.mul_mem _ (hM i j) (hx j))
      (mul_nonneg hB0 (vectorGaussNorm_nonneg₂ _)) fun j _ => ?_
    rw [gaussNorm_equalRadius_mul hr0 (hM i j) (hx j)]
    exact mul_le_mul (hB i j) (polyradiusGaussNorm_le_vectorGaussNorm₂ _ j) (hgn _) hB0

theorem eq_dens {r : ℝ} (hr0 : 0 < r) (M : Matrix (Fin R') (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (hM : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] g r) (Q : (Fin R → MvPowerSeries (Fin g) ℂ_[p]) → Prop)
    (hQ : ∀ u, Q u → (∀ i, u i ∈ tateAlgebraEqualRadius ℂ_[p] g r) ∧ M.mulVec u = 0)
    (hd : ∀ v : Fin R → MvPowerSeries (Fin g) ℂ_[p], (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g r) →
      ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : Fin k → ℂ_[p]) (u : Fin k → Fin R → MvPowerSeries (Fin g) ℂ_[p]),
        (∀ l, Q (u l)) ∧ vectorGaussNorm r (fun i => v i - ∑ l, C (a l) * u l i) < ε) : M = 0 := by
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
      obtain ⟨k, b, u, hu, hlt⟩ := hd e hem ε hε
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
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariance
