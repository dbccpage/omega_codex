import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.DistanceToSpan.MaxNorm

namespace AbsoluteGrothendieck.UniformSenBounds.Core.PartialSumBound

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def partialSumsBounded : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G)
    (n q k : ℕ) (K : ℝ) (b : Fin k → Fin q → S.Ainf), 0 ≤ K → (∀ j i, b j i ∈ S.A n ⊤) →
    (∀ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) → ∀ j,
      S.snorm (g j) * vectorSpectralNorm S (b j) ≤ K * vectorSpectralNorm S (∑ i, g i • b i)) →
    ∀ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) → ∀ s : Finset (Fin k),
      vectorSpectralNorm S (∑ j ∈ s, g j • b j) ≤ K * vectorSpectralNorm S (∑ j, g j • b j)

theorem partialSumsBounded_holds : partialSumsBounded := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S n q k K b hK hb hao g hg s
  have hB : 0 ≤ K * vectorSpectralNorm S (∑ j, g j • b j) :=
    mul_nonneg hK (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.vectorSpectralNorm_nonneg₂ S _)
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty]
    refine AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.anorm_le S _ hB fun i => ?_
    have h0 : S.snorm (0 : S.Ainf) ≤ 0 :=
      (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tate_snorm_le_qnorm S 0).trans (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.qnorm_zero S).le
    exact (show S.snorm ((0 : Fin q → S.Ainf) i) ≤ 0 from h0).trans hB
  · intro j t hj ih
    rw [Finset.sum_insert hj]
    have hgb : ∀ i, (g j • b j) i ∈ S.A n ⊤ := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact Subring.mul_mem _ (hg j) (hb j i)
    refine (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.anorm_add S hgb
      (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.sum_smul_apply_mem_level S t g b hg hb)).trans (max_le ?_ ih)
    exact (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.anorm_smul S (hg j) (hb j)).trans (hao g hg j)

end

end AbsoluteGrothendieck.UniformSenBounds.Core.PartialSumBound
