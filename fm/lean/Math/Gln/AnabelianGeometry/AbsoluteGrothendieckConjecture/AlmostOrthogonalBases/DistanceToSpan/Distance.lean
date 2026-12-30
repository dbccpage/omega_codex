import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.HadamardCramerBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.DistanceToSpan.LowerBound

namespace AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def positiveDistanceToSpan : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (n : ℕ), S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (q k : ℕ) (b : Fin k → Fin q → S.Ainf) (v : Fin q → S.Ainf),
      (∀ j a, b j a ∈ S.A n ⊤) → (∀ a, v a ∈ S.A n ⊤) →
      (∃ R : Fin (k + 1) → Fin q,
        (Matrix.of fun (a c : Fin (k + 1)) =>
          (Fin.snoc (α := fun _ => Fin q → S.Ainf) b v c) (R a)).det ≠ 0) →
      ∀ t : ℝ, 1 < t → ∃ δ : ℝ, 0 < δ ∧
        (∀ d ∈ S.A n ⊤, ∀ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) →
          δ * S.snorm d ≤ vectorSpectralNorm S (d • v - ∑ j, g j • b j)) ∧
        ∃ d ∈ S.A n ⊤, d ≠ 0 ∧ ∃ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) ∧
          vectorSpectralNorm S (d • v - ∑ j, g j • b j) ≤ t * δ * S.snorm d

theorem positiveDistanceToSpan_holds : positiveDistanceToSpan := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW n hT q k b v hb hv hR t ht
  obtain ⟨R, hR⟩ := hR
  have hK := (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S) hW ⊤ isClosed_univ le_top n hT
  have hRM : (borderedSubmatrix S b v R).det ≠ 0 := hR
  have hMm := borderedSubmatrix_mem S b v R hb hv
  have hdet : (borderedSubmatrix S b v R).det ∈ S.A n ⊤ := by
    rw [Matrix.det_apply]
    refine Subring.sum_mem _ fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]; exact Subring.prod_mem _ fun i _ => hMm _ _
    · rw [h, Units.neg_smul, one_smul]; exact neg_mem (Subring.prod_mem _ fun i _ => hMm _ _)
  have hspos : ∀ d ∈ S.A n ⊤, d ≠ 0 → 0 < S.snorm d := fun d hd hd0 =>
    lt_of_le_of_ne (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S d) fun h => hd0 (hK.2.2 d hd h.symm)
  have hsD : 0 < S.snorm (borderedSubmatrix S b v R).det := hspos _ hdet hRM
  have hP0 : 0 ≤ ∏ i ∈ Finset.univ.erase (Fin.last k),
      AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.columnNorm S (borderedSubmatrix S b v R) i :=
    Finset.prod_nonneg fun i _ => AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.columnNorm_nonneg S _ i
  have hPpos : 0 < ∏ i ∈ Finset.univ.erase (Fin.last k),
      AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.columnNorm S (borderedSubmatrix S b v R) i := by
    have hH := AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.snorm_det_le_prod_columnNorm_hadamard S n (borderedSubmatrix S b v R) hMm
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.last k))] at hH
    rcases hP0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hH; linarith
  have hlow : ∀ d ∈ S.A n ⊤, ∀ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) →
      S.snorm (borderedSubmatrix S b v R).det / (∏ i ∈ Finset.univ.erase (Fin.last k),
        AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.columnNorm S (borderedSubmatrix S b v R) i) * S.snorm d ≤
        vectorSpectralNorm S (d • v - ∑ j, g j • b j) := by
    intro d hd g hg
    have h := snorm_mul_borderedMinor_le_prod_columnNorm S hW n hT b v R hb hv d hd g hg
    rw [div_mul_eq_mul_div, div_le_iff₀ hPpos]
    linarith
  set Tset : Set ℝ := {x | ∃ d ∈ S.A n ⊤, d ≠ 0 ∧ ∃ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) ∧
    x = vectorSpectralNorm S (d • v - ∑ j, g j • b j) / S.snorm d} with hTset
  have hne : Tset.Nonempty :=
    ⟨_, (borderedSubmatrix S b v R).det, hdet, hRM, fun _ => 0, fun _ => zero_mem _, rfl⟩
  have hbdd : BddBelow Tset := by
    refine ⟨0, ?_⟩
    rintro x ⟨d, hd, hd0, g, hg, rfl⟩
    exact div_nonneg (vectorSpectralNorm_nonneg₂ S _) (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S d)
  have hδ0 : S.snorm (borderedSubmatrix S b v R).det / (∏ i ∈ Finset.univ.erase (Fin.last k),
      AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.columnNorm S (borderedSubmatrix S b v R) i) ≤ sInf Tset := by
    refine le_csInf hne ?_
    rintro x ⟨d, hd, hd0, g, hg, rfl⟩
    rw [le_div_iff₀ (hspos d hd hd0)]
    exact hlow d hd g hg
  have hδ : 0 < sInf Tset := lt_of_lt_of_le (div_pos hsD hPpos) hδ0
  refine ⟨sInf Tset, hδ, ?_, ?_⟩
  · intro d hd g hg
    by_cases hd0 : d = 0
    · subst hd0
      rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero S, mul_zero]
      exact vectorSpectralNorm_nonneg₂ S _
    · have h := csInf_le hbdd ⟨d, hd, hd0, g, hg, rfl⟩
      rwa [le_div_iff₀ (hspos d hd hd0)] at h
  · have hlt : sInf Tset < t * sInf Tset := by nlinarith
    obtain ⟨x, ⟨d, hd, hd0, g, hg, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hne hlt
    refine ⟨d, hd, hd0, g, hg, ?_⟩
    rw [div_lt_iff₀ (hspos d hd hd0)] at hx
    exact hx.le

end

end AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance
