import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNormProperties

namespace AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem vectorSpectralNorm_nonneg₂ {q : ℕ} (v : Fin q → S.Ainf) : 0 ≤ vectorSpectralNorm S v :=
  Real.iSup_nonneg fun _ => AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S _

theorem le_anorm {q : ℕ} (v : Fin q → S.Ainf) (i : Fin q) :
    S.snorm (v i) ≤ vectorSpectralNorm S v :=
  le_ciSup (Finite.bddAbove_range (fun i => S.snorm (v i))) i

theorem anorm_le {q : ℕ} (v : Fin q → S.Ainf) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, S.snorm (v i) ≤ B) : vectorSpectralNorm S v ≤ B :=
  Real.iSup_le h hB

theorem anorm_add {n q : ℕ} {u v : Fin q → S.Ainf} (hu : ∀ i, u i ∈ S.A n ⊤)
    (hv : ∀ i, v i ∈ S.A n ⊤) :
    vectorSpectralNorm S (u + v) ≤ max (vectorSpectralNorm S u) (vectorSpectralNorm S v) := by
  refine anorm_le S _ (le_max_of_le_left (vectorSpectralNorm_nonneg₂ S u)) fun i => ?_
  refine (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_add S (hu i) (hv i)).trans ?_
  exact max_le_max (le_anorm S u i) (le_anorm S v i)

theorem anorm_smul {n q : ℕ} {c : S.Ainf} (hc : c ∈ S.A n ⊤) {v : Fin q → S.Ainf}
    (hv : ∀ i, v i ∈ S.A n ⊤) : vectorSpectralNorm S (c • v) ≤ S.snorm c * vectorSpectralNorm S v := by
  refine anorm_le S _ (mul_nonneg (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S c)
    (vectorSpectralNorm_nonneg₂ S v)) fun i => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_mul_le S (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n hc)
    (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n (hv i))).trans ?_
  exact mul_le_mul_of_nonneg_left (le_anorm S v i)
    (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S c)

theorem sum_smul_apply_mem_level {n q k : ℕ} (s : Finset (Fin k)) (g : Fin k → S.Ainf)
    (b : Fin k → Fin q → S.Ainf) (hg : ∀ j, g j ∈ S.A n ⊤) (hb : ∀ j i, b j i ∈ S.A n ⊤) :
    ∀ i, (∑ j ∈ s, g j • b j) i ∈ S.A n ⊤ := by
  intro i
  rw [Finset.sum_apply]
  exact Subring.sum_mem _ fun j _ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Subring.mul_mem _ (hg j) (hb j i)

end

end AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance
