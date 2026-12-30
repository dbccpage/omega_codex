import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.MultiplicativeSenFunction.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.MultiplicativeSenFunction MvPowerSeries

noncomputable section

def approxLogDerivEigenvalue : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
    ∀ (M n : ℕ), L.n0 + M ≤ n → ∀ Q1 ∈ S.A n ⊤, ∀ Q2 ∈ S.A n ⊤, Q1 ≠ 0 → Q2 ≠ 0 →
    ∀ (y : Cp) (ε : ℝ),
      S.snorm (Y.dA n Q1 * Q2 - Q1 * Y.dA n Q2 - S.mono 0 (MvPowerSeries.C y) * (Q1 * Q2)) ≤
        ε * (S.snorm Q1 * S.snorm Q2) →
      ∃ b ∈ S.lat 0, ‖y - S.be b‖ ≤ max (C0 * ((p : ℝ) ^ M)⁻¹) ((p : ℝ) ^ (S.h * M) * ε)

def oneVarPullback {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] {S : W4Base p Cp G} {L : LeafData S}
    (Y : leafFunctionData S L) (io : ℂ_[p] →+* Cp) (y : padicRationalSpace p S.h) (F : padicComplexSeriesOneVar p) : S.PS :=
  MvPowerSeries.subst (fun _ : Fin 1 => Y.ua y - 1) (MvPowerSeries.map io F)

def logDerivFormPullback : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G)
    (L : LeafData S) (Y : leafFunctionData S L) (io : ℂ_[p] →+* Cp), (∀ z, ‖io z‖ = ‖z‖) →
    ∀ y ∈ S.lat 0, S.be y ≠ 0 → (∀ l, S.up l y = 0) →
    ∀ (A F1 F2 : padicComplexSeriesOneVar p) (x : ℂ_[p]), A ∈ openUnitDiscFunctions p → F1 ∈ openUnitDiscFunctions p → F2 ∈ openUnitDiscFunctions p →
      F1 ≠ 0 → F2 ≠ 0 → isLogDerivForm p hp3 A x F1 F2 →
      (∀ r ∈ admissibleNormRadii Cp p, oneVarPullback Y io y A ∈ tateAlgebraEqualRadius Cp S.g r ∧
        oneVarPullback Y io y F1 ∈ tateAlgebraEqualRadius Cp S.g r ∧ oneVarPullback Y io y F2 ∈ tateAlgebraEqualRadius Cp S.g r) ∧
      oneVarPullback Y io y F1 ≠ 0 ∧ oneVarPullback Y io y F2 ≠ 0 ∧
      oneVarPullback Y io y A * oneVarPullback Y io y F1 * oneVarPullback Y io y F2 =
        Y.sF * (MvPowerSeries.C (S.be y * io x) * oneVarPullback Y io y F1 * oneVarPullback Y io y F2 -
          Y.ds (oneVarPullback Y io y F1) * oneVarPullback Y io y F2 +
          oneVarPullback Y io y F1 * Y.ds (oneVarPullback Y io y F2))

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative
