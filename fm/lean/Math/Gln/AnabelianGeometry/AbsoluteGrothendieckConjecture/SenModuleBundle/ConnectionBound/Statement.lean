import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Statement

namespace AbsoluteGrothendieck.SenModuleBundle.Bd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def mulFunctionNormLowerBound (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ n : ℕ, ∀ φ ∈ S.PolydiscTateAlgebra ⊤, ∀ x ∈ S.A n ⊤,
    S.gauss φ * S.snorm x ≤ S.snorm (S.mono 0 φ * x)

def mulVariableNormEq (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ n : ℕ, ∀ x ∈ S.A n ⊤, S.snorm (S.mono 0 (X 0) * x) = ‖S.vr‖ * S.snorm x

def boundOfPreservesSections {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
    (D : senModuleData S L Y) : Prop :=
  connectionPreservesSections Y → connectionIterateBound D

end

end AbsoluteGrothendieck.SenModuleBundle.Bd
