import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.Statement

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def unitOfSmallWeights (S : W4Base p Cp G) : Prop :=
  ∀ f ∈ S.PolydiscTateAlgebra ⊤, MvPowerSeries.constantCoeff f = 1 →
    (∀ I : Fin S.g →₀ ℕ, I ≠ 0 → ‖MvPowerSeries.coeff I f‖ * I.prod (S.rad · ^ ·) ≤ 1 / 2) →
    ∃ u ∈ S.PolydiscTateAlgebra ⊤, u * f = 1

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
