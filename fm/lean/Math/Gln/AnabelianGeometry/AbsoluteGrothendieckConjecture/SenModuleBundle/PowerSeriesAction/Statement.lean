import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Hypotheses

namespace AbsoluteGrothendieck.SenModuleBundle.PowerSeriesAction

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def seriesActionProperties {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) : Prop :=
  AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂.isGaussBoundedSeriesAction Y


end

end AbsoluteGrothendieck.SenModuleBundle.PowerSeriesAction
