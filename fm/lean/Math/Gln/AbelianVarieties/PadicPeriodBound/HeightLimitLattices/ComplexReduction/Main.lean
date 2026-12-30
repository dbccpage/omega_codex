import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Heights.RationalMatrixIndex
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ValuedLattices.FiniteFamilies
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ValuedLattices.MeetPreservingMaps
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.PositiveForms
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.NumberFieldCharts.Charts
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Heights.Basic
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.NumberFieldCharts.Laws
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Lengths.ImagesPreimages
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Lengths.Laws
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitLattices.Existence
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitLattices.Laws

namespace HeightLimitLattices
open AbcFoundations

theorem head : Head := by
  refine ⟨famLat, mapBox, fun L _ _ => chartLaws L, fun A dg => ?_⟩
  have T := tauLaws dg
  obtain ⟨_, H₀⟩ := htLaws₀ dg formLaws T
  obtain ⟨_, H⟩ := htLaws formLaws T H₀
  have M := morLaws formLaws A
  have M' := mapLaws formLaws A
  obtain ⟨_, Ln⟩ := lenLaws formLaws T H M M'
  exact ⟨T, fieldLaws formLaws T H fun L _ _ => chartLaws L, fun s => ⟨exists_lim M Ln s, limLaws M M' Ln s⟩⟩

end HeightLimitLattices
