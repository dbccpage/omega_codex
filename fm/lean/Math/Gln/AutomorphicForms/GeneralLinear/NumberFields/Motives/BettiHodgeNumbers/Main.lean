import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ExteriorInnerProduct
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.TopDegree
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.SmoothFormsLocal
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.AlgebraicOperators
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.VolumeAndStokes
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.AdjointOfDifferential
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.NonstationaryPhase
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.WavePacketFrame
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.FredholmAlternative
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.HarmonicForms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.HodgeDecomposition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ConeLocallyGraph
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ReadingUnitaryFrames
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ProjectiveIsKahler
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ProjectiveVariety
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.FormsOnCones
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.DimensionsAndTraces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.DisjointUnionOfCones
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.AlgebraicPointsDense
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.ClassesOfForms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.ComparisonIsomorphism
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.EmbeddingComponent
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.RealPlaceComparison
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.EmbeddingStabiliser
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.ParameterRank
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Conclusion

namespace GeneralLinearForms.Link
open GaussianVarieties

theorem BettiHodgeNumbers.hodge (P : Factor) : KahlerHodge.Patched P ∧ KahlerHodge.HodgeTheorem P := BettiHodgeNumbers.hodge_of KahlerHodge.exteriorInnerProductProperties_holds KahlerHodge.s_top KahlerHodge.s_local KahlerHodge.s_ops KahlerHodge.s_volume KahlerHodge.s_adjoint KahlerHodge.s_packets KahlerHodge.s_frame KahlerHodge.s_fredholm KahlerHodge.s_harmonic KahlerHodge.s_hodge KahlerHodge.s_patch KahlerHodge.unitaryFrameReading_holds KahlerHodge.s_kahler KahlerHodge.s_end P

theorem hodgeTheorem (P : Factor) : KahlerHodge.HodgeTheorem P := (BettiHodgeNumbers.hodge P).2

theorem BettiHodgeNumbers.betti : VarietiesBetti ∧ JoinVarietiesHodge :=
  BettiHodgeNumbers.betti_of BettiHodgeNumbers.hodge DeRham.s_forms DeRham.s_dim DeRham.s_slot BettiHodgeNumbers.s_points BettiHodgeNumbers.s_cls BettiHodgeNumbers.s_iso BettiHodgeNumbers.s_comp BettiHodgeNumbers.s_scene BettiHodgeNumbers.s_labels BettiHodgeNumbers.s_rep BettiHodgeNumbers.infinitePlacesMatchGeometry_holds BettiHodgeNumbers.s_end

theorem varietiesBetti : VarietiesBetti := BettiHodgeNumbers.betti.1

theorem varietiesParameterHodge : ∃ (_ : Ground) (s : BettiHodgeNumbers.Scene), s.St_labels ∧ s.St_param :=
  let ⟨_, ⟨s⟩⟩ := BettiHodgeNumbers.s_scene ⟨BettiHodgeNumbers.s_cls, BettiHodgeNumbers.s_iso⟩ BettiHodgeNumbers.hodge BettiHodgeNumbers.s_points
  ⟨_, s, BettiHodgeNumbers.s_labels s, BettiHodgeNumbers.s_rep DeRham.s_forms DeRham.s_dim DeRham.s_slot s BettiHodgeNumbers.s_comp⟩

theorem joinVarietiesHodge : JoinVarietiesHodge := BettiHodgeNumbers.betti.2

end GeneralLinearForms.Link
