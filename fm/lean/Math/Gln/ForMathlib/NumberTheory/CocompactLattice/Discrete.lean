import Mathlib.Analysis.Normed.Module.FiniteDimension
import Gln.ForMathlib.Compatibility.Lemmas
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

namespace Science.CocompactLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} (hL : DiscreteTopology L)
include hL

theorem finite_inter_of_isBounded {s : Set E} (hs : Bornology.IsBounded s) : (s ∩ L).Finite :=
  have := FiniteDimensional.proper_real E
  Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hs L.isClosed_of_discrete

end Science.CocompactLattice
