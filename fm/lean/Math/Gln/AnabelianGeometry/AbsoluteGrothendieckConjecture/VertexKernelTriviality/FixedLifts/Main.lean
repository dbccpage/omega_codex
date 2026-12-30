import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.NoncyclicCommutator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.VerticesAndPaths
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.OrbitLengths

open AbsoluteGrothendieck.LeglessGraphSystems AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
example (p : ℕ) [Fact p.Prime] : PrimeToLPowerHasPPowerOrder p ∧ AbsoluteGrothendieck.LeglessGraphSystems.Lift_Cut p ∧ (Core_Cut p → CommutatorGroupsNotCyclic p) ∧ Cnt_Cut p :=
  ⟨trivialPowers_holds p, fixed_lifts_of_vertices_and_paths p, commutator_not_cyclic_of_core p, orbitLength_count p⟩
