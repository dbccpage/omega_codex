import Mathlib.Analysis.Complex.Circle
import Mathlib.Order.Minimal
import Mathlib.Topology.Algebra.ContinuousMonoidHom

namespace Science.CompactGroups

variable {G : Type*} [Group G] [TopologicalSpace G]

def IsTorus (T : Subgroup G) : Prop := ∃ k : ℕ, Nonempty (T ≃ₜ* (Fin k → Circle))

def IsMaximalTorus (T : Subgroup G) : Prop := Maximal IsTorus T

end Science.CompactGroups
