import Gln.AbelianVarieties.ThetaFunctions.Assembly.Homomorphisms
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinear
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Commutant
import Mathlib

open Module
namespace ThetaUniformization.FullLattice₂

structure IsFullLattice₂ {V : Type} [AddCommGroup V] (L : AddSubgroup V) : Prop where
  fg : L.FG
  full : ∀ a, ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ L

end ThetaUniformization.FullLattice₂
