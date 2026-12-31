import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafRestrictionValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ThickLeaves.Defs

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
variable (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)

variable {io} in
theorem tan_th_atEveryPrime (M : DatAtEveryPrime p) {β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC} {w : Fin (m + 1) → ℤ}
    (hT : M.Tan io β w) (a : Fin M.h → ℤ_[p]) : onL io β (zA p (th p a)) = ex fun i => β i a :=
  onL_th io β (fun i => (hT.2.2 i).2.1) a

variable {io} in
theorem leafRestriction_discEuler_of_tangent_atEveryPrime (M : DatAtEveryPrime p) {β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC} {w : Fin (m + 1) → ℤ}
    (hT : M.Tan io β w) (f : padicComplexPowerSeries p M.h) : onL io β (LogarithmicVectorField p M.N f) = WeightedEulerOperator w (onL io β f) :=
  leafRestriction_discEuler io β M.N w (fun i => (hT.2.2 i).2.2) f

end

end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
