import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Defs

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel

def kernelIsLagrangianAtEveryPrime (p : ℕ) [Fact p.Prime] : Prop := ∀ (h R : ℕ) (D : ConstantClassModuloVectorDataAtEveryPrime p h R), D.m = 2 * Module.finrank D.K D.WedgeVanishingKernel ∧
    ((∀ e ∈ D.WedgeVanishingKernel, ∀ ψ : AddChar (Fin h → ℤ_[p]) D.K, AbsoluteGrothendieck.L0.Tors D.β ψ → ∀ q, AbsoluteGrothendieck.L0.val D.β ψ (e q) = 0) → D.m = 0)

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
