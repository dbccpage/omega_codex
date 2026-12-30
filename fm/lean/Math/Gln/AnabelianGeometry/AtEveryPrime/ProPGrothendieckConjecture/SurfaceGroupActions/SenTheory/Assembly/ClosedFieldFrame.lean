import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Assembly.ClosedFieldFrame
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
variable {F : Type} [Field F] [Algebra ℚ_[p] F] [Algebra F X.Ω] [IsScalarTower ℚ_[p] F X.Ω] {d : ℕ} (ρ : (X.Ω ≃ₐ[F] X.Ω) →* GL (Fin d) ℤ_[p])

theorem sen_iff_sen_repExtendByOne_atEveryPrime [Algebra.IsAlgebraic F X.Ω] (h : (⊤ : IntermediateField ℚ_[p] F).FG) (V : X.ValuationRings) (Θ) : SenAtEveryPrime p ρ V Θ ↔ X.IsSenOperatorAtValuationAtEveryPrime (repExtendByOne ρ) V Θ := senOperator_nr ρ h V _

end ProPGrothendieck.SenTheoryCharts
