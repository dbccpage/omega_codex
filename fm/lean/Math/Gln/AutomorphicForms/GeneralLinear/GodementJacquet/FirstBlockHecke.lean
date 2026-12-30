import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def FirstBlockHeckeOperatorAction : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l r : ℕ) z c (w y : ℝ) ω (Θ : G k (i + l) → ℂ) (e : G k i → ℂ) S b v ϖ, CentralExponentRelation i l z c w y ω → HasModerateGrowthOfOrder r Θ → PP z c Θ →
  ModerateHeckeVector S b ω e → v ∉ S → (∀ κ ∈ KO v (i + l), ∀ g, Θ (g * finitePlaceEmbedding v κ) = Θ g) → Unif v ϖ → ∀ p ≤ i, ∀ d,
    ∑ᶠ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p ϖ : GL (Fin i) (v.adicCompletion k)) : _ ⧸ KO v i), dn w y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) d =
      ((q v ^ (-(y + l / 2) * p) : ℝ) : ℂ) * (√(q v) : ℂ) ^ (p * (i - p)) * (b v).esymm p * dn w y e Θ d

end GeneralLinearForms.GodementJacquet
