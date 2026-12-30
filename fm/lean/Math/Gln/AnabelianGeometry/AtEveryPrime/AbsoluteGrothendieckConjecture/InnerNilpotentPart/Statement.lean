import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.DualityStatements

namespace AbsoluteGrothendieck.InnerNilpotentPart
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def UniformSymmetricWeightsAtEveryPrime (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) : Prop := ∃ s : ℤ → ℕ, SenWeightsSurfaceGroups.Unif p B.ρ s ∧ ∀ k : ℤ, s k = s (1 - k)

def O3AtEveryPrime {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])) : Prop :=
    ∃ l : (V : Subgroup c.F) → (V →₀ ℂ_[p]),
      (∀ V : Subgroup c.F, V.Normal → IsOpen (V : Set c.F) → (ClosedNormalSubgroupData.N : Subgroup c.F) ≤ V → IsInnerNilpotentPart p c.ρ T V (l V) ∧
        ∀ l' : V →₀ ℂ_[p], IsInnerNilpotentPart p c.ρ T V l' → ∀ φ ∈ HomsKillingCusps p V, pv p l' φ = pv p (l V) φ) ∧
      ∀ (V V' : Subgroup c.F) (h : V' ≤ V), V.Normal → V'.Normal → IsOpen (V' : Set c.F) →
        (ClosedNormalSubgroupData.N : Subgroup c.F) ≤ V' → ∀ φ ∈ HomsKillingCusps p V, pv p (l V') (fun v : V' => φ ⟨v, h v.2⟩) = pv p (l V) φ

def DepthThreeInnerOfUniformAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])),
    UniformSymmetricWeightsAtEveryPrime p B → IsSen p (ac p c.ρ) T → O3AtEveryPrime p c T

end

end AbsoluteGrothendieck.InnerNilpotentPart
