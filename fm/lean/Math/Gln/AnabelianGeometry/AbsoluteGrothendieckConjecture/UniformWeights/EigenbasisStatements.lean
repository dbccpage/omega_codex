import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SemisimpleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Defs

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def LiftMaximalLeafCycleJetsSemisimple : Prop := ∀ (X : TM.SurfaceGroupLiftData p) (M : TM.OpenSubgroupAugmentationModule X) (m : ℕ) (b : Fin (m + 1) → Fin M.h → ℂ_[p])
    (w : Fin (m + 1) → ℤ), J1 p X.ρ → IsMaximalLeafBasis p M.toDat b w →
    ∀ ζ : Fin M.h → ℂ_[p], (∃ k : ℕ, ∀ i : Fin M.h, ζ i ^ p ^ k = 1) → IsSemisimpleOnCycleJets (lfb p M.toDat b w ζ)
def MaximalLeafDimOfNegativeWeight : Prop := UniformWeightSurfaceGroups.SymAuxiliaryStatement p → ∀ (X : TM.SurfaceGroupLiftData p) (M : TM.OpenSubgroupAugmentationModule X), (∃ k : ℤ, k < 0 ∧ X.s k ≠ 0) →
    ∃ (m : ℕ) (b : Fin (m + 1) → Fin M.h → ℂ_[p]) (w : Fin (m + 1) → ℤ), 2 ≤ m ∧ IsMaximalLeafBasis p M.toDat b w
def LE_Cut : Prop := ∀ X : TM.SurfaceGroupLiftData p, (∀ k : ℤ, k < 0 → X.s k = 0) → NoNeg p X.ρ
def LocalStepStatement : Prop := ∀ X : TM.SurfaceGroupLiftData p, J1 p X.ρ → (∃ k : ℤ, k < 0 ∧ X.s k ≠ 0) →
    TM.HasEigenbasesAtTorsionPoints X

end
end AbsoluteGrothendieck.UniformWeights
