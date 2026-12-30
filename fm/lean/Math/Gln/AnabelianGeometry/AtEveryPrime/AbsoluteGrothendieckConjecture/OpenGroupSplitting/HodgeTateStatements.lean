import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound Matrix Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SenDerivativePropertyAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ c0 : Fin n, AtCusp p ρ (x c0) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ (j : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (f : F → ℂ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → f ≠ 0 → AbsoluteGrothendieck.SenOperatorOnFunctions.IsTwistedJetFunctional p V 1 j f → HasCyclotomicWeightOn p ρ H k f → 0 ≤ k

def JetFunctionalsSpannedByWeightsAtEveryPrime : Prop := SenDerivativePropertyAtEveryPrime p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ c0 : Fin n, AtCusp p ρ (x c0) →
    ∀ V W : Subgroup F, IsOpen (V : Set F) →
    ∀ (R m : ℕ) (b : Fin R → V) (q : Fin m → F), Bas p V W b q →
    ∀ (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]), Pair p ρ V act ab → actionPreservesSubgroup p ρ act.G W →
    ∀ (D : F → Fin (R + m) → padicIntMvPowerSeries p h) (U : padicInertiaSubgroup p → Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h)),
    IsFoxDerivationMatrix p ρ V W act ab b q D U → ∀ (n' j m' : ℕ) (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m' → ℤ_[p])),
    Coord p h n' j π → ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧
      ∀ l : Fin (R + m) × Fin m' → ℂ_[p],
        (fun y : W => ∑ i, l i * complexPadicCoordinates p π (D (y : F)) i) ∈ WeightFunctionSpan p (acW p ρ W) H (JetWeightSet j)

def TateTwistNoInvariantsAtEveryPrime : Prop := 2 ≤ p → ∀ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (z : ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    k ≠ 0 → (∀ σ ∈ H, cyclotomicCharPow p σ k * (σ • z) = z) → z = 0

def CleanQuotientHodgeTateDataAtEveryPrime : Prop := StableSubspaceWeightBasis p → TateTwistNoInvariantsAtEveryPrime p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ → OnlyWeightsZeroOne p ρ → ∀ V W : Subgroup F, IsOpen (V : Set F) → V ≤ W →
    ∀ (R : ℕ) (b : Fin R → V), IsFreeProPBasis p V R b → (∃ φ ∈ HomsOfWeight₂ p ρ V 1, φ ≠ 0) →
    ∃ (d e : ℕ) (act : OpenInertiaAction p (d + 1 + e)) (ab : F → Fin (d + 1 + e) → ℤ_[p])
      (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])),
      Pair p ρ V act ab ∧ actionPreservesSubgroup p ρ act.G W ∧ Full p ρ V ab ∧ openActionHodgeTateData p d e act c up

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup
