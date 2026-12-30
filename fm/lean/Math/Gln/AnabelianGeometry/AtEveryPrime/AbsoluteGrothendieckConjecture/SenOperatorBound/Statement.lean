import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements


namespace AbsoluteGrothendieck.SenOperatorTraceBound
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def BoundStatementAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (R0 : ℕ)
    (b0 : Fin R0 → (⊤ : Subgroup F)) (V : Subgroup F) (j : ℕ), IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b0 → V.Normal → IsOpen (V : Set F) →
    ∃ c : ℝ, ∀ (k : ℕ) (N : Subgroup F) [N.Normal] [Fintype (F ⧸ N)] [DecidableEq (F ⧸ N)],
      (∀ v, v ∈ N ↔ v ∈ V ∧ ∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v) →
      ∀ (R : ℕ) (b : Fin R → (⊤ : Subgroup N)) (μ : N → List (Fin R) → ℤ_[p]) (ν : F → (F ⧸ N) × W0 R j → ℤ_[p]),
      IsFreeProPBasis p ⊤ R b → IsMagnusSeries₂ p b μ →
      (∀ (v : N) (q q' : F ⧸ N) w, ν (v * q.out) (q', w) = if q = q' then μ v w.1 else 0) →
      ∀ (H : Subgroup (padicInertiaSubgroup p)) B Θ, IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
        (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ y i, ν (ρ σ y) i = ∑ i', B (σ : padicInertiaSubgroup p) i i' * ν y i') →
        isContinuousPadicRep p H B → isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ → ∀ i i', ‖Θ i i'‖ ≤ (p : ℝ) ^ ((k : ℝ) + c)

def SenOperatorBoundFirstAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c, AtCusp p ρ (x c) → ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j,
    Spd p ρ {f | IsJetFunctional p V j f ∧ KillsWeightOneIdeal p ρ V f}

def DepthFourStatementAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c, AtCusp p ρ (x c) →
    Spd p ρ {f | Continuous f ∧ f 1 = 0 ∧ ∀ l : List F, l.length = 4 → dif l f = 0}

def GoodnessStatementAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c, AtCusp p ρ (x c) → ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j,
    Spd p ρ {f | IsJetFunctional p V j f}

end

end AbsoluteGrothendieck.SenOperatorTraceBound
