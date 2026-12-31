import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Statement

namespace AbsoluteGrothendieck.MagnusFoxCusps.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsFreeProPContinuousActionAtEveryPrime (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V]
    (ρ : H0 →* MulAut V) {R : ℕ} (b : Fin R → (⊤ : Subgroup V)) : Prop :=
  2 ≤ p ∧ IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ ProP p V ∧ IsFreeProPBasis p (⊤ : Subgroup V) R b ∧
    isJointlyContinuousAction p H0 V ρ

def MagnusDerivativeDataAnyBasisAtEveryPrime (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V]
    (ρ : H0 →* MulAut V) {R : ℕ} (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p])
    (n : ℕ) (A : padicInertiaSubgroup p → Matrix (nonemptyWordLe R n) (nonemptyWordLe R n) ℤ_[p])
    (Θ : nonemptyWordLe R n → nonemptyWordLe R n → ℂ_[p]) : Prop :=
  IsFreeProPContinuousActionAtEveryPrime p H0 V ρ b ∧ IsMagnusSeries₂ p b μ ∧ isMagnusCoordAction p ρ μ n A ∧ isSenDerivMatrix p H0 (repMatrixComplexPadic p A) Θ

def ExistsMagnusSeriesAnyBasisAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)), IsFreeProPContinuousActionAtEveryPrime p H0 V ρ b → ∃ μ, IsMagnusSeries₂ p b μ

def MagnusCoordRepAnyBasisAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)), IsFreeProPContinuousActionAtEveryPrime p H0 V ρ b → ∀ μ, IsMagnusSeries₂ p b μ →
      ∀ n : ℕ, ∃ A, isMagnusCoordAction p ρ μ n A

def DerivTensorSumAnyBasisAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)) μ A Θ, MagnusDerivativeDataAnyBasisAtEveryPrime p H0 V ρ b μ 2 A Θ →
      (∀ i j k, Θ (wordOfLetter i) (wordOfPair j k) = 0) ∧
      ∀ i l j k, Θ (wordOfPair i l) (wordOfPair j k) =
        lengthOneBlock p Θ i j * (if l = k then 1 else 0) + (if i = j then 1 else 0) * lengthOneBlock p Θ l k

def SurfaceGeneratorsFreeBasisAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V),
    MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e → IsFreeProPBasis p (⊤ : Subgroup V) (g * 2 + m) (bs α β x)

def MagnusDerivativeDataMarkedBasisAtEveryPrime (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    (ρ : H0 →* MulAut V) {g m : ℕ} (α β : Fin g → V) (x : Fin (m + 1) → V)
    (e : Multiplicative ℤ_[p] →* V) (μ : V → List (Fin (g * 2 + m)) → ℤ_[p])
    (A : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2 + m) 2) (nonemptyWordLe (g * 2 + m) 2) ℤ_[p])
    (Θ : nonemptyWordLe (g * 2 + m) 2 → nonemptyWordLe (g * 2 + m) 2 → ℂ_[p]) : Prop :=
  MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e ∧ IsMagnusSeries₂ p (bs α β x) μ ∧ isMagnusCoordAction p ρ μ 2 A ∧
    isSenDerivMatrix p H0 (repMatrixComplexPadic p A) Θ

def DerivTensorSumMarkedBasisAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V) μ A Θ,
    MagnusDerivativeDataMarkedBasisAtEveryPrime p H0 V ρ α β x e μ A Θ →
      (∀ i j k, Θ (wordOfLetter i) (wordOfPair j k) = 0) ∧
      ∀ i l j k, Θ (wordOfPair i l) (wordOfPair j k) =
        lengthOneBlock p Θ i j * (if l = k then 1 else 0) + (if i = j then 1 else 0) * lengthOneBlock p Θ l k

def LengthOneBlockDiagonalisableAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V) μ A Θ,
    MagnusDerivativeDataMarkedBasisAtEveryPrime p H0 V ρ α β x e μ A Θ → isDiagonalisableZeroOne p (lengthOneBlock p Θ)

def DerivSymmetricPartAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V) μ A Θ,
    MagnusDerivativeDataMarkedBasisAtEveryPrime p H0 V ρ α β x e μ A Θ →
      ∀ i l j, Θ (wordOfPair i l) (wordOfLetter j) + Θ (wordOfPair l i) (wordOfLetter j) =
        (if j = l then lengthOneBlock p Θ i j else 0) + (if j = i then lengthOneBlock p Θ l j else 0) -
          (if i = l then lengthOneBlock p Θ i j else 0)

def DiagonalisableIntegerLengthTwoAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ρ : H0 →* MulAut V) (g m : ℕ)
    (α β : Fin g → V) (x : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V),
    MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e → ∀ μ, IsMagnusSeries₂ p (bs α β x) μ → ∀ A, isMagnusCoordAction p ρ μ 2 A →
      ∃ H1 : Subgroup (padicInertiaSubgroup p), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ H1 ≤ H0 ∧
        ∃ Θ, isSenDerivMatrix p H1 (repMatrixComplexPadic p A) Θ ∧ isDiagonalisableIntEigen p Θ ∧ isDiagonalisableZeroOne p (lengthOneBlock p Θ)

end

end AbsoluteGrothendieck.MagnusFoxCusps.Top
