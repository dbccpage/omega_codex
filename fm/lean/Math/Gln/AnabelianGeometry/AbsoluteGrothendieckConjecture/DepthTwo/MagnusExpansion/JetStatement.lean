import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def foxJetMatrix {h : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p) :
    Matrix (nonemptyWordLe h 2) (nonemptyWordLe h 2) ℤ_[p] :=
  fun w w' => match w.1, w'.1 with
    | [l], [j] => MvPowerSeries.coeff 0 (U σ l j)
    | [k, l], [j] => MvPowerSeries.coeff (Finsupp.single k 1) (U σ l j)
    | [k, l], [m, j] => MvPowerSeries.coeff 0 (U σ l j) * a σ m k
    | _, _ => 0

def foxJetOfDeriv {h : ℕ} (c : ℂ_[p]) (Th : Fin h × (Fin h →₀ ℕ) → Fin h × (Fin h →₀ ℕ) → ℂ_[p]) :
    nonemptyWordLe h 2 → nonemptyWordLe h 2 → ℂ_[p] :=
  fun w w' => match w.1, w'.1 with
    | [l], [j] => Th (l, 0) (j, 0)
    | [k, l], [j] => Th (l, Finsupp.single k 1) (j, 0) / c
    | [l], [m, j] => c * Th (l, 0) (j, Finsupp.single m 1)
    | [k, l], [m, j] => Th (l, Finsupp.single k 1) (j, Finsupp.single m 1)
    | _, _ => 0

def magnusActionEqJetMatrix : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) μ A,
    p ≠ 2 → oneCuspSurfaceHypotheses p H0 V g gen ρ e → isMagnusSeries p gen μ → isMagnusCoordAction p ρ μ 2 A →
    ∀ H a U, basisFoxMatrixData p H0 gen ρ H a U → ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H →
      A σ = foxJetMatrix p a U σ

def jetOfDerivIsDeriv : Prop :=
  ∀ (hp2 : p ≠ 2) {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p h)) (n : ℕ)
    (Th : Fin h × (Fin h →₀ ℕ) → Fin h × (Fin h →₀ ℕ) → ℂ_[p]),
    isSemilinearModuleData p H a U → isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U n) Th →
      isSenDerivMatrix p H (repMatrixComplexPadic p (foxJetMatrix p a U)) (foxJetOfDeriv p (sharpRootEpsilonSubOne p hp2 n) Th)

def derivEqOfAgreeOnOpen : Prop :=
  ∀ (I : Type) [Fintype I] (H H0 : Subgroup (padicInertiaSubgroup p)) (V V' : padicInertiaSubgroup p → I → I → ℂ_[p])
    (Θ Θ' : I → I → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → (∀ σ ∈ H, V σ = V' σ) →
    isSenDerivMatrix p H0 V Θ → isSenDerivMatrix p H V' Θ' → Θ = Θ'

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
