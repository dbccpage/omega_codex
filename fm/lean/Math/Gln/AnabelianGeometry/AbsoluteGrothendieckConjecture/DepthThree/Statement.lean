import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Statement

namespace AbsoluteGrothendieck.DepthThreeHigherOrderDivision

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def surfaceRelatorClosure {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {g : ℕ}
    (gen : Fin g × Fin 2 → V) : Subgroup V :=
  (Subgroup.normalClosure ({w21_x gen} : Set V)).topologicalClosure

def isSpecialRelatorLift (H0 : Subgroup (padicInertiaSubgroup p)) {V : Type} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] {g : ℕ} (gen : Fin g × Fin 2 → V) (ρ : H0 →* MulAut V)
    (e : Multiplicative ℤ_[p] →* V) : Prop :=
  ∀ σ : H0, (∀ v : V, ρ σ v ∈ surfaceRelatorClosure gen ↔ v ∈ surfaceRelatorClosure gen) ∧
    ρ σ (w21_x gen) * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))⁻¹ ∈
      (⁅surfaceRelatorClosure gen, surfaceRelatorClosure gen⁆ : Subgroup V).topologicalClosure

def twistedCocycleRelatorCondition (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V]
    (ρ : H0 →* MulAut V) (g : ℕ) (gen : Fin g × Fin 2 → V) : Prop :=
  ∀ ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → ψ ≠ 1 →
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      PreservesSubgroupChar p ρ H ⊤ ψ ∧
      ∃ (d : ℕ) (φ : Fin d → ((⊤ : Subgroup V) → ℂ_[p])) (k : Fin d → ℤ),
        (∀ j, φ j ∈ crossedHomSubmodule p ⊤ ψ ∧ φ j ⟨w21_x gen, Subgroup.mem_top _⟩ = 0) ∧
        (∀ c : Fin d → ℂ_[p], (∑ j, c j • φ j) ∈ coboundarySubmodule p ⊤ ψ → c = 0) ∧
        (∀ f ∈ crossedHomSubmodule p ⊤ ψ, f ⟨w21_x gen, Subgroup.mem_top _⟩ = 0 →
          ∃ c : Fin d → ℂ_[p], f - ∑ j, c j • φ j ∈ coboundarySubmodule p ⊤ ψ) ∧
        (∀ j, k j = 0 ∨ k j = 1) ∧
        g - 1 ≤ (Finset.univ.filter fun j => k j = 1).card ∧
        ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ j, twistedEquivarianceDefect p ρ ⊤ σ (k j) (φ j) ∈ coboundarySubmodule p ⊤ ψ

def depthThreeHypotheses (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] (g : ℕ) (gen : Fin g × Fin 2 → V) (ρ : H0 →* MulAut V)
    (e : Multiplicative ℤ_[p] →* V) : Prop :=
  IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ 3 ≤ g ∧
    (∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → ∃ n : ℕ, N.index = p ^ n) ∧
    IsFreeProPBasis p (⊤ : Subgroup V) (g * 2) (surfaceBasisTop gen) ∧ isJointlyContinuousAction p H0 V ρ ∧
    Continuous e ∧ e (Multiplicative.ofAdd 1) = w21_x gen ∧
    isSpecialRelatorLift p H0 gen ρ e ∧ homSpannedByWeightsZeroOne p H0 V ρ ∧ twistedCocycleRelatorCondition p H0 V ρ g gen

def relatorFoxLinearCoeff {g : ℕ} (y : Fin (g * 2) → ℂ_[p]) : Fin (g * 2) → ℂ_[p] :=
  fun j => if (finProdFinEquiv.symm j).2 = 0 then -y (finProdFinEquiv ((finProdFinEquiv.symm j).1, 1))
    else y (finProdFinEquiv ((finProdFinEquiv.symm j).1, 0))

end

def depthThreeRowAndSubspace (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) (hp2 : p ≠ 2),
    depthThreeHypotheses p H0 V g gen ρ e →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p (g * 2))),
      basisFoxMatrixData p H0 gen ρ H a U →
      ∀ (n : ℕ) (Th : Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → ℂ_[p]),
        isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U n) Th →
        ∃ (φ : Fin (g * 2) → ℂ_[p]) (I : Submodule ℂ_[p] (Fin (g * 2) → ℂ_[p])),
          Module.finrank ℂ_[p] I ≤ 3 ∧
          ∀ y : Fin (g * 2) → ℂ_[p], (∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0) →
            ∀ w ∈ LinearMap.range (Matrix.toLin' (senMatrixConstTerm p Th)),
              senMatrixConstTerm p Th *ᵥ ((∑ l, y l • senMatrixLinearCoeff p (sharpRootEpsilonSubOne p hp2 n) Th l) *ᵥ w) +
                  (φ ⬝ᵥ relatorFoxLinearCoeff p y) • w - (φ ⬝ᵥ w) • relatorFoxLinearCoeff p y ∈ I


noncomputable section

variable (p : ℕ) [Fact p.Prime]

def relatorCorrectedMatrix {R : ℕ} (P D : Matrix (Fin R) (Fin R) ℂ_[p]) (φ x : Fin R → ℂ_[p]) :
    Matrix (Fin R) (Fin R) ℂ_[p] :=
  P * D + (φ ⬝ᵥ x) • (1 : Matrix (Fin R) (Fin R) ℂ_[p]) - Matrix.vecMulVec x φ

end

def depthThreeExistsRow (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) (hp2 : p ≠ 2),
    depthThreeHypotheses p H0 V g gen ρ e →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p (g * 2))),
      basisFoxMatrixData p H0 gen ρ H a U →
      ∀ (n : ℕ) (Th : Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → ℂ_[p]),
        isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U n) Th →
        ∃ φ : Fin (g * 2) → ℂ_[p],
          ∀ y : Fin (g * 2) → ℂ_[p], (∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0) →
            Module.finrank ℂ_[p] ((LinearMap.range (Matrix.toLin' (senMatrixConstTerm p Th))).map
              (Matrix.toLin' (relatorCorrectedMatrix p (senMatrixConstTerm p Th) (∑ l, y l • senMatrixLinearCoeff p (sharpRootEpsilonSubOne p hp2 n) Th l) φ
                (relatorFoxLinearCoeff p y)))) ≤ 2

def depthThreeCommonRow (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) (hp2 : p ≠ 2),
    depthThreeHypotheses p H0 V g gen ρ e →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p (g * 2))),
      basisFoxMatrixData p H0 gen ρ H a U →
      ∀ (n : ℕ) (Th : Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → ℂ_[p]),
        isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U n) Th →
        ∃ φ : Fin (g * 2) → ℂ_[p],
          (∀ y : Fin (g * 2) → ℂ_[p], (∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0) →
            Module.finrank ℂ_[p] ((LinearMap.range (Matrix.toLin' (senMatrixConstTerm p Th))).map
              (Matrix.toLin' (relatorCorrectedMatrix p (senMatrixConstTerm p Th) (∑ l, y l • senMatrixLinearCoeff p (sharpRootEpsilonSubOne p hp2 n) Th l) φ
                (relatorFoxLinearCoeff p y)))) ≤ 2) ∧
          ∃ I : Submodule ℂ_[p] (Fin (g * 2) → ℂ_[p]), Module.finrank ℂ_[p] I ≤ 3 ∧
            ∀ y : Fin (g * 2) → ℂ_[p], (∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0) →
              ∀ w ∈ LinearMap.range (Matrix.toLin' (senMatrixConstTerm p Th)),
                senMatrixConstTerm p Th *ᵥ ((∑ l, y l • senMatrixLinearCoeff p (sharpRootEpsilonSubOne p hp2 n) Th l) *ᵥ w) +
                    (φ ⬝ᵥ relatorFoxLinearCoeff p y) • w - (φ ⬝ᵥ w) • relatorFoxLinearCoeff p y ∈ I

end AbsoluteGrothendieck.DepthThreeHigherOrderDivision
