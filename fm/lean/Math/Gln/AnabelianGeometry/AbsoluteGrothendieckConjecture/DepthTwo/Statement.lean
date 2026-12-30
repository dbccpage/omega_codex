import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def w21_x {V : Type} [Group V] {g : ℕ} (gen : Fin g × Fin 2 → V) : V :=
  ((List.finRange g).map fun i =>
    gen (i, 0) * gen (i, 1) * (gen (i, 0))⁻¹ * (gen (i, 1))⁻¹).prod

def surfaceBasisTop {V : Type} [Group V] {g : ℕ} (gen : Fin g × Fin 2 → V) :
    Fin (g * 2) → (⊤ : Subgroup V) :=
  fun j => ⟨gen (finProdFinEquiv.symm j), Subgroup.mem_top _⟩

def homSpannedByWeightsZeroOne (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V]
    (ρ : H0 →* MulAut V) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
    ∀ φ : (⊤ : Subgroup V) → ℂ_[p], isContinuousHomToCp p ⊤ φ →
      ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (ψ : Fin n → (⊤ : Subgroup V) → ℂ_[p]) (k : Fin n → ℤ),
        (∀ i, (k i = 0 ∨ k i = 1) ∧ isCyclotomicEigenHom p ρ ⊤ H (k i) (ψ i)) ∧
          φ = fun u => ∑ i, c i * ψ i u

def twistedWeightOneClasses (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V]
    (ρ : H0 →* MulAut V) (g : ℕ) : Prop :=
  ∀ ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → ψ ≠ 1 →
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      PreservesSubgroupChar p ρ H ⊤ ψ ∧
      ∃ φ : Fin g → ((⊤ : Subgroup V) → ℂ_[p]), (∀ j, φ j ∈ crossedHomSubmodule p ⊤ ψ) ∧
        (∀ c : Fin g → ℂ_[p], (∑ j, c j • φ j) ∈ coboundarySubmodule p ⊤ ψ → c = 0) ∧
        ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ j, twistedEquivarianceDefect p ρ ⊤ σ 1 (φ j) ∈ coboundarySubmodule p ⊤ ψ

def oneCuspSurfaceHypotheses (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] (g : ℕ)
    (gen : Fin g × Fin 2 → V) (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) : Prop :=
  IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ 1 ≤ g ∧
    (∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → ∃ n : ℕ, N.index = p ^ n) ∧
    IsFreeProPBasis p (⊤ : Subgroup V) (g * 2) (surfaceBasisTop gen) ∧ isJointlyContinuousAction p H0 V ρ ∧
    Continuous e ∧ e (Multiplicative.ofAdd 1) = w21_x gen ∧
    (∀ σ : H0, ρ σ (w21_x gen) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))) ∧
    homSpannedByWeightsZeroOne p H0 V ρ ∧ twistedWeightOneClasses p H0 V ρ g

def vanishesOnAugmentationCube {V : Type} [Group V] [TopologicalSpace V] (f : V → ℂ_[p]) : Prop :=
  Continuous f ∧ f 1 = 0 ∧
    ∀ u v w : V, f (u * v * w) - f (u * v) - f (u * w) - f (v * w) + f u + f v + f w = 0

def isHodgeTateAugmentationModCube (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V]
    (ρ : H0 →* MulAut V) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
    ∀ f : V → ℂ_[p], vanishesOnAugmentationCube p f →
      ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (ψ : Fin n → V → ℂ_[p]) (k : Fin n → ℤ),
        (∀ i, vanishesOnAugmentationCube p (ψ i) ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v : V,
          ψ i (ρ σ v) = cyclotomicCharPow p (σ : padicInertiaSubgroup p) (k i) * ((σ : padicInertiaSubgroup p) • ψ i v)) ∧
        f = fun v => ∑ i, c i * ψ i v

end

def depthTwoFromWeightsOneCusp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V),
    p ≠ 2 → oneCuspSurfaceHypotheses p H0 V g gen ρ e → isHodgeTateAugmentationModCube p H0 V ρ

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def basisFoxMatrixData (H0 : Subgroup (padicInertiaSubgroup p)) {V : Type} [Group V] [TopologicalSpace V] {g : ℕ}
    (gen : Fin g × Fin 2 → V) (ρ : H0 →* MulAut V) (H : Subgroup (padicInertiaSubgroup p))
    (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p (g * 2))) : Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ isSemilinearModuleData p H a U ∧
    (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ f : (⊤ : Subgroup V) → ℤ_[p], IsContinuousPadicAddHom p f → ∀ i,
      f ⟨ρ σ (surfaceBasisTop gen i : V), Subgroup.mem_top _⟩ =
        ∑ j, a σ i j * f (surfaceBasisTop gen j)) ∧
    ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ →
      ∀ φ ∈ crossedHomSubmodule p ⊤ ψ, ∀ j,
        φ ⟨ρ σ (surfaceBasisTop gen j : V), Subgroup.mem_top _⟩ =
          ∑ i, φ (surfaceBasisTop gen i) *
            evalPadicIntSeries p (fun k => (ψ (surfaceBasisTop gen k) : ℂ_[p]) - 1) (U σ i j)

def senMatrixConstTerm {R h : ℕ} (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) :
    Matrix (Fin R) (Fin R) ℂ_[p] :=
  fun i j => Th (i, 0) (j, 0)

def senMatrixLinearCoeff {R h : ℕ} (c : ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (l : Fin h) : Matrix (Fin R) (Fin R) ℂ_[p] :=
  fun i j => Th (i, Finsupp.single l 1) (j, 0) / c

end

def foxDerivProjectionVanishing (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (e : Multiplicative ℤ_[p] →* V) (hp2 : p ≠ 2),
    oneCuspSurfaceHypotheses p H0 V g gen ρ e →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin (g * 2)) (Fin (g * 2)) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p (g * 2))),
      basisFoxMatrixData p H0 gen ρ H a U →
      ∀ (n : ℕ) (Th : Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → Fin (g * 2) × (Fin (g * 2) →₀ ℕ) → ℂ_[p]),
        isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U n) Th →
        ∀ y : Fin (g * 2) → ℂ_[p], (∀ j, ∑ i, y i * senMatrixConstTerm p Th i j = 0) →
          senMatrixConstTerm p Th * (∑ l, y l • senMatrixLinearCoeff p (sharpRootEpsilonSubOne p hp2 n) Th l) * senMatrixConstTerm p Th = 0

end AbsoluteGrothendieck.SenOperatorDepthTwo
