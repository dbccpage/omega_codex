import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def kummerCongruenceSubgroup (S : gaussFieldSetting p CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (m0 : ℕ) :
    Set (isometricAutFixing S.FF) :=
  {σ | ∀ i, PadicInt.toZModPow m0 (κ i σ) = 0}

def cocycleSplittingOneCoordAt (S : gaussFieldSetting p CC) (c : ℝ) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ (b : isometricAutFixing S.FF → CC) (t : ℝ), 0 ≤ t → (∀ σ, ‖b σ‖ ≤ t) →
      isKrullContinuous S.FF (fun σ (_ : Unit) => b σ) →
      (∀ σ τ, b (σ * τ) = σ.1 (b τ) + b σ) →
      ∃ (β : Fin S.g → CC) (x' : CC), (∀ j, β j ∈ S.FF ∧ ‖β j‖ ≤ (p : ℝ) ^ c * t) ∧
        ‖x'‖ ≤ (p : ℝ) ^ c * t ∧ ∀ σ, b σ = ∑ j, β j * S.zp (κ j σ) + (σ.1 x' - x')

def kummerKernelCoboundaryAt (S : gaussFieldSetting p CC) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ (b : isometricAutFixing S.FF → CC) (t : ℝ), 0 ≤ t → (∀ σ ∈ kummerKernel S κ, ‖b σ‖ ≤ t) →
      isKrullContinuous S.FF (fun σ (_ : Unit) => b σ) →
      (∀ σ τ, b (σ * τ) = σ.1 (b τ) + b σ) →
      ∃ x0 : CC, ‖x0‖ ≤ (p : ℝ) * t ∧ ∀ σ ∈ kummerKernel S κ, b σ = σ.1 x0 - x0

def cocycleSplittingOnSubgroupAt (S : gaussFieldSetting p CC) (m0 : ℕ) (C : ℝ) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ (b : isometricAutFixing S.FF → CC) (t : ℝ), 0 ≤ t → (∀ σ, ‖b σ‖ ≤ t) →
      isKrullContinuous S.FF (fun σ (_ : Unit) => b σ) →
      (∀ σ τ, b (σ * τ) = σ.1 (b τ) + b σ) → (∀ σ ∈ kummerKernel S κ, b σ = 0) →
      ∃ (β : Fin S.g → CC) (x1 : CC),
        (∀ j, (∀ σ ∈ kummerCongruenceSubgroup S κ m0, σ.1 (β j) = β j) ∧ ‖β j‖ ≤ (p : ℝ) ^ C * t) ∧
        ‖x1‖ ≤ (p : ℝ) ^ C * t ∧
        ∀ σ ∈ kummerCongruenceSubgroup S κ m0, b σ = ∑ j, β j * S.zp (κ j σ) + (σ.1 x1 - x1)

def kummerCoeffUniqueAt (S : gaussFieldSetting p CC) (m0 : ℕ) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ (γ : Fin S.g → CC) (y : CC), (∀ j, ∀ σ ∈ kummerCongruenceSubgroup S κ m0, σ.1 (γ j) = γ j) →
      (∀ σ ∈ kummerCongruenceSubgroup S κ m0, ∑ j, γ j * S.zp (κ j σ) = σ.1 y - y) → ∀ j, γ j = 0

def cocycleSplittingOfOneCoord.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (c : ℝ),
    cocycleSplittingOneCoordAt S c → HyodoCocycleSplittingAt.{u, u} S c

def KummerKernelCoboundaryOfAlmostTrace.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    (∀ ε r κ, isKummerData S ε r κ → hasAlmostSurjectiveTrace S κ) → kummerKernelCoboundaryAt S

def cocycleSplittingOneCoordOfInputs.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (m0 : ℕ) (C : ℝ),
    0 ≤ C → kummerKernelCoboundaryAt S → (∀ ε r κ, isKummerData S ε r κ → axLemmaTowerLimit S r κ) →
    cocycleSplittingOnSubgroupAt S m0 C → kummerCoeffUniqueAt S m0 → axLemmaBaseField S → cocycleSplittingOneCoordAt S (C + 3)

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
