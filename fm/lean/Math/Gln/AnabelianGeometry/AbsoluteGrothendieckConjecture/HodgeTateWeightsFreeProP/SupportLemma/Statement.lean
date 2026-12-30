import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def twoVarPolyEval {K : Type} [Field K] {N : ℕ} (Q : Fin N → Fin N → K) (s t : K) : K :=
  ∑ i : Fin N, ∑ j : Fin N, Q i j * s ^ (i : ℕ) * t ^ (j : ℕ)

def threeLinesSupportVanishing : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (N : ℕ) (Q : Fin N → Fin N → K),
    (∀ i j : Fin N, ¬((i : ℕ) = 0 ∨ (j : ℕ) = 0 ∨ i = j) → Q i j = 0) →
    (∀ s t : K, s ^ N = 1 → t ^ N = 1 → (s = 1 ∨ t = 1 ∨ s * t = 1) → twoVarPolyEval Q s t = 0) →
    (∀ s t : K, s ^ N = 1 → t ^ N = 1 → ∃ r : ℕ, twoVarPolyEval Q s t = r) →
    ∀ s t : K, s ^ N = 1 → t ^ N = 1 → twoVarPolyEval Q s t = 0

def abelianizationFourierInversion : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ → ∀ n : ℕ,
      (∀ ψ : PPowerTorsionChars p (⊤ : Subgroup F) n,
        (cohomologyWeightQuadratic p ρ ⊤ ψ.1 : ℂ_[p]) =
          ∑ i : Fin (p ^ n), ∑ j : Fin (p ^ n),
            weightQuadraticFourier p ρ ⊤ n ⟨x ^ (i : ℕ) * y ^ (j : ℕ), Subgroup.mem_top _⟩ *
              (ψ.1 ⟨x, Subgroup.mem_top _⟩ : ℂ_[p]) ^ (i : ℕ) *
              (ψ.1 ⟨y, Subgroup.mem_top _⟩ : ℂ_[p]) ^ (j : ℕ)) ∧
      ∀ s t : ℂ_[p], s ^ (p ^ n) = 1 → t ^ (p ^ n) = 1 →
        ∃ ψ : PPowerTorsionChars p (⊤ : Subgroup F) n,
          (ψ.1 ⟨x, Subgroup.mem_top _⟩ : ℂ_[p]) = s ∧ (ψ.1 ⟨y, Subgroup.mem_top _⟩ : ℂ_[p]) = t

def secondMomentThreeLinesSupport : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ → ∀ n : ℕ, 1 ≤ n →
      ∀ i j : Fin (p ^ n), ¬((i : ℕ) = 0 ∨ (j : ℕ) = 0 ∨ i = j) →
        weightQuadraticFourier p ρ ⊤ n ⟨x ^ (i : ℕ) * y ^ (j : ℕ), Subgroup.mem_top _⟩ = 0

def weightSumVanishesOnWalls : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ →
      (∃ i : Fin 3, ψ ⟨threeCusps x y i, Subgroup.mem_top _⟩ = 1) → cohomologyWeightQuadratic p ρ ⊤ ψ = 0

def levelSubgroupWeightsOfVanishing : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    (∀ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → cohomologyWeightQuadratic p ρ ⊤ ψ = 0) →
    ∀ (m : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : zmodPrimePowHomKernel p F m → ℂ_[p]),
      IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → φ ≠ 0 → isCyclotomicEigenHom p ρ (zmodPrimePowHomKernel p F m) H k φ →
        k = 0 ∨ k = 1

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
