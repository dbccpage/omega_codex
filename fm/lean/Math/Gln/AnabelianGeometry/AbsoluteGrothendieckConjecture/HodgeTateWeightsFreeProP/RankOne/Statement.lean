import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev padicIntToPadicComplex (a : ℤ_[p]) : ℂ_[p] := (rankOneBaseCp p).ι a

abbrev padicLogPadicComplex (u : ℂ_[p]) : ℂ_[p] := padicLogSeries p u

abbrev toTopSubgroup {F : Type} [Group F] (g : F) : (⊤ : Subgroup F) := ⟨g, Subgroup.mem_top g⟩

def isCrossedHomLine {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (φ : (⊤ : Subgroup F) → ℂ_[p])
    (H : Subgroup (padicInertiaSubgroup p)) (c : padicInertiaSubgroup p → ℂ_[p]) : Prop :=
  φ ∈ crossedHomSubmodule p ⊤ ψ ∧ φ ∉ coboundarySubmodule p ⊤ ψ ∧
    (∀ f ∈ crossedHomSubmodule p ⊤ ψ, ∃ a : ℂ_[p], f - a • φ ∈ coboundarySubmodule p ⊤ ψ) ∧
    (∃ G0 : Subgroup (padicInertiaSubgroup p), IsOpen (G0 : Set (padicInertiaSubgroup p)) ∧
      ∀ σ ∈ G0, ∀ v, σ • φ v = φ v) ∧
    IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ PreservesSubgroupChar p ρ H ⊤ ψ ∧
    ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H →
      (fun v : (⊤ : Subgroup F) => φ (toTopSubgroup (ρ σ (v : F))) - c σ * ((σ : padicInertiaSubgroup p) • φ v))
        ∈ coboundarySubmodule p ⊤ ψ

def isOffWalls {F : Type} [Group F] (x y : F) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) : Prop :=
  ∀ i : Fin 3, ψ (toTopSubgroup (threeCusps x y i)) ≠ 1

def lineExistence : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ → p ≠ 2 →
    ∀ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → ψ ≠ 1 →
      (∃ φ H c, isCrossedHomLine p ρ ψ φ H c) ∧
      (∀ φ H c, isCrossedHomLine p ρ ψ φ H c → ∃ w : ℤ, HasCohomologyWeights p ρ ⊤ ψ 1 ![w] ∧
        ∃ G' : Subgroup (padicInertiaSubgroup p), IsOpen (G' : Set (padicInertiaSubgroup p)) ∧ G' ≤ H ∧
          ∃ a : ℂ_[p], ∀ σ ∈ G', padicLogPadicComplex p (c σ) -
            (w : ℂ_[p]) * padicLogPadicComplex p (padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ)) = σ • a - a) ∧
      (∀ φ H c φ' H' c', isCrossedHomLine p ρ ψ φ H c → isCrossedHomLine p ρ ψ⁻¹ φ' H' c' →
        ∀ τ : padicAbsGaloisGroup p, ((padicCyclotomicChar (p := p) τ : ℤ_[p]ˣ) : ℤ_[p]) = -1 →
        ∃ G' : Subgroup (padicInertiaSubgroup p), IsOpen (G' : Set (padicInertiaSubgroup p)) ∧ G' ≤ H ⊓ H' ∧
          ∀ σ ∈ G', c' σ = τ • c σ)

def lineFactorOnWall : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → ψ ≠ 1 →
      ∀ i : Fin 3, ψ (toTopSubgroup (threeCusps x y i)) = 1 →
      ∀ φ H c, isCrossedHomLine p ρ ψ φ H c →
        ∃ G' : Subgroup (padicInertiaSubgroup p), IsOpen (G' : Set (padicInertiaSubgroup p)) ∧ G' ≤ H ∧ ∃ m : ℕ, ∀ σ ∈ G',
          c σ ^ (p ^ m) = padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ) ^ (p ^ m)

def lineFactorDuality : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → isOffWalls p x y ψ →
      ∀ φ H c φ' H' c', isCrossedHomLine p ρ ψ φ H c → isCrossedHomLine p ρ ψ⁻¹ φ' H' c' →
        ∃ G' : Subgroup (padicInertiaSubgroup p), IsOpen (G' : Set (padicInertiaSubgroup p)) ∧ G' ≤ H ⊓ H' ∧
          ∀ σ ∈ G', c σ * c' σ = padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ)

def lineFactorRankThree : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ → p ≠ 2 →
    ∀ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → isOffWalls p x y ψ →
      ∀ φ H c, isCrossedHomLine p ρ ψ φ H c →
      ∀ G' : Subgroup (padicInertiaSubgroup p), IsOpen (G' : Set (padicInertiaSubgroup p)) → G' ≤ H →
        (∀ σ ∈ G', ‖inertiaCyclotomicCharVal p σ - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 ∧ ‖c σ - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) →
      ∀ N : ℕ, ∃ (b : Fin 3 → ℤ_[p]) (g : Fin 3 → padicInertiaSubgroup p),
        (∀ i, ‖b i - 1‖ ≤ (p : ℝ)⁻¹ ^ N ∧ g i ∈ G') ∧
        ∀ a : Fin 3 → ℤ_[p],
          (∑ i, padicIntToPadicComplex p (a i) * padicLogPadicComplex p (padicIntToPadicComplex p (b i * inertiaCyclotomicCharVal p (g i))) = 0 ∧
           ∑ i, padicIntToPadicComplex p (a i) * padicLogPadicComplex p (padicIntToPadicComplex p (b i) * c (g i)) = 0) → a = 0

def lineFactorMultiplicative : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ →
      ∀ φ H c, isCrossedHomLine p ρ ψ φ H c →
        ∃ G' : Subgroup (padicInertiaSubgroup p), IsOpen (G' : Set (padicInertiaSubgroup p)) ∧ G' ≤ H ∧
          (∀ σ ∈ G', c σ ≠ 0) ∧ ∀ σ ∈ G', ∀ τ ∈ G', c (σ * τ) = c σ * c τ

def lineFactorWeightMul : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ → p ≠ 2 →
    ∀ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → ψ ≠ 1 →
      ∀ φ H c, isCrossedHomLine p ρ ψ φ H c → ∃ w : ℤ, HasCohomologyWeights p ρ ⊤ ψ 1 ![w] ∧
        ∃ G'' : Subgroup (padicInertiaSubgroup p), IsOpen (G'' : Set (padicInertiaSubgroup p)) ∧ G'' ≤ H ∧
          ∃ l : ℂ_[p], l ≠ 0 ∧ ∀ σ ∈ G'', c σ * l = cyclotomicCharPow p σ w * (σ • l)

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
