import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def eigenHomPsiPart : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ (m : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : zmodPrimePowHomKernel p F m → ℂ_[p]),
      IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → φ ≠ 0 → isCyclotomicEigenHom p ρ (zmodPrimePowHomKernel p F m) H k φ →
      ∃ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ ∧
        (∀ u : zmodPrimePowHomKernel p F m, ψ ⟨u, Subgroup.mem_top _⟩ = 1) ∧
        ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H ∧
          PreservesSubgroupChar p ρ H' ⊤ ψ ∧
          ∃ φ' : zmodPrimePowHomKernel p F m → ℂ_[p], φ' ≠ 0 ∧ isCyclotomicEigenHom p ρ (zmodPrimePowHomKernel p F m) H' k φ' ∧
            ∀ (g : F) (u : zmodPrimePowHomKernel p F m) (h : g * u * g⁻¹ ∈ zmodPrimePowHomKernel p F m),
              φ' ⟨g * u * g⁻¹, h⟩ = (ψ ⟨g, Subgroup.mem_top g⟩ : ℂ_[p]) * φ' u

def psiPartWeightIsWeight : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ → p ≠ 2 →
    ∀ (m : ℕ) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ), IsPPowerOrderChar p ⊤ ψ →
      (∀ u : zmodPrimePowHomKernel p F m, ψ ⟨u, Subgroup.mem_top _⟩ = 1) →
    ∀ (H' : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ' : zmodPrimePowHomKernel p F m → ℂ_[p]),
      IsOpen (H' : Set (padicInertiaSubgroup p)) → H' ≤ H0 → PreservesSubgroupChar p ρ H' ⊤ ψ →
      φ' ≠ 0 → isCyclotomicEigenHom p ρ (zmodPrimePowHomKernel p F m) H' k φ' →
      (∀ (g : F) (u : zmodPrimePowHomKernel p F m) (h : g * u * g⁻¹ ∈ zmodPrimePowHomKernel p F m),
        φ' ⟨g * u * g⁻¹, h⟩ = (ψ ⟨g, Subgroup.mem_top g⟩ : ℂ_[p]) * φ' u) →
      ∀ (d : ℕ) (ks : Fin d → ℤ), HasCohomologyWeights p ρ ⊤ ψ d ks → ∃ i, ks i = k

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
