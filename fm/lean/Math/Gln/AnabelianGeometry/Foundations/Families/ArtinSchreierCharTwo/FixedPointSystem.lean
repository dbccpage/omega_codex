import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.Statements
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem

noncomputable section

namespace PadicSections
namespace G

def KloostermanFixedPointCount {F : Type} [Field F] [Fintype F] (a₀ : F) (m : ℕ) (h : ShiftScaleGroup 2 F) : ℕ :=
  Set.ncard {P : AlgebraicClosure F × AlgebraicClosure F | P.1 ≠ 0 ∧
    P.2 ^ 2 + P.2 = P.1 ^ 21 + (algebraMap F _ a₀ / P.1) ^ 21 ∧
    algebraMap F _ ((h.2 : F) ^ 3) * P.1 ^ (Fintype.card F ^ m) = P.1 ∧
    P.2 ^ (Fintype.card F ^ m) + ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) = P.2}

def KloostermanWeight {F : Type} [Field F] (χ : F → AlgebraicClosure ℚ) (h : ShiftScaleGroup 2 F) :
    AlgebraicClosure ℚ :=
  (-1) ^ (Multiplicative.toAdd h.1).val * χ ((h.2⁻¹ : Fˣ) : F)

def HasKloostermanTateModule (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [Fintype F] (c d : F) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℤ_[l] M) (_ : Module.Free ℤ_[l] M)
    (_ : Module.Finite ℤ_[l] M) (ρ : HE.GK (RatFunc F) →* (M ≃ₗ[ℤ_[l]] M))
    (τ : ShiftScaleGroup 2 F →* (M ≃ₗ[ℤ_[l]] M)) (io : M ≃ₗ[ℤ_[l]] M),
    (∀ g h, ρ g * τ h = τ h * ρ g) ∧ (∀ g, ρ g * io = io * ρ g) ∧
    (∀ h : ShiftScaleGroup 2 F, io * τ h = τ (h.1, h.2⁻¹) * io) ∧
    (∀ n : ℕ, ∃ U : Subgroup (HE.GK (RatFunc F)), IsOpen (U : Set (HE.GK (RatFunc F))) ∧
      ∀ g ∈ U, ∀ x : M, ∃ y : M, ρ g x - x = ((l : ℤ_[l]) ^ n) • y) ∧
    (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
      ∀ g, HE.InertAt g w → ∀ x : M, io (ρ g x - x) + (ρ g x - x) = 0) ∧
    ∀ t₀ : F, c + d * t₀ ≠ 0 → ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
      ∀ g, HE.FrobAt g w → ∀ m : ℕ, 1 ≤ m → ∀ h : ShiftScaleGroup 2 F,
        LinearMap.trace ℤ_[l] M ((ρ g ^ m * τ h : M ≃ₗ[ℤ_[l]] M) : M →ₗ[ℤ_[l]] M) =
          ((Fintype.card F ^ m : ℕ) : ℤ_[l]) - 1 - (KloostermanFixedPointCount (c + d * t₀) m h : ℤ_[l])

open Classical in
def KloostermanCountAt {F : Type} [Field F] [Fintype F] (ψ χ : F → AlgebraicClosure ℚ) (a₀ : F) : Prop :=
  ∃ α β : AlgebraicClosure ℚ, α + β = -TwistedKloostermanSum ψ χ (a₀ ^ 21) ∧ α * β = 64 * χ (a₀ ^ 21) ∧
    ∀ m : ℕ, 1 ≤ m →
      (∑ h : ShiftScaleGroup 2 F, KloostermanWeight χ h *
        (((Fintype.card F ^ m : ℕ) : AlgebraicClosure ℚ) - 1 - (KloostermanFixedPointCount a₀ m h : AlgebraicClosure ℚ))) /
        ((2 * (Fintype.card F - 1) : ℕ) : AlgebraicClosure ℚ) = α ^ m + β ^ m

def KloostermanTateModuleExists : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 →
  ∀ c d : F, d ≠ 0 → HasKloostermanTateModule l F c d

def KloostermanCount : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 →
  ∀ ψ χ : F → AlgebraicClosure ℚ, IsTraceAddChar 2 ψ → IsOrderTwentyOneChar χ → ∀ a₀ : F, a₀ ≠ 0 → KloostermanCountAt ψ χ a₀

def KloostermanRankTwo : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 →
  ∀ ψ χ : F → AlgebraicClosure ℚ, IsTraceAddChar 2 ψ → IsOrderTwentyOneChar χ → ∀ c d : F, d ≠ 0 →
  HasKloostermanTateModule l F c d → (∀ a₀ : F, a₀ ≠ 0 → KloostermanCountAt ψ χ a₀) →
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (_ : TopologicalSpace E) (_ : IsModuleTopology ℚ_[l] E)
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E), IsIntegralUnramifiedOffInfty l V ∧
    ∀ t₀ : F, c + d * t₀ ≠ 0 → ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
      ∀ g, HE.FrobAt g w →
        algebraMap E (AlgebraicClosure E) (HE.tau V g) = ι (NormalizedKloostermanSq ψ χ (c + d * t₀))

theorem artinSchreierIsotypicFamily_of_kloosterman (hS : KloostermanTateModuleExists) (hC : KloostermanCount) (hL : KloostermanRankTwo) : ArtinSchreierIsotypicFamily := by
  intro l _ hl F _ _ _ hF ψ χ hψ hχ c d hd
  exact hL l hl F hF ψ χ hψ hχ c d hd (hS l hl F hF c d hd) (hC F hF ψ χ hψ hχ)

end G
end PadicSections
