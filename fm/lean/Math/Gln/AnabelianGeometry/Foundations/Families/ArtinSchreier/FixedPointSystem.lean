import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes

noncomputable section

namespace PadicSections
namespace G

open Matrix

abbrev ShiftScaleGroup (p : ℕ) (F : Type) [Field F] : Type := Multiplicative (ZMod p) × Fˣ

def QuadraticFixedPointCount (p : ℕ) {F : Type} [Field F] [Fintype F] (t₀ : F) (m : ℕ) (h : ShiftScaleGroup p F) : ℕ :=
  Set.ncard {P : AlgebraicClosure F × AlgebraicClosure F |
    P.2 ^ p - P.2 = P.1 ^ (2 * (Fintype.card F - 1)) +
      algebraMap F _ t₀ * P.1 ^ (Fintype.card F - 1) ∧
    algebraMap F _ (h.2 : F) * P.1 ^ (Fintype.card F ^ m) = P.1 ∧
    P.2 ^ (Fintype.card F ^ m) + ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) = P.2}

def QuadraticFamilyWeight (p : ℕ) {F : Type} [Field F] (ψ χ : F → AlgebraicClosure ℚ) (h : ShiftScaleGroup p F) :
    AlgebraicClosure ℚ :=
  ψ (-((Multiplicative.toAdd h.1).val : F) / 2) * χ ((h.2⁻¹ : Fˣ) : F)

def HasQuadraticFamilyTateModule (l p : ℕ) [Fact l.Prime] (F : Type) [Field F] [Fintype F] : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℤ_[l] M) (_ : Module.Free ℤ_[l] M)
    (_ : Module.Finite ℤ_[l] M) (ρ : HE.GK (RatFunc F) →* (M ≃ₗ[ℤ_[l]] M))
    (τ : ShiftScaleGroup p F →* (M ≃ₗ[ℤ_[l]] M)),
    (∀ g h, ρ g * τ h = τ h * ρ g) ∧
    (∀ c : ℕ, ∃ U : Subgroup (HE.GK (RatFunc F)), IsOpen (U : Set (HE.GK (RatFunc F))) ∧
      ∀ g ∈ U, ∀ x : M, ∃ y : M, ρ g x - x = ((l : ℤ_[l]) ^ c) • y) ∧
    (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
      ∀ g, HE.InertAt g w → ρ g = 1) ∧
    ∀ t₀ : F, ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
      ∀ g, HE.FrobAt g w → ∀ m : ℕ, 1 ≤ m → ∀ h : ShiftScaleGroup p F,
        LinearMap.trace ℤ_[l] M ((ρ g ^ m * τ h : M ≃ₗ[ℤ_[l]] M) : M →ₗ[ℤ_[l]] M) =
          ((Fintype.card F ^ m : ℕ) : ℤ_[l]) - (QuadraticFixedPointCount p t₀ m h : ℤ_[l])

open Classical in
def QuadraticFamilyCountAt (p : ℕ) [NeZero p] {F : Type} [Field F] [Fintype F] (ψ χ : F → AlgebraicClosure ℚ) (t₀ : F) :
    Prop :=
  QuadraticGaussSumProduct ψ χ t₀ ≠ 0 ∧ ∃ α β : AlgebraicClosure ℚ, α + β = -TwistedQuadraticSum ψ χ t₀ ∧ α * β = QuadraticGaussSumProduct ψ χ t₀ ∧
    ∀ m : ℕ, 1 ≤ m →
      (∑ h : ShiftScaleGroup p F, QuadraticFamilyWeight p ψ χ h *
        (((Fintype.card F ^ m : ℕ) : AlgebraicClosure ℚ) - (QuadraticFixedPointCount p t₀ m h : AlgebraicClosure ℚ))) /
        ((p * (Fintype.card F - 1) : ℕ) : AlgebraicClosure ℚ) = α ^ m + β ^ m

def HasQuadraticIsotypicRep (l : ℕ) [Fact l.Prime] {F : Type} [Field F] [Fintype F] (ψ χ : F → AlgebraicClosure ℚ) :
    Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (_ : TopologicalSpace E) (_ : IsModuleTopology ℚ_[l] E)
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (V : HE.GK (RatFunc F) →* GeneralLinearGroup (Fin 2) E), IsIntegralUnramifiedOffInfty l V ∧
    ∀ t₀ : F, ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
      ∀ g, HE.FrobAt g w →
        algebraMap E (AlgebraicClosure E) (HE.tau V g) = ι (TwistedQuadraticSum ψ χ t₀ ^ 2 / QuadraticGaussSumProduct ψ χ t₀)

def QuadraticFamilyTateModuleExists : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → p ≠ 2 → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 → HasQuadraticFamilyTateModule l p F

def QuadraticFamilyCount : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → p ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
  ∀ ψ χ : F → AlgebraicClosure ℚ, IsTraceAddChar p ψ → IsFaithfulMulChar χ → ∀ t₀ : F, QuadraticFamilyCountAt p ψ χ t₀

def QuadraticFamilyRankTwo : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime] [NeZero p], p.Prime → p ≠ 2 → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
  ∀ ψ χ : F → AlgebraicClosure ℚ, IsTraceAddChar p ψ → IsFaithfulMulChar χ →
    HasQuadraticFamilyTateModule l p F → (∀ t₀ : F, QuadraticFamilyCountAt p ψ χ t₀) → HasQuadraticIsotypicRep l ψ χ

theorem quadraticFamilyIsotypicRep_of_tate_count_rankTwo (hS : QuadraticFamilyTateModuleExists) (hC : QuadraticFamilyCount) (hL : QuadraticFamilyRankTwo) : QuadraticFamilyIsotypicRep := by
  intro l p _ hp hp2 hlp F _ _ _ hF ψ χ hψ hχ
  haveI : NeZero p := ⟨hp.ne_zero⟩
  exact hL l p hp hp2 hlp F hF ψ χ hψ hχ (hS l p hp hp2 hlp F hF) (hC p hp hp2 F hF ψ χ hψ hχ)

end G
end PadicSections
