import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.FixedPointSystem
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierFamily.TorsionSystem

noncomputable section

namespace PadicSections
namespace G

def HasKloostermanJacobianTorsion (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [Fintype F] (c d : F) : Prop :=
  ∃ (J : Type) (_ : AddCommGroup J) (ρ : HE.GK (RatFunc F) →* (AddMonoid.End J)ˣ)
    (τ : ShiftScaleGroup 2 F →* (AddMonoid.End J)ˣ) (io : (AddMonoid.End J)ˣ),
    (∀ x : J, ∃ n : ℕ, (l ^ n) • x = 0) ∧ (∀ x : J, ∃ y : J, l • y = x) ∧
    {x : J | l • x = 0}.Finite ∧
    (∀ g h, ρ g * τ h = τ h * ρ g) ∧ (∀ g, ρ g * io = io * ρ g) ∧
    (∀ h : ShiftScaleGroup 2 F, io * τ h = τ (h.1, h.2⁻¹) * io) ∧
    (∀ x : J, IsOpen {g : HE.GK (RatFunc F) | ((ρ g : AddMonoid.End J) x) = x}) ∧
    (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
      ∀ g, HE.InertAt g w → ∀ x : J,
        (ρ g : AddMonoid.End J) (x + (io : AddMonoid.End J) x) = x + (io : AddMonoid.End J) x) ∧
    ∀ t₀ : F, c + d * t₀ ≠ 0 → ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
      ∀ g, HE.FrobAt g w → ∀ m : ℕ, 1 ≤ m → ∀ h : ShiftScaleGroup 2 F, ∀ n : ℕ, 1 ≤ n →
      ∀ (Mc : Type) [AddCommGroup Mc] [Module (ZMod (l ^ n)) Mc] (e : Mc ≃+ NsmulTorsion J (l ^ n))
        (T : Mc →ₗ[ZMod (l ^ n)] Mc),
        (∀ x y : Mc, ((e y : NsmulTorsion J (l ^ n)) : J) =
            ((ρ g ^ m * τ h : (AddMonoid.End J)ˣ) : AddMonoid.End J) (e x : J) →
          T y = (Fintype.card F ^ m) • x) →
        ((KloostermanFixedPointCount (c + d * t₀) m h + 2 : ℕ) : ZMod (l ^ n)) =
          1 + ((Fintype.card F ^ m : ℕ) : ZMod (l ^ n)) - LinearMap.trace (ZMod (l ^ n)) Mc T

def KloostermanJacobianTorsionExists : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 →
  ∀ c d : F, d ≠ 0 → HasKloostermanJacobianTorsion l F c d

def KloostermanTateLimit : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 →
  ∀ c d : F, d ≠ 0 → HasKloostermanJacobianTorsion l F c d → HasKloostermanTateModule l F c d

theorem kloostermanTateModuleExists_of_jacobian (hG : KloostermanJacobianTorsionExists) (hL : KloostermanTateLimit) : KloostermanTateModuleExists := by
  intro l _ hl F _ _ _ hF c d hd
  exact hL l hl F hF c d hd (hG l hl F hF c d hd)

end G
end PadicSections
