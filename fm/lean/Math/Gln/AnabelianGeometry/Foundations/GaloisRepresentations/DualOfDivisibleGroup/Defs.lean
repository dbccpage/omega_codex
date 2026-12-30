import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierFamily.TorsionSystem

noncomputable section

namespace PadicSections
namespace G

abbrev PadicQuotientInt (l : ℕ) [Fact l.Prime] : Type :=
  ℚ_[l] ⧸ LinearMap.range (Algebra.linearMap ℤ_[l] ℚ_[l])

def DivisiblePrimaryStructure : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (J : Type) [AddCommGroup J],
    (∀ x : J, ∃ c : ℕ, (l ^ c) • x = 0) → (∀ x : J, ∃ y : J, l • y = x) →
    {x : J | l • x = 0}.Finite → ∃ r : ℕ, Nonempty (J ≃+ (Fin r → PadicQuotientInt l))

def PruferEndEqSmul : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (f : PadicQuotientInt l →+ PadicQuotientInt l), ∃ a : ℤ_[l], ∀ x, f x = a • x

def RationalPlaceResidueCard : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (t₀ : F) (w : ValuationSubring (HE.Cl (RatFunc F))),
    w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
    Nat.card (IsLocalRing.ResidueField (HE.below w)) = Fintype.card F


end G
end PadicSections
