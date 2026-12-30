import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.Defs

namespace PadicSections
namespace G
namespace EulerProductIntegrality

open PowerSeries PadicSections.G.EulerProductSignedSet

noncomputable section

def res {F : Type} [Field F] (O : ValuationSubring F) (a : F) : IsLocalRing.ResidueField O :=
  open Classical in if h : a ∈ O then IsLocalRing.residue O ⟨a, h⟩ else 0

def EulerProductIntegralRankOne : Prop :=
  ∀ (F : Type) [Field F] (O : ValuationSubring F),
    (∀ d a : F, d ≠ 0 → (∀ j : ℕ, d * a ^ j ∈ O) → a ∈ O) → ∀ n : F →₀ ℤ,
    (∀ j, coeff j (euler n : PowerSeries F) ∈ O) →
    (∀ j, coeff j ((euler n)⁻¹ : (PowerSeries F)ˣ).1 ∈ O) →
    ∀ a ∈ n.support, a ∈ O

def ThirdPartProposition : Prop :=
  ∀ (F : Type) [Field F] (O : ValuationSubring F) (n : F →₀ ℤ), (∀ a ∈ n.support, a ∈ O) →
    ∀ j : ℕ, ∃ h : coeff j (euler n : PowerSeries F) ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ =
        coeff j (euler (Finsupp.mapDomain (res O) n) : PowerSeries (IsLocalRing.ResidueField O))

def EulerProductDeterminesSignedSet : Prop :=
  ∀ (F : Type) [Field F] (n n' : F →₀ ℤ), euler n = euler n' → n.erase 0 = n'.erase 0

end

end EulerProductIntegrality
end G
end PadicSections
