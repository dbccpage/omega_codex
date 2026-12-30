import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.CharacterDefs

namespace AbsoluteGrothendieck.VirtualCharacterLemmas
noncomputable section

def IrreducibleCharactersComplete : Prop := ∀ (G : Type) [Group G] [Fintype G] (f : G → ℂ),
    (∀ g h, f (g * h * g⁻¹) = f h) → (∀ ξ, Irr ξ → ip f ξ = 0) → f = 0
def BesselInequalityFinite : Prop := ∀ (G : Type) [Fintype G] [Nonempty G] (ι : Type) (s : Finset ι)
    (e : ι → G → ℂ) (f : G → ℂ), (∀ i ∈ s, ip (e i) (e i) = 1) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ip (e i) (e j) = 0) →
    ∑ i ∈ s, ‖ip f (e i)‖ ^ 2 ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g, ‖f g‖ ^ 2
def IntegralityStatement : Prop := ∀ (G : Type) [Group G] [Fintype G] (f : G → ℂ),
    (∀ g h, f (g * h * g⁻¹) = f h) → (∀ ξ, Irr ξ → ∃ k : ℤ, ip f ξ = k) → IsVirtualCharacter f

end
end AbsoluteGrothendieck.VirtualCharacterLemmas
