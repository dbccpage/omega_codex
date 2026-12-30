import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part10


noncomputable section

namespace ProPGrothendieck.MotivicMarkedExtensions.X
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)

def EtaNormClaimAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (η : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ), 2 ≤ p → Continuous η → IsTrivialOrChiOnInertia η → DominatesAtConjugates η → ∀ᶠ σ in 𝓝 1, η σ = cy p K Ω σ

end ProPGrothendieck.MotivicMarkedExtensions.X
