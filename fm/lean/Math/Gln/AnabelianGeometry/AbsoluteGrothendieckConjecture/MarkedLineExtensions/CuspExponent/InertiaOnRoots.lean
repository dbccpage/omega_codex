import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverStatement

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Un
open AbsoluteGrothendieck.LocalLinesDensityOne
noncomputable section

def InertiaMovesRootsAtPoint : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (a : Ω) (M : ℕ+) (ζ : Ω),
    IsPlaceOverPoint K O a → IsPrimitiveRoot ζ (M : ℕ) → ∃ ν : Ω ≃ₐ[RatFunc K] Ω, Ine K O ν ∧
      ∀ r : Ω, r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - a → ν r = ζ * r

def InertiaMovesRootsAtInfinity : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (M : ℕ+) (ζ : Ω),
    AtI K O → IsPrimitiveRoot ζ (M : ℕ) → ∃ ν : Ω ≃ₐ[RatFunc K] Ω, Ine K O ν ∧
      ∀ r : Ω, r ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → ν r = ζ * r

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Un
