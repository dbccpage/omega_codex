import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.ComponentSums
noncomputable section

def valuationRingExtends : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] (ι : K →+* Ω) (P : ValuationSubring K),
    ∃ O : ValuationSubring Ω, O.comap ι = P

def trdegOneIsFunctionField : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
    (R : IntermediateField k Ω), R.FG → Algebra.trdeg k R = 1 → ∀ u : R, Transcendental k u →
    ∃ (_ : Algebra (RatFunc k) R) (_ : IsScalarTower k (RatFunc k) R), FiniteDimensional (RatFunc k) R ∧
      algebraMap (RatFunc k) R RatFunc.X = u

open AbsoluteGrothendieck.L0 in
def mutualSpecializationEmbedding (p : ℕ) [Fact p.Prime] : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] (n : ℕ)
    (y y' : Fin n → Ω), y ≠ 0 → y' ≠ 0 → Spec p y y' → Spec p y' y →
    ∃ φ : Rat p y →ₐ[ℂ_[p]] Ω, ∀ (j k : Fin n) (r : Rat p y), (r : Ω) = y j / y k → φ r = y' j / y' k

end
end AbsoluteGrothendieck.TowerFormsPoints.ComponentSums
