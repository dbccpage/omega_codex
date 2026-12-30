import Gln.AbelianVarieties.ThetaFunctions.EmbeddedTorus.TorsionAction

namespace ConjugateThetaModels

open Five TorusPolarisation ThetaAlgebraization AnalyticThetaSeries.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def Sec (Ω : Matrix n n ℂ) (L : AddSubgroup (RationalVectorPair n)) (F : V n → ℂ) : Prop :=
  Hol Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ tr 1 (re b) F = ε • F

structure AlgebraicThetaWithGaloisLaw {M : Fld} (E : ℚ → Qb) (θ : RationalVectorPair n → Qb) (Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ IntegralVectors₂ n)) :
    Prop where
  tht : ∀ r, 2 ≤ r → ThetaRelations₂ r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, Acts E θ g.1 N U ∧ ∀ a : RationalVectorPair n, N • a ∈ IntegralVectors₂ n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset Qb, ∀ g : Gal M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  unr : ∃ m, ∀ g : Gal M, InertAbove m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  cx : ∀ e : Qb →+* ℂ, ∃ Ω F, InSiegelHalfSpace₂ Ω ∧ Sec Ω (IntegralVectors₂ n) F ∧ ∀ N : ℕ, N ≠ 0 → ∃ U : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n,
    (∀ l ∈ IntegralVectors₂ n, U l ∈ IntegralVectors₂ n) ∧ ∀ a, N • a ∈ IntegralVectors₂ n → e (θ a) = F (re (U a)) ∧
      ∀ b, N • b ∈ IntegralVectors₂ n → e (E (sy a b)) = ex (sy (U a) (U b))

structure ComplexPlaceModel (e : Qb →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ → Qb) (θ : RationalVectorPair n → Qb) : Prop where
  sg : InSiegelHalfSpace₂ Ω
  ex : ∀ t, e (E t) = ex t
  th : ∀ a, ThetaSeriesValue Ω (re a) = c * e (θ a)

end ConjugateThetaModels
