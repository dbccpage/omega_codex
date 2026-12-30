import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.Defs

namespace ThetaAlgebraization

open Matrix MvPolynomial AnalyticThetaSeries.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev RationalVectorPair (n : Type) : Type := (n → ℚ) × (n → ℚ)

def sy (a b : RationalVectorPair n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def IntegralVectors₂ (n : Type) : AddSubgroup (RationalVectorPair n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def pq {m : ℕ} (b : ThetaIndex n m) : RationalVectorPair n := (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def re (a : RationalVectorPair n) : V n := (fun i => a.1 i, fun i => a.2 i)

structure ThetaRelations₂ (r : ℕ) (e : ℚ → k) (θ : RationalVectorPair n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  per : ∀ a, ∀ l ∈ IntegralVectors₂ n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + sy a l) * θ a
  riemannTheta₂ : ∃ c : ThetaIndex n r → ℚ, ∀ a : Fin (2 * r) → RationalVectorPair n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + sy (pq b) (∑ j, a j)) * ∏ i, θ (a i + pq b)

def Supp (r : ℕ) (θ : RationalVectorPair n → k) : Prop := ∀ a, ∃ b, r • b ∈ IntegralVectors₂ n ∧ θ (a + b) ≠ 0

def thetaCoordinate₂ (m : ℕ) (e : ℚ → k) (θ : RationalVectorPair n → k) (a : RationalVectorPair n) (b : ThetaIndex n m) : k :=
  e (sy (pq b) (m • a)) * θ (m • a + pq b)

end ThetaAlgebraization
