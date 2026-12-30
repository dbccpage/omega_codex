import Mathlib

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
section
variable {R β : Type} [CommRing R] [Fintype β] [DecidableEq β]
structure FAlg (a : Option β → Matrix β β R) : Prop where
  mul : ∀ c i, a c * a (some i) = ∑ x, a c x i • a (some x)
  sym : ∀ c i x, a (some c) x i = a (some i) x c
  comm : ∀ c c', Commute (a c) (a c')
def fT (a : Option β → Matrix β β R) : Matrix β β R := fun x x' => trace (a none * a (some x) * a (some x'))
def fP (a : Option β → Matrix β β R) (n : ℕ) : Matrix β β R := fun x' x => (a (some x) ^ n) x' x
end
def FiniteAlgebraMatrixProperty : Prop := ∀ (R S β : Type) [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S] [Fintype β] [DecidableEq β] (y : R →+* S) (fr : β → S) (h : S)
  (a : Option β → Matrix β β R), h ≠ 0 → (∀ c i, h * c.elim 1 fr * fr i = ∑ x, y (a c x i) * fr x) → (∀ p : β → R, ∑ i, y (p i) * fr i = 0 → p = 0) →
  (∃ q ≠ 0, ∃ p : β → R, y q * 1 = ∑ i, y (p i) * fr i) → FAlg a ∧ (fT a).det ≠ 0 ∧
    ∀ n i, h ^ n * fr i = ∑ x, y ((a none ^ n) x i) * fr x ∧ h ^ n * fr i ^ (n + 1) = ∑ x, y (fP a n x i) * fr x
def FiniteAlgebraPropertyFr : Prop := ∀ (R β : Type) [CommRing R] [Fintype β] [DecidableEq β] (a : Option β → Matrix β β R) (p K n : ℕ) [Fact p.Prime] [CharP R p], FAlg a →
  n + 1 = p ^ K → (∃ L : Matrix β β R, (fT a).map (· ^ (n + 1)) = L * a none * a none ^ n * fP a n) ∧
    (∀ c, fT a * (a c ^ (n + 1) * fP a n) = fT a * (fP a n * (a c).map (· ^ (n + 1)))) ∧ ∀ c, a (some c) ^ (n + 1) = ∑ x, fP a n x c • a (some x)
def FiniteAlgebraReductionProperty : Prop := ∀ (k P Q : Type) [Field k] [CommRing P] [Algebra k P] [IsReduced P] [Module.Finite k P] [AddCommGroup Q] [Module k Q] [Module P Q]
  [IsScalarTower k P Q] [Module.Finite k Q], ∃ e : P, e * e = e ∧ (∀ x : Q, e • x = 0) ∧
    Module.finrank k (LinearMap.ker (LinearMap.mulLeft k e)) ≤ Module.finrank k Q
def FiniteAlgebraIdempotentStatement : Prop := ∀ (k R β ν : Type) [Field k] [Fintype k] [CommRing R] [Algebra k R] [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν] [Nonempty ν]
  (a : Option β → Matrix β β R) (ε : R →ₐ[k] k) (ψ : R →ₐ[k] Matrix ν ν k) (K : ℕ), FAlg a → (∀ r, ε r = 0 → IsNilpotent (ψ r)) →
  ∃ g : Matrix β β R, 2 * ((fT a).map ε).rank ≤ (g.map ε).rank + Fintype.card β ∧ ∀ i : Option β, ∃ u : Option β → R,
    (g * i.elim 1 (fun i => a (some i))).map ψ = (∑ c, u c • c.elim 1 (fun c => a (some c)) ^ Fintype.card k ^ K).map ψ
def GridPointOffZeros : Prop := ∀ (K V β : Type) [Field K] [CharZero K] [Fintype V] [Fintype β] [DecidableEq β] (T : Matrix β β (MvPolynomial V K)) (d : ℕ), T.det ≠ 0 →
  (∀ x x' v, (T x x').degreeOf v ≤ d) → ∃ s : V → ℕ, (∀ v, s v ≤ Fintype.card β * d) ∧ (T.map (MvPolynomial.eval fun v => (s v : K))).det ≠ 0

end MumfordTateTateForms.LU
