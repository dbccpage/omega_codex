import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

namespace PadicSections
namespace G

open HR

noncomputable def brauerValue (i : ℕ) (e : UnitsGroupRing₂) : Qb := groupRingSumHom (groupRingPowerMap i e)

def IsLambdaClosedSubring {X : Type} (UU : Subring (X → UnitsGroupRing₂)) : Prop :=
  ∀ e ∈ UU, ∀ i : ℕ, (fun x => groupRingLambdaCoeff i (e x)) ∈ UU

def BrauerValuesInjective : Prop := ∀ e e' : UnitsGroupRing₂, (∀ i : ℕ, 1 ≤ i → brauerValue i e = brauerValue i e') → e = e'

def LambdaClosedAdamsClosed : Prop := ∀ (X : Type) (UU : Subring (X → UnitsGroupRing₂)), IsLambdaClosedSubring UU →
  (∀ e ∈ UU, ∀ μ : ℕ, 1 ≤ μ → (fun x => groupRingPowerMap μ (e x)) ∈ UU) ∧
  ∀ (m : ℕ) (al : X → Qbˣ) (hit : X → Prop) [DecidablePred hit], 1 ≤ m → (∀ x, al x ^ m = 1) →
    (fun x => if hit x then MonoidAlgebra.single (al x) (1 : ℤ) else 0) ∈ UU →
    (fun x => if hit x then MonoidAlgebra.single (al x)⁻¹ (1 : ℤ) else 0) ∈ UU

noncomputable def permutationElement {Y : Type} [Fintype Y] [DecidableEq Y] (ph : Equiv.Perm Y) (m : Y → ℤ) : UnitsGroupRing₂ :=
  ∑ᶠ o : Quotient (Equiv.Perm.SameCycle.setoid ph),
    m o.out • ∑ᶠ z : rootsOfUnity (Function.minimalPeriod ph o.out) Qb,
      MonoidAlgebra.single (z : Qbˣ) (1 : ℤ)

def BrauerValuePermFixedPoints : Prop := ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (ph : Equiv.Perm Y) (m : Y → ℤ),
  (∀ y, m (ph y) = m y) → ∀ i : ℕ,
    brauerValue i (permutationElement ph m) = ((∑ y ∈ Finset.univ.filter (fun y => (ph ^ i) y = y), m y : ℤ) : Qb)

def RegularElementMemOfCoprimeMultiple : Prop := ∀ (X : Type) (UU : Subring (X → UnitsGroupRing₂)) (r a c : ℕ) (ch : X → Qbˣ), IsLambdaClosedSubring UU →
  r.Prime → 1 ≤ c → Nat.Coprime c r → (∀ x, ch x ^ (r ^ a) = 1) →
  (fun x => (c : ℤ) • ∑ i ∈ Finset.range (r ^ a), MonoidAlgebra.single (ch x ^ i) (1 : ℤ)) ∈ UU →
  (fun x => ∑ i ∈ Finset.range (r ^ a), MonoidAlgebra.single (ch x ^ i) (1 : ℤ)) ∈ UU

end G
end PadicSections
