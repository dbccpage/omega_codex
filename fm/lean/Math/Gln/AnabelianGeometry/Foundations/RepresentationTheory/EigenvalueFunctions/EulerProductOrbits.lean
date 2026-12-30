import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.EulerProductPart02

noncomputable section

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open HR PowerSeries

def toF {k : Type} [Field k] (s : MonoidAlgebra ℤ kˣ) : k →₀ ℤ :=
  Finsupp.mapDomain (fun a : kˣ => (a : k)) s.coeff

def oneSubXPow {k : Type} [Field k] (a : k) (g : ℕ) : (PowerSeries k)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp) :
    IsUnit (1 - PowerSeries.C a * PowerSeries.X ^ (g + 1) : PowerSeries k)).unit

def eulerP {k : Type} [Field k] (g : ℕ) (n : k →₀ ℤ) : (PowerSeries k)ˣ :=
  n.prod (fun a m => (oneSubXPow a g) ^ (-m))

abbrev Orb {X : Type} (ph : Equiv.Perm X) : Type :=
  Quotient (MulAction.orbitRel (Subgroup.zpowers ph) X)

def len {X : Type} (ph : Equiv.Perm X) (O : Orb ph) : ℕ :=
  Function.minimalPeriod ⇑ph (Quotient.out O)

def EulerProductOrbitTruncation : Prop :=
  ∀ (PP : ValuationSubring Qb) (X : Type) (ph : Equiv.Perm X),
    (∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(ph ^ j)).Finite) →
  ∀ e : ℕ → X → UnitsGroupRing₂,
    (∀ j : ℕ, 1 ≤ j → ∀ x, (ph ^ j) x = x →
      (∀ y ∈ (e j x).coeff.support, (y : Qb) ∈ PP) ∧
      (∀ i : ℕ, 1 ≤ i → e (j * i) x = groupRingPowerMap i (e j x)) ∧ e j (ph x) = e j x) →
  ∀ n : UnitsGroupRing₂, (∀ y ∈ n.coeff.support, (y : Qb) ∈ PP) →
    (∀ j : ℕ, 1 ≤ j → groupRingSumHom (groupRingPowerMap j n) = ∑ᶠ x ∈ Function.fixedPoints ⇑(ph ^ j), groupRingSumHom (e j x)) →
  ∀ M j : ℕ, j ≤ M →
    coeff j (eulerP 0 (toF (uMap PP n)) : PowerSeries (IsLocalRing.ResidueField PP)) =
      coeff j ((∏ᶠ O ∈ {O : Orb ph | 1 ≤ len ph O ∧ len ph O ≤ M},
        eulerP (len ph O - 1) (toF (uMap PP (e (len ph O) (Quotient.out O))))) :
          PowerSeries (IsLocalRing.ResidueField PP))

end VirtualEigenvalueFunctions₂
end G
end PadicSections

end
