import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.EulerProductPart02
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.Defs

noncomputable section

namespace PadicSections
namespace G
namespace HR

open PowerSeries

def unitGroupRingBracket {k : Type} [Field k] (a : k) : MonoidAlgebra ℤ kˣ :=
  open Classical in if h : a ≠ 0 then MonoidAlgebra.single (Units.mk0 a h) 1 else 0

def weightedOrbitZeta {k X : Type} [Field k] (ph : Equiv.Perm X) (w : X → k) : PowerSeries k :=
  PowerSeries.mk fun m =>
    ∑ᶠ (E : X →₀ ℕ) (_ : (∀ x, E (ph x) = E x) ∧ (E.sum fun _ a => a) = m), E.prod fun x a => w x ^ a

def WeightedOrbitEulerProduct : Prop :=
  ∀ (PP : ValuationSubring Qb) (X : Type) (ph : Equiv.Perm X),
    (∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(ph ^ j)).Finite) →
  ∀ (Nu : Type) [Fintype Nu] (w : Nu → X → IsLocalRing.ResidueField PP) (e : ℕ → X → UnitsGroupRing₂),
    (∀ j : ℕ, 1 ≤ j → ∀ x, (ph ^ j) x = x →
      (∀ y ∈ (e j x).coeff.support, (y : Qb) ∈ PP) ∧
      (∀ i : ℕ, 1 ≤ i → e (j * i) x = groupRingPowerMap i (e j x)) ∧ e j (ph x) = e j x ∧
      uMap PP (e j x) = ∑ ν, unitGroupRingBracket (∏ i ∈ Finset.range j, w ν ((ph ^ i) x))) →
  ∀ n : UnitsGroupRing₂, (∀ y ∈ n.coeff.support, (y : Qb) ∈ PP) →
    (∀ j : ℕ, 1 ≤ j → groupRingSumHom (groupRingPowerMap j n) = ∑ᶠ x ∈ Function.fixedPoints ⇑(ph ^ j), groupRingSumHom (e j x)) →
    (EulerProductSignedSet.euler (Finsupp.mapDomain (fun a : (IsLocalRing.ResidueField PP)ˣ => (a : IsLocalRing.ResidueField PP))
        (uMap PP n).coeff) : PowerSeries (IsLocalRing.ResidueField PP)) = ∏ ν, weightedOrbitZeta ph (w ν)

end HR
end G
end PadicSections
