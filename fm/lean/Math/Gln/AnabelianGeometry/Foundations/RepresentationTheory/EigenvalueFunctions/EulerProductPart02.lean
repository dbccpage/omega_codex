import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open HR

def Eu : Prop :=
  ∀ (PP : ValuationSubring Qb) (X : Type) (ph : Equiv.Perm X),
    (∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(ph ^ j)).Finite) →
  ∀ (e e' : ℕ → X → UnitsGroupRing₂),
    (∀ j : ℕ, 1 ≤ j → ∀ x, (ph ^ j) x = x →
      (∀ y ∈ (e j x).coeff.support, (y : Qb) ∈ PP) ∧ (∀ y ∈ (e' j x).coeff.support, (y : Qb) ∈ PP) ∧
      (∀ i : ℕ, 1 ≤ i → e (j * i) x = groupRingPowerMap i (e j x) ∧ e' (j * i) x = groupRingPowerMap i (e' j x)) ∧
      e j (ph x) = e j x ∧ e' j (ph x) = e' j x ∧
      uMap PP (e j x) = uMap PP (e' j x)) →
  ∀ n n' : UnitsGroupRing₂, (∀ y ∈ n.coeff.support, (y : Qb) ∈ PP) → (∀ y ∈ n'.coeff.support, (y : Qb) ∈ PP) →
    (∀ j : ℕ, 1 ≤ j → groupRingSumHom (groupRingPowerMap j n) = ∑ᶠ x ∈ Function.fixedPoints ⇑(ph ^ j), groupRingSumHom (e j x)) →
    (∀ j : ℕ, 1 ≤ j → groupRingSumHom (groupRingPowerMap j n') = ∑ᶠ x ∈ Function.fixedPoints ⇑(ph ^ j), groupRingSumHom (e' j x)) →
    uMap PP n = uMap PP n'

def Pw : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 →
  ∀ N : ℕ, 1 ≤ N → ∀ c' : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ y : Qb, y ∈ PP → y ∈ IntermediateField.adjoin ℚ {z : Qb | z ^ N = 1} →
    ∀ ep : Qb, (ep = 0 ∨ ep = 1) → PP.valuation (y - ep) < 1 →
      PP.valuation (y ^ (p ^ c) - ep) ≤ PP.valuation ((p : Qb) ^ c')

end VirtualEigenvalueFunctions₂
end G
end PadicSections

end
