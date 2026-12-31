import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.HodgeFamilies.Statement

open Matrix MvPolynomial Filter Topology Complex

noncomputable section
namespace MumfordTateTateForms.AH
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.AE (U o Hol Pv)
open MumfordTateTateForms.Q (md)
open MumfordTateTateForms.T (Over Frob)
variable {m n k l : ℕ}

namespace Fam.Tower
variable {Δ : Fam m n k} (T : Δ.Tower l)
def Cls {p C : ℕ} (F : Δ.Phi p C) (b e C' : ℕ) (v : Fin m → ℤ) : Prop := ∀ w σ (v' : Fin m → ℤ) (y₀ : UniversalCover₂ Δ.x), Over p w → Frob p w σ →
  (∀ i, (p : ℤ) ∣ v i - v' i ∧ vv y₀ i = v' i) →
  ∃ g : Fin n × Fin n → Matrix (Fin n) (Fin n) (ZMod (l ^ e)), (∀ Z, l ^ b • ap (Δ.pr.map (↑)) Z ∈ Submodule.span (ZMod (l ^ e)) (Set.range g)) ∧
    ∀ κ, p ≤ C' * Set.ncard {z : Fin p | ¬(p : ℤ) ∣ eval (zv (z : ℤ) v) Δ.s ∧ ∃ t : ℤ, |t| ≤ C' * p ^ k ∧
      (∀ j, (p ^ j : ℤ) ∣ ((F.φ j).map (tm p j (zv (z : ℤ) v))).trace - t * tm p j (zv (z : ℤ) v) Δ.s ^ (C * p * j)) ∧
      ∀ z' : ℤ, (p : ℤ) ∣ z - z' → ∃ y, JoinedInLine y₀ y ∧ universalCoverComplexValue y = z' ∧ (∀ a, (T.γ a σ y y).1.1.trace = t) ∧ (T.γ e σ y y).1.1 = g κ}
def SpanningWitnessAt (b e C C' X₁ : ℕ) : Prop := X₁ ≤ C * Real.log X₁ * Set.ncard {p : ℕ | p.Prime ∧ p % 4 = 1 ∧ X₁ ≤ p ∧ p ≤ 2 * X₁ ∧ ∃ F : Δ.Phi p C,
  p ^ m ≤ C * Set.ncard {v : Fin m → Fin p | ¬(p : ℤ) ∣ eval (fun i => (v i : ℤ)) Δ.De ∧
    (∀ z : Fin p, ¬(p : ℤ) ∣ eval (zv (z : ℤ) fun i => v i) Δ.s → T.Split F (zv (z : ℤ) fun i => v i)) ∧ T.Cls F b e C' fun i => v i}}
def SpanningWitnessExists : Prop := ∃ b C : ℕ, ∀ e, ∃ C', ∀ᶠ X₀ : ℕ in atTop, ∃ X₁ : ℕ, X₀ ≤ X₁ ∧ X₁ ≤ X₀ ^ C ∧ T.SpanningWitnessAt b e C C' X₁
end Fam.Tower
def SpanningWitnessOf : Prop := All fun T => T.SpanningWitnessExists

end MumfordTateTateForms.AH
