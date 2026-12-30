import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.PartialHom

noncomputable section

namespace PadicSections
namespace G
namespace GoodEvaluation

open HE

variable {K : Type} [Field K] (p : ℕ) (D : Datum K)

def Good (i : ℕ) (u : ValuationSubring (Cl K)) : Prop :=
    D.ev i u 1 = 1 ∧
    (∀ x ∈ D.R i, ∀ y ∈ D.R i, D.ev i u (x + y) = D.ev i u x + D.ev i u y ∧
      D.ev i u (x * y) = D.ev i u x * D.ev i u y) ∧
    (∀ x ∈ D.R i, D.ev i u x ∈ kSet (K := K) p) ∧
    (∀ j, i ≤ j → ∀ x ∈ D.R i, D.ev j u x = D.ev i u x) ∧
    (∀ (g : GK K), ∀ x ∈ D.R i, D.ev i (act g u) (g • x) = g (D.ev i u x))

variable {p D}

theorem aa (hE : EvAx p D) (i : ℕ) : AA D (Good p D i) := hE.2.2.2.2 i

theorem partialHom_of_good {i : ℕ} {u : ValuationSubring (Cl K)} (hG : Good p D i u) :
    PartialRingHom.IsRingHomOn₂ (D.R i) (D.ev i u) := ⟨hG.1, hG.2.1⟩

theorem kOm_smul {x : D.Om} (hx : x ∈ algebraicConstants p D) (g : GK K) : g • x ∈ algebraicConstants p D := by
  obtain ⟨m, hm, hxm⟩ := hx
  exact ⟨m, hm, by rw [← smul_pow', hxm]⟩

theorem kOm_pow {x : D.Om} (hx : x ∈ algebraicConstants p D) (n : ℕ) : x ^ (p ^ n) ∈ algebraicConstants p D := by
  obtain ⟨m, hm, hxm⟩ := hx
  exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul, hxm]⟩

theorem frobenius_smul_eq_pow_of_mem_algebraicConstants (hp : p.Prime) [CharP (Cl K) p] (hE : EvAx p D) {i : ℕ}
    {u : ValuationSubring (Cl K)} (hG : Good p D i u) {ph : GK K} {n : ℕ} (hF : Fr p ph u n)
    {x : D.Om} (hxk : x ∈ algebraicConstants p D) (hx : x ∈ D.R i) : ph • x = x ^ (p ^ n) := by
  have hS : ph • x ∈ D.R i := hE.2.2.1 i ph x hx
  have e1 := hG.2.2.2.2 ph x hx
  rw [FrobeniusOnRoots.act_fr p hF] at e1
  have hc := hG.2.2.1 x hx
  rw [FrobeniusOnRoots.fr_const hp hF hc, ← PartialRingHom.map_pow (partialHom_of_good hG) hx] at e1
  exact PartialRingHom.inj p hp (partialHom_of_good hG) hS ((D.R i).pow_mem hx _) (kOm_smul hxk ph)
    (kOm_pow hxk n) e1

end GoodEvaluation
end G
end PadicSections
