import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace ResiduePowerAction

open Polynomial

variable {L : Type} [Field L]

def Acts (σ : L → L) (w : ValuationSubring L) (e : ℕ) : Prop :=
  (∀ a, σ a ∈ w ↔ a ∈ w) ∧ ∀ a ∈ w, w.valuation (σ a - a ^ e) < 1

theorem lt_iff (w : ValuationSubring L) {a b : L} (ha : a ∈ w) (hb : b ∈ w) :
    w.valuation (a - b) < 1 ↔ IsLocalRing.residue w ⟨a, ha⟩ = IsLocalRing.residue w ⟨b, hb⟩ := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  rfl

theorem res_pow (w : ValuationSubring L) {a : L} (ha : a ∈ w) (e : ℕ) :
    IsLocalRing.residue w ⟨a ^ e, pow_mem ha e⟩ = IsLocalRing.residue w ⟨a, ha⟩ ^ e := by
  rw [← map_pow]; rfl

theorem comp {σ τ : L → L} {w : ValuationSubring L} {e e' : ℕ} (hσ : Acts σ w e) (hτ : Acts τ w e') :
    Acts (σ ∘ τ) w (e' * e) := by
  refine ⟨fun a => (hσ.1 _).trans (hτ.1 a), fun a ha => ?_⟩
  have hta : τ a ∈ w := (hτ.1 a).2 ha
  have hsa : σ (τ a) ∈ w := (hσ.1 _).2 hta
  have h1 := (lt_iff w hsa (pow_mem hta e)).1 (hσ.2 _ hta)
  have h2 := (lt_iff w hta (pow_mem ha e')).1 (hτ.2 _ ha)
  rw [Function.comp_apply, lt_iff w hsa (pow_mem ha _), h1, res_pow w hta e, h2,
    res_pow w ha e', res_pow w ha (e' * e), pow_mul]

theorem iter {σ : L → L} {w : ValuationSubring L} {e : ℕ} (hσ : Acts σ w e) (k : ℕ) :
    Acts σ^[k] w (e ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun a => Iff.rfl, fun a ha => ?_⟩
    simp
  | succ k ih =>
    rw [Function.iterate_succ, pow_succ']
    exact comp ih hσ

end ResiduePowerAction
end G
end PadicSections
