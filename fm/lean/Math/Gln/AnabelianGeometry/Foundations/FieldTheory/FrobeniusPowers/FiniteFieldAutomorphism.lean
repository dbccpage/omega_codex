import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusPowers.FixedPoints

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {C : Type} [Field C] {p : ℕ}

theorem exists_eq_frobenius_pow_on_fixed [Fact p.Prime] [CharP C p] [IsAlgClosed C] (σ : C →+* C) {d m : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hfix : ∀ c : C, c ^ (p ^ d) = c → σ c = c) :
    ∃ j, ∀ c : C, c ^ ((p ^ d) ^ m) = c → σ c = c ^ ((p ^ d) ^ j) := by
  classical
  have hp : p.Prime := Fact.out
  let F : Subfield C := RingHom.eqLocusField (iterateFrobenius C p (d * m)) (RingHom.id C)
  have hmemF : ∀ c : C, c ∈ F ↔ c ^ (p ^ (d * m)) = c := by
    intro c
    show iterateFrobenius C p (d * m) c = c ↔ _
    rw [iterateFrobenius_def]
  have h1 : 1 < p ^ (d * m) := Nat.one_lt_pow (by positivity) hp.one_lt
  have hP0 : (X ^ (p ^ (d * m)) - X : C[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero C h1
  have hfin : (F : Set C).Finite := by
    apply (rootSet_finite (X ^ (p ^ (d * m)) - X : C[X]) C).subset
    intro c hc
    rw [mem_rootSet_of_ne hP0]
    simp only [map_sub, map_pow, aeval_X, sub_eq_zero]
    exact (hmemF c).1 hc
  have : Finite F := hfin.to_subtype
  obtain ⟨a, ha⟩ := ConjugationAuxiliaryProofs.finiteFieldEmbeddingsFrobenius_holds p C C F F.subtype (σ.comp F.subtype)
  have hfixF : ∀ c : C, c ^ (p ^ d) = c → c ^ (p ^ (a % d)) = c := by
    intro c hc
    have hcF : c ∈ F := (hmemF c).2 (pow_frobenius_mul_eq_self hc m)
    have := ha ⟨c, hcF⟩
    simp only [RingHom.comp_apply, Subfield.coe_subtype] at this
    rw [← pow_frobenius_eq_pow_frobenius_mod hc, ← this, hfix c hc]
  have h0 : a % d = 0 := eq_zero_of_frobenius_fixed_imp_of_lt (Nat.mod_lt a (by omega)) hfixF
  refine ⟨a / d, fun c hc => ?_⟩
  rw [← pow_mul] at hc
  have := ha ⟨c, (hmemF c).2 hc⟩
  simp only [RingHom.comp_apply, Subfield.coe_subtype] at this
  rw [this, ← pow_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)]

end G
end PadicSections
