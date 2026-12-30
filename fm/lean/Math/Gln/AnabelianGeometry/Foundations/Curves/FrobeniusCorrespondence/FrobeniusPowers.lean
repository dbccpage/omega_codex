import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace HE

theorem valuation_pow_sub_pow_lt_one_of_mem {F : Type} [Field F] (W : ValuationSubring F) {b c : F} (hb : b ∈ W)
    (hc : c ∈ W) (h : W.valuation (b - c) < 1) (q : ℕ) : W.valuation (b ^ q - c ^ q) < 1 := by
  obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow (⟨b, hb⟩ : W) ⟨c, hc⟩ q
  have e : b ^ q - c ^ q = (b - c) * (d : F) := by
    have := congrArg (fun z : W => (z : F)) hd
    simpa using this
  rw [e, Valuation.map_mul]
  calc W.valuation (b - c) * W.valuation (d : F) ≤ W.valuation (b - c) * 1 :=
        by gcongr; exact W.valuation_le_one d
    _ = W.valuation (b - c) := mul_one _
    _ < 1 := h

theorem frobenius_pow_degree_mul (p : ℕ) {E : Type} [Field E] {x : GK E} {W : ValuationSubring (Cl E)} {n : ℕ}
    (h : Fr p x W n) (k : ℕ) (hk : 1 ≤ k) : Fr p (x ^ k) W (n * k) := by
  have hmem : ∀ j : ℕ, ∀ a : Cl E, (x ^ j) a ∈ W ↔ a ∈ W := by
    intro j
    induction j with
    | zero => intro a; simp
    | succ j ih =>
      intro a
      rw [pow_succ', AlgEquiv.mul_apply, h.2.1, ih]
  have hval : ∀ j : ℕ, ∀ a ∈ W, W.valuation ((x ^ j) a - a ^ (p ^ (n * j))) < 1 ∨ j = 0 := by
    intro j
    induction j with
    | zero => intro a _; right; rfl
    | succ j ih =>
      intro a ha
      left
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        simpa using h.2.2 a ha
      · have ih' := (ih a ha).resolve_right (by omega)
        set b := (x ^ j) a
        have hb : b ∈ W := (hmem j a).2 ha
        have hpa : a ^ (p ^ (n * j)) ∈ W := W.pow_mem ha _
        have h1 := h.2.2 b hb
        have h2 := valuation_pow_sub_pow_lt_one_of_mem W hb hpa ih' (p ^ n)
        have e : (x ^ (j + 1)) a - a ^ (p ^ (n * (j + 1))) =
            (x b - b ^ (p ^ n)) + (b ^ (p ^ n) - (a ^ (p ^ (n * j))) ^ (p ^ n)) := by
          rw [pow_succ', AlgEquiv.mul_apply, ← pow_mul, ← pow_add, mul_add, mul_one, add_comm (n * j) n]
          ring
        rw [e]
        exact Valuation.map_add_lt _ h1 h2
  refine ⟨?_, hmem k, fun a ha => (hval k a ha).resolve_right (by omega)⟩
  have := h.1
  nlinarith

end HE
end G
end PadicSections

end
