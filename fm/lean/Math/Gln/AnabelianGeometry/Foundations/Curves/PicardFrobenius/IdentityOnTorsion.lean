import Mathlib

namespace PadicSections
namespace G

variable {A : Type} [AddCommGroup A]

theorem addMonoidEnd_pow_apply_eq_iterate (f : AddMonoid.End A) (n : ℕ) (x : A) :
    (f ^ n) x = (⇑f)^[n] x := by
  rw [AddMonoid.End.coe_pow]

theorem iterate_eq_self_on_pow_torsion (f : A →+ A) (m r : ℕ) (h0 : ∀ x : A, r • x = 0 → (⇑f)^[m] x = x) :
    ∀ j : ℕ, ∀ x : A, (r ^ (j + 1)) • x = 0 → (⇑f)^[m * r ^ j] x = x := by
  intro j
  induction j with
  | zero => intro x hx; simpa using h0 x (by simpa using hx)
  | succ j ih =>
    intro x hx
    let f' : AddMonoid.End A := f
    set g : AddMonoid.End A := f' ^ (m * r ^ j) with hg
    have hgx : ∀ y : A, g y = (⇑f)^[m * r ^ j] y := fun y => addMonoidEnd_pow_apply_eq_iterate f' _ y
    have h1 : g (r • x) = r • x := by
      rw [hgx]; apply ih
      rw [← mul_nsmul', ← pow_succ]; exact hx
    set E := g x - x with hE
    have hrE : r • E = 0 := by rw [hE, nsmul_sub, ← map_nsmul, h1, sub_self]
    have hgE : g E = E := by
      rw [hgx]; apply ih
      rw [pow_succ', mul_nsmul, hrE, nsmul_zero]
    have hit : ∀ i : ℕ, (⇑g)^[i] x = x + i • E := by
      intro i
      induction i with
      | zero => simp
      | succ i ihi =>
        rw [Function.iterate_succ_apply', ihi, map_add, map_nsmul, hgE, succ_nsmul, hE]
        abel
    have h2 : (⇑f)^[m * r ^ (j + 1)] x = (⇑g)^[r] x := by
      have : (⇑g) = (⇑f)^[m * r ^ j] := funext hgx
      rw [this, ← Function.iterate_mul, pow_succ, mul_assoc]
    rw [h2, hit, hrE, add_zero]

end G
end PadicSections
