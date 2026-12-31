import Mathlib

noncomputable section

namespace PadicSections
namespace G

variable {L T : Type} [Field L] [Field T]

def restrictRingEquivToBase (e : L →+* T) (ph : T ≃+* T) (h2 : ∀ x : L, ∃ y : L, ph (e x) = e y)
    (h3 : ∀ x : L, ∃ y : L, ph.symm (e x) = e y) : L ≃+* L where
  toFun x := Classical.choose (h2 x)
  invFun x := Classical.choose (h3 x)
  left_inv x := by
    apply e.injective
    rw [← Classical.choose_spec (h3 _), ← Classical.choose_spec (h2 x)]
    simp
  right_inv x := by
    apply e.injective
    rw [← Classical.choose_spec (h2 _), ← Classical.choose_spec (h3 x)]
    simp
  map_mul' x y := by
    apply e.injective
    rw [← Classical.choose_spec (h2 _), map_mul, map_mul, map_mul,
      ← Classical.choose_spec (h2 x), ← Classical.choose_spec (h2 y)]
  map_add' x y := by
    apply e.injective
    rw [← Classical.choose_spec (h2 _), map_add, map_add, map_add,
      ← Classical.choose_spec (h2 x), ← Classical.choose_spec (h2 y)]

theorem restrictRingEquivToBase_spec (e : L →+* T) (ph : T ≃+* T) (h2 : ∀ x : L, ∃ y : L, ph (e x) = e y)
    (h3 : ∀ x : L, ∃ y : L, ph.symm (e x) = e y) (x : L) :
    ph (e x) = e (restrictRingEquivToBase e ph h2 h3 x) :=
  Classical.choose_spec (h2 x)

theorem restrictRingEquivToBase_pow (e : L →+* T) (ph : T ≃+* T) (h2 : ∀ x : L, ∃ y : L, ph (e x) = e y)
    (h3 : ∀ x : L, ∃ y : L, ph.symm (e x) = e y) (n : ℕ) (x : L) :
    (ph ^ n) (e x) = e ((restrictRingEquivToBase e ph h2 h3 ^ n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, RingAut.mul_apply, RingAut.mul_apply, restrictRingEquivToBase_spec e ph h2 h3,
      ih]

theorem restrictRingEquivToBase_iter (e : L →+* T) (ph : T ≃+* T) (h2 : ∀ x : L, ∃ y : L, ph (e x) = e y)
    (h3 : ∀ x : L, ∃ y : L, ph.symm (e x) = e y) (n : ℕ) (x : L) :
    (⇑ph)^[n] (e x) = e ((restrictRingEquivToBase e ph h2 h3 ^ n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, restrictRingEquivToBase_spec e ph h2 h3, ih, pow_succ,
      RingAut.mul_apply]

end G
end PadicSections

end
