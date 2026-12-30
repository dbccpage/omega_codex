import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.MulChar.Basic

namespace Arakelov.Hodge

theorem exists_retraction {M : Type*} [CommMonoid M] (s : ℂ →* M) (i : Function.Injective s) : ∃ J : MulChar M ℂ, ∀ c ≠ 0, J (s c) = c := by
  have : DivisibleBy (Additive ℂˣ) ℤ := divisibleByOfSMulRightSurj _ _ fun {n} z x =>
    ⟨.ofMul (.mk0 (x.toMul.1 ^ (n : ℂ)⁻¹) (by simp)), Additive.toMul.injective (by ext; simp [← Complex.cpow_int_mul, z])⟩
  obtain ⟨J, h⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom (Units.map s).toAdditive (Units.map_injective i) (.id _)
  exact ⟨.ofUnitHom (MonoidHom.toAdditive.symm J), fun c n => (MulChar.ofUnitHom_coe _ (Units.map s (.mk0 c n))).trans congr(($h (.ofMul (.mk0 c n))).toMul.1)⟩

theorem exists_references {P : Type*} [Mul P] {q : P → ℤ} {I : P → ℂ} {r : P → P → Prop} (add : ∀ a b, q (a * b) = q a + q b)
    (comm : ∀ a b, r (a * b) (b * a)) (assoc : ∀ a b c, r (a * b * c) (a * (b * c))) (right : ∀ {a b} c, r a b → r (a * c) (b * c)) (inv : ∀ {a b}, r a b → I a = I b)
    (zero : ∀ a, q a ≠ 0 → I a = 0) (mul : ∀ a b, q a = 0 → I (a * b) = I a * I b) (onto : q.Surjective) (scalars : ∀ c, ∃ a, q a = 0 ∧ I a = c) :
    ∃ J : P → ℂ, (∀ a b, J (a * b) = J a * J b) ∧ (∀ a, q a = 0 → J a = I a) ∧ ∀ m, ∃ t, q t = -m ∧ ∀ a, q a = m → J a = I (a * t) := by
  choose s qs val using scalars
  let C : Con P := ⟨Setoid.ker fun a t => I (a * t), fun {a b c d} h k => funext fun t => by
    change I (a * c * t) = I (b * d * t)
    rw [inv (assoc ..), show I _ = I _ from congrFun h _, ← inv (assoc ..), inv (right t (comm ..)), inv (assoc ..),
      show I _ = I _ from congrFun k _, ← inv (assoc ..), inv (right t (comm ..))]⟩
  have eq {a b : P} (h : ∀ t, I (a * t) = I (b * t)) : (a : C.Quotient) = b := C.eq.2 (funext h)
  have one (a : P) : ((s 1 * a : P) : C.Quotient) = a := eq fun t => by rw [inv (assoc ..), mul _ _ (qs 1), val, one_mul]
  let _ : CommMonoid C.Quotient :=
    { one := s 1
      mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact eq fun t => inv (right t (assoc ..))
      mul_comm := by rintro ⟨a⟩ ⟨b⟩; exact eq fun t => inv (right t (comm ..))
      one_mul := by rintro ⟨a⟩; exact one a
      mul_one := by rintro ⟨a⟩; exact (eq fun t => inv (right t (comm ..))).trans (one a) }
  have neutral {a : P} (h : q a = 0) : (a : C.Quotient) = s (I a) := eq fun t => by rw [mul _ _ h, mul _ _ (qs _), val]
  let S : ℂ →* C.Quotient := ⟨⟨(s ·), rfl⟩, fun a b => ((neutral (a := s a * s b) (by simp [add, qs])).trans (by simp [mul, qs, val])).symm⟩
  have inj : Function.Injective S := fun a b e => by simpa [mul, qs, val] using congrFun (C.eq.1 e) (s 1)
  obtain ⟨J, h⟩ := exists_retraction S inj
  have ext (a : P) (z : q a = 0) : J a = I a := by
    rw [neutral z]
    obtain e | n := eq_or_ne (I a) 0
    · have : J (S (2 * 0)) = _ := map_mul (J.toMonoidHom.comp S) ..
      rw [e]; simp [h] at this; change J (S 0) = 0; linear_combination -this
    · exact h _ n
  refine ⟨(J ·), fun a b => map_mul J (a : C.Quotient) b, ext, fun m => ?_⟩
  suffices ∃ t, q t = -m ∧ ∀ a : P, q a = m → J a = J a * J t from this.imp fun t h => ⟨h.1, fun a e => by
    beta_reduce; rw [h.2 a e, ← ext _ (by rw [add, e, h.1, add_neg_cancel]), ← map_mul]; rfl⟩
  by_cases! z : ∀ a, q a = m → J a = 0
  · exact (onto _).imp fun t h => ⟨h, by simp +contextual [z]⟩
  obtain ⟨a, e, n⟩ := z
  obtain ⟨⟨b⟩, u : ((a * b : P) : C.Quotient) = s 1⟩ := (not_not.1 (mt J.map_nonunit n)).exists_right_inv
  have z : q (a * b * s 1) = 0 := by_contra fun n => by simpa [zero _ n, mul, qs, val] using congrFun (C.eq.1 u) (s 1)
  refine ⟨s (J a) * b, by simp only [add, qs] at z ⊢; omega, fun c _ => ?_⟩
  rw [Con.coe_mul, map_mul, ext _ (qs _), val, ← map_mul J (a : C.Quotient), ← Con.coe_mul, u, ext _ (qs _), val, mul_one]

end Arakelov.Hodge
