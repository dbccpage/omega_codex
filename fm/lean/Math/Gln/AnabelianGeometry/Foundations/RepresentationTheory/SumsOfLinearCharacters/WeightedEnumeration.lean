import Mathlib

namespace PadicSections.G.FreeT1Hom

open Finset

theorem pow_mod_eq {r : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) (a : ℕ) : ζ ^ a = ζ ^ (a % r) := by
  conv_lhs => rw [← Nat.div_add_mod a r, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

theorem homOf {r : ℕ} (hr : r.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) {P : Type} [Group P]
    (g : P → ℂ) (hmul : ∀ a b, g (a * b) = g a * g b) (htor : ∀ x, g x ^ r = 1) :
    ∃ la : P →* Multiplicative (ZMod r), ∀ x, ζ ^ (Multiplicative.toAdd (la x)).val = g x := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have he : ∀ x, ∃ e < r, ζ ^ e = g x := fun x => hζ.eq_pow_of_pow_eq_one (htor x)
  choose e he1 he2 using he
  have hmod : ∀ a b : ℕ, ζ ^ a = ζ ^ b → (a : ZMod r) = b := by
    intro a b h
    rw [ZMod.natCast_eq_natCast_iff]
    rw [pow_mod_eq hζ a, pow_mod_eq hζ b] at h
    exact hζ.pow_inj (Nat.mod_lt _ hr.pos) (Nat.mod_lt _ hr.pos) h
  let f : P → Multiplicative (ZMod r) := fun x => Multiplicative.ofAdd ((e x : ℕ) : ZMod r)
  have hf : ∀ a b, f (a * b) = f a * f b := by
    intro a b
    show Multiplicative.ofAdd ((e (a * b) : ℕ) : ZMod r) =
      Multiplicative.ofAdd (((e a : ℕ) : ZMod r) + ((e b : ℕ) : ZMod r))
    congr 1
    rw [← Nat.cast_add]
    apply hmod
    rw [he2, pow_add, he2, he2, hmul]
  refine ⟨MonoidHom.mk' f hf, fun x => ?_⟩
  show ζ ^ (((e x : ℕ) : ZMod r)).val = g x
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (he1 x), he2]

theorem enum {X : Type} (S : Finset X) (c : X → ℕ) (n : ℕ) (hc : ∑ χ ∈ S, c χ = n) :
    ∃ g : Fin n → X, (∀ i, g i ∈ S) ∧ ∀ {M : Type} [AddCommMonoid M] (F : X → M),
      ∑ i, F (g i) = ∑ χ ∈ S, c χ • F χ := by
  classical
  let T : Finset (Σ _ : X, ℕ) := S.sigma fun χ => range (c χ)
  have hT : Fintype.card T = n := by
    rw [Fintype.card_coe, Finset.card_sigma]; simpa using hc
  let e : T ≃ Fin n := Fintype.equivFinOfCardEq hT
  refine ⟨fun i => (e.symm i).1.1, fun i => ?_, fun F => ?_⟩
  · have := (e.symm i).2
    exact (Finset.mem_sigma.1 this).1
  · show ∑ i : Fin n, F (e.symm i).1.1 = _
    rw [show (∑ i : Fin n, F (e.symm i).1.1) = ∑ t : T, F t.1.1 from
      Equiv.sum_comp e.symm (fun t : T => F t.1.1)]
    rw [Finset.sum_coe_sort T (fun t => F t.1), Finset.sum_sigma]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp

end PadicSections.G.FreeT1Hom
