import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PointValuationRing

open Polynomial

variable (k : Type) [Field k] {L : Type} [Field L] [Algebra k L]

local notation "ι" => algebraMap k[X] (RatFunc k)

variable {k} in
theorem iota_ne {a : k[X]} (y : L) (h : aeval y a ≠ 0) : ι a ≠ 0 := by
  refine RatFunc.algebraMap_ne_zero ?_
  rintro rfl; exact h (map_zero _)

def vOf (y : L) : ValuationSubring (RatFunc k) where
  carrier := {r | ∃ a b : k[X], aeval y b ≠ 0 ∧ r = ι a / ι b}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [div_add_div _ _ (iota_ne y hb) (iota_ne y hb')]
    simp only [map_add, map_mul]
    ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩
  mem_or_inv_mem' := by
    intro r
    by_cases hd : aeval y r.denom = 0
    · right
      have hn : aeval y r.num ≠ 0 := by
        obtain ⟨u, w, h⟩ := RatFunc.isCoprime_num_denom r
        intro hn
        have := congrArg (aeval y) h
        rw [map_add, map_mul, map_mul, hn, hd, map_one] at this
        simp at this
      refine ⟨r.denom, r.num, hn, ?_⟩
      rw [← RatFunc.num_div_denom r, inv_div, RatFunc.num_div_denom r]
    · left
      exact ⟨r.num, r.denom, hd, (RatFunc.num_div_denom r).symm⟩

variable {k} in
theorem mem_vOf {y : L} {r : RatFunc k} : r ∈ vOf k y ↔ ∃ a b : k[X], aeval y b ≠ 0 ∧ r = ι a / ι b :=
  Iff.rfl

variable {k} in
theorem wd {y : L} {a b a' b' : k[X]} (hb : aeval y b ≠ 0) (hb' : aeval y b' ≠ 0)
    (h : ι a / ι b = ι a' / ι b') : aeval y a / aeval y b = aeval y a' / aeval y b' := by
  rw [div_eq_div_iff (iota_ne y hb) (iota_ne y hb'), ← map_mul, ← map_mul] at h
  have h2 := RatFunc.algebraMap_injective k h
  rw [div_eq_div_iff hb hb', ← map_mul, ← map_mul, h2]

open Classical in
def th (y : L) (r : vOf k y) : L :=
  aeval y (Classical.choose r.2) / aeval y (Classical.choose (Classical.choose_spec r.2))

variable {k} in
theorem th_eq {y : L} (r : vOf k y) {a b : k[X]} (hb : aeval y b ≠ 0) (h : (r : RatFunc k) = ι a / ι b) :
    th k y r = aeval y a / aeval y b := by
  have hs := Classical.choose_spec (Classical.choose_spec r.2)
  unfold th
  exact wd hs.1 hb (hs.2.symm.trans h)

variable {k} in
theorem th_pol {y : L} (a : k[X]) (h : ι a ∈ vOf k y) : th k y ⟨ι a, h⟩ = aeval y a := by
  rw [th_eq ⟨ι a, h⟩ (a := a) (b := 1) (by simp) (by simp), map_one, div_one]

def thR (y : L) : vOf k y →+* L where
  toFun := th k y
  map_one' := by
    rw [th_eq (1 : vOf k y) (a := 1) (b := 1) (by simp) (by simp)]; simp
  map_mul' r s := by
    obtain ⟨a, b, hb, hr⟩ := r.2
    obtain ⟨a', b', hb', hs⟩ := s.2
    rw [th_eq r hb hr, th_eq s (a := a') hb' hs, th_eq (r * s) (a := a * a') (b := b * b')
      (by rw [map_mul]; exact mul_ne_zero hb hb')]
    · rw [map_mul, map_mul, div_mul_div_comm]
    · rw [MulMemClass.coe_mul, hr, hs, map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [th_eq (0 : vOf k y) (a := 0) (b := 1) (by simp) (by simp)]; simp
  map_add' r s := by
    obtain ⟨a, b, hb, hr⟩ := r.2
    obtain ⟨a', b', hb', hs⟩ := s.2
    rw [th_eq r hb hr, th_eq s (a := a') hb' hs, th_eq (r + s) (a := a * b' + a' * b) (b := b * b')
      (by rw [map_mul]; exact mul_ne_zero hb hb')]
    · rw [div_add_div _ _ hb hb']; simp only [map_add, map_mul]; ring
    · rw [AddMemClass.coe_add, hr, hs, div_add_div _ _ (iota_ne y hb) (iota_ne y hb')]
      simp only [map_add, map_mul]; ring

variable {k} in
theorem maximalIdeal_le_ker_eval_point (y : L) : IsLocalRing.maximalIdeal (vOf k y) ≤ RingHom.ker (thR k y) := by
  intro r hr
  rw [RingHom.mem_ker]
  by_contra hne
  apply (IsLocalRing.mem_maximalIdeal r).mp hr
  obtain ⟨a, b, hb, hab⟩ := r.2
  have hth : thR k y r = aeval y a / aeval y b := th_eq r hb hab
  have ha : aeval y a ≠ 0 := by
    intro h0; apply hne; rw [hth, h0, zero_div]
  have hs : ι b / ι a ∈ vOf k y := ⟨b, a, ha, rfl⟩
  refine IsUnit.of_mul_eq_one (a := r) ⟨_, hs⟩ (Subtype.ext ?_)
  rw [MulMemClass.coe_mul, hab, OneMemClass.coe_one, div_mul_div_comm,
    mul_comm (ι b) (ι a), div_self (mul_ne_zero (iota_ne y ha) (iota_ne y hb))]

def residueMapAtPoint (y : L) : IsLocalRing.ResidueField (vOf k y) →+* L :=
  Ideal.Quotient.lift _ (thR k y) (maximalIdeal_le_ker_eval_point y)

variable {k} in
theorem residueMapAtPoint_res (y : L) (r : vOf k y) : residueMapAtPoint k y (IsLocalRing.residue _ r) = th k y r := rfl

end PointValuationRing
end Hzk
end G
end PadicSections
