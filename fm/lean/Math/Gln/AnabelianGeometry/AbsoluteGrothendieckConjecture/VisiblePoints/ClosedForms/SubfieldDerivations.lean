import Mathlib

namespace AbsoluteGrothendieck.W80.Clo
noncomputable section

section
variable {CC : Type} [Field CC] (L : Subfield CC) (d : CC → CC)
  (hadd : ∀ a ∈ L, ∀ b ∈ L, d (a + b) = d a + d b) (hmul : ∀ a ∈ L, ∀ b ∈ L, d (a * b) = a * d b + b * d a)
include hadd

theorem subfield_derivation_zero : d 0 = 0 := by
  have h := hadd 0 L.zero_mem 0 L.zero_mem
  rw [add_zero] at h
  linear_combination -h

theorem subfield_derivation_sum {ι : Type} (s : Finset ι) (f : ι → CC) (hf : ∀ i, f i ∈ L) :
    d (∑ i ∈ s, f i) = ∑ i ∈ s, d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subfield_derivation_zero L d hadd]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd _ (hf a) _ (L.sum_mem fun i _ => hf i), ih]

include hmul
theorem subfield_derivation_sum_const_mul {ι : Type} [Fintype ι] (c a : ι → CC) (hc : ∀ i, c i ∈ L) (hc0 : ∀ i, d (c i) = 0)
    (ha : ∀ i, a i ∈ L) : d (∑ i, c i * a i) = ∑ i, c i * d (a i) := by
  rw [subfield_derivation_sum L d hadd _ _ fun i => L.mul_mem (hc i) (ha i)]
  exact Finset.sum_congr rfl fun i _ => by rw [hmul _ (hc i) _ (ha i), hc0, mul_zero, add_zero]

theorem subfield_derivation_div (w e : CC) (hw : w ∈ L) (he : e ∈ L) (e0 : e ≠ 0) :
    d (w / e) = (d w - w / e * d e) / e := by
  have h1 := hmul e he (w / e) (L.div_mem hw he)
  have e2 : e * (w / e) = w := by field_simp
  rw [e2] at h1
  rw [eq_div_iff e0]
  linear_combination -h1
end

theorem deriv_div_eq_mul_of_closed_forms {CC ι : Type} [Field CC] (L : Subfield CC) (dd : ι → CC → CC)
    (hadd : ∀ l, ∀ a ∈ L, ∀ b ∈ L, dd l (a + b) = dd l a + dd l b)
    (hmul : ∀ l, ∀ a ∈ L, ∀ b ∈ L, dd l (a * b) = a * dd l b + b * dd l a) (o : ι) (y : ι → CC)
    (hy : ∀ l, y l ∈ L) (hyo : y o = 1) (w e : CC) (hwL : w ∈ L) (heL : e ∈ L) (e0 : e ≠ 0)
    (hw : ∀ l, dd l w = dd o (w * y l)) (he : ∀ l, dd l e = dd o (e * y l)) (l : ι) :
    dd l (w / e) = y l * dd o (w / e) := by
  by_cases hlo : l = o
  · subst hlo; rw [hyo, one_mul]
  rw [subfield_derivation_div L (dd l) (hadd l) (hmul l) w e hwL heL e0, subfield_derivation_div L (dd o) (hadd o) (hmul o) w e hwL heL e0,
    hw l, he l, hmul o w hwL (y l) (hy l), hmul o e heL (y l) (hy l)]
  field_simp
  ring

end
end AbsoluteGrothendieck.W80.Clo
