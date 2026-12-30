import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Ring.Regular
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

namespace FormsAsCovers.Bound.Base

variable {Λ O : Type*} [Ring Λ] [Ring O] {y d e : O} {v w : O → ℝ} {b n : ℕ}

structure IsCorank (v : O → ℝ) : Prop where
  one : v 1 = 0
  left (a b) : v a ≤ v (a * b)
  right (a b) : v b ≤ v (a * b)
  frobenius (a b c) : v (a * b * c) + v b ≤ v (a * b) + v (b * c)

structure IsLocal (y : O) : Prop where
  central (a) : Commute y a
  regular : IsLeftRegular y
  comm {d e : O} {n : ℕ} : d * e = y ^ n → e * d = y ^ n
  splits {f : O} {n : ℕ} : f ∣ y ^ n → ∀ a, ∃ q, a + f * q ∣ f

structure IsFlat (y : O) (b : ℕ) (v : O → ℝ) : Prop extends IsCorank v where
  two : 2 ≤ b
  congr {a c} : y ^ b ∣ a - c → v a = v c
  flat : v (y ^ b) = b * v y

namespace IsCorank
variable (h : IsCorank v)
include h

theorem nonneg (a) : 0 ≤ v a := by simpa [h.one] using h.left 1 a

theorem mul_le (a c) : v (a * c) ≤ v a + v c := by simpa [h.one] using h.frobenius a 1 c

theorem mul_null (a) (z : v d = 0) : v (a * d) = v a := le_antisymm (by simpa [z] using h.mul_le a d) (h.left ..)

theorem mul_unit (a) (u : IsUnit d) : v (a * d) = v a :=
  h.mul_null a (le_antisymm (by simpa [h.one] using h.left d ↑u.unit⁻¹) (h.nonneg _))

theorem pow_le (a) : ∀ n : ℕ, v (a ^ n) ≤ n * v a
  | 0 => by simp [h.one]
  | n + 1 => by rw [pow_succ]; push_cast; linarith [pow_le a n, h.mul_le (a ^ n) a]

end IsCorank

namespace IsLocal
variable (l : IsLocal y)
include l

theorem cancel {d' : O} (h : d * e = y) (k : d * d' = y ^ (n + 1)) : d' = e * y ^ n := l.regular <| by
  have c : e * d = y := by simpa using l.comm (n := 1) (d := d) (e := e) (by simpa)
  calc y * d' = e * (d * d') := by rw [← mul_assoc, c]
    _ = y * (e * y ^ n) := by rw [k, pow_succ', (l.central e).left_comm]

theorem dvd_right (h : d * e ∣ y ^ n) : e ∣ y ^ n :=
  let ⟨k, h⟩ := h
  ⟨k * d, by rw [← mul_assoc]; exact (l.comm (by rw [← mul_assoc, h])).symm⟩

theorem exists_factor (h : d ∣ y ^ (n + 1)) : ∃ p r, p ∣ y ∧ r ∣ y ^ n ∧ d = p * r := by
  obtain ⟨d', h⟩ := h
  obtain ⟨q, z, k⟩ := l.splits (f := y) (n := 1) (by simp) d
  have e : d = (d + y * q) * (1 - z * q) := by rw [mul_sub, ← mul_assoc, ← k]; simp
  have c := l.cancel (d' := (1 - z * q) * d') (n := n) k.symm (by rw [← mul_assoc, ← e, h])
  refine ⟨_, _, ⟨z, k⟩, ⟨y ^ n + d' * q, ?_⟩, e⟩
  rw [mul_add, ← mul_assoc, c, mul_assoc, ((l.central q).pow_left n).eq]; noncomm_ring

theorem add_le (h : IsFlat y b v) (k : d * e = y ^ b) : v d + v e ≤ v (y ^ b) := by
  suffices ∀ (n : ℕ) d e, d ∣ y ^ n → d * e = y ^ b → v d + v e ≤ v (y ^ b) from this b d e ⟨e, k.symm⟩ k
  clear k
  intro n
  induction n with intro d e m k
  | zero =>
    obtain ⟨u, m⟩ := m
    have := h.left d u
    rw [← m, pow_zero, h.one] at this
    linarith [k ▸ h.right d e]
  | succ n ih =>
    obtain ⟨p, r, ⟨z, c⟩, m', rfl⟩ := l.exists_factor m
    rw [mul_assoc] at k
    have k' := l.comm k
    have f := h.frobenius r e p
    rw [k'] at f
    have i := ih r (e * p) m' (by rwa [← mul_assoc])
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h.two
    have c' : z * p = y := by simpa using l.comm (n := 1) (d := p) (e := z) (by simpa using c.symm)
    have f₁ := h.frobenius z p y
    have f₂ := h.frobenius p z p
    rw [c'] at f₁
    rw [c', ← c, (l.central p).eq] at f₂
    have s := h.mul_le (y ^ a) (y * y)
    rw [← sq, ← pow_add, sq] at s
    have t := h.flat
    have u := h.pow_le y (a + 1)
    rw [l.cancel c.symm k] at f
    push_cast at t u
    linarith [h.mul_le p r, h.mul_le z (y ^ (a + 1)), h.pow_le y a]

theorem map_mul (h : IsFlat y b v) (k : d * e ∣ y ^ b) : v (d * e) = v d + v e := by
  obtain ⟨c, k⟩ := k
  linarith [h.mul_le d e, k ▸ h.frobenius d e c, l.add_le (d := d) (e := e * c) h (by rw [k, mul_assoc])]

theorem le_of_isFlat_of_le (h : IsFlat y b v) (k : IsFlat y b w) (e : v 0 = w 0) (le : ∀ a, v a ≤ w a) (a) : w a ≤ v a := by
  obtain ⟨q, z, c⟩ := l.splits (dvd_refl (y ^ b)) a
  have key {v} (h : IsFlat y b v) : v 0 = v a + v z := by
    rw [h.congr (a := 0) (c := y ^ b) (by simp), h.congr (a := a) (c := a + y ^ b * q) (by simp), ← l.map_mul h (dvd_of_eq c.symm), ← c]
  linarith [key h, key k, le z]

theorem le_of_dvd (h : IsFlat y b v) (k : IsFlat y b w) (le : ∀ e, e ∣ y → v e ≤ w e) (small : n ≤ b) (m : d ∣ y ^ n) : v d ≤ w d := by
  induction n generalizing d with
  | zero => exact le d (m.trans (by simp))
  | succ n ih =>
    obtain ⟨p, r, c, s, rfl⟩ := l.exists_factor m
    have t := m.trans (pow_dvd_pow y small)
    rw [l.map_mul h t, l.map_mul k t]
    exact add_le_add (le p c) (ih (by omega) s)

theorem exists_defect (b) (a m c : O) : ∃ z, z ∣ y ^ b ∧ ∀ v, IsFlat y b v → v (a * m) + v (m * c) = v (a * m * c) + v m + v z := by
  have cen (x) : y ^ b * x = x * y ^ b := (l.central x).pow_left b
  obtain ⟨q, m', em⟩ := l.splits (dvd_refl (y ^ b)) m
  obtain ⟨q', dk⟩ := l.splits (l.dvd_right (dvd_of_eq em.symm)) c
  replace dk := (mul_dvd_mul_left (m + y ^ b * q) dk).trans (dvd_of_eq em.symm)
  have near : y ^ b ∣ m * c - m * (c + m' * q') := ⟨q * m' * q' - q', by
    rw [mul_sub]; nth_rw 2 [em]; noncomm_ring⟩
  generalize c + m' * q' = k at dk near
  obtain ⟨r, g', eg⟩ := l.splits (dvd_refl (y ^ b)) (a * m)
  have ng : y ^ b ∣ a * m - (a * m + y ^ b * r) := by simp
  generalize a * m + y ^ b * r = g at eg ng
  have dk₂ := l.dvd_right dk
  obtain ⟨s, z, ek⟩ := l.splits dk₂ g'
  have eq : g * (g' + k * s) = y ^ b + g * k * s := by rw [eg]; noncomm_ring
  generalize g' + k * s = k' at ek eq
  subst ek
  refine ⟨z, l.dvd_right dk₂, fun v h => ?_⟩
  have e₁ : v (m * c) = v m + v (k' * z) := by
    rw [h.congr near, h.congr (a := m) (c := m + y ^ b * q) (by simp), ← l.map_mul h dk]
    exact h.congr ⟨-q * (k' * z), by noncomm_ring⟩
  have e₂ : v (a * m * c) = v (g * (k' * z)) := by
    obtain ⟨x, e⟩ := near
    refine (h.congr (c := a * m * (k' * z)) ⟨a * x, ?_⟩).trans (h.congr (by rw [← sub_mul]; exact ng.mul_right _))
    rw [← mul_assoc (y ^ b), cen, mul_assoc a (y ^ b), ← e]; noncomm_ring
  have e₃ : v (g * (k' * z)) = v (g * k') :=
    le_antisymm ((h.left _ s).trans (h.congr (by simp [eq])).le) (by rw [← mul_assoc]; exact h.left ..)
  have e₄ := l.map_mul (d := g) (e := k') h ⟨1 - z * s, by rw [eq_sub_of_add_eq eq.symm]; noncomm_ring⟩
  linarith [l.map_mul h dk₂, h.congr ng]

theorem defect_le (h : IsFlat y b v) (k : IsFlat y b w) (le : ∀ e, e ∣ y → v e ≤ w e) (a m c) :
    (w - v) (a * m * c) + (w - v) m ≤ (w - v) (a * m) + (w - v) (m * c) := by
  obtain ⟨z, d, e⟩ := l.exists_defect b a m c
  simp only [Pi.sub_apply]
  linarith [e v h, e w k, l.le_of_dvd h k le le_rfl d]

end IsLocal

structure Localises (G : Submonoid Λ) (j : Λ →+* O) : Prop where
  unit : ∀ g ∈ G, IsUnit (j g)
  surj (x : O) : ∃ g ∈ G, ∃ a, x * j g = j a
  ker {a c} : j a = j c → ∃ g ∈ G, a * g = c * g

theorem Localises.self : Localises (IsUnit.submonoid O) (.id O) :=
  ⟨fun _ m => m, fun x => ⟨1, one_mem _, x, mul_one x⟩, fun h => ⟨1, one_mem _, by simpa using h⟩⟩

namespace Localises
variable {G : Submonoid Λ} {j : Λ →+* O} (l : Localises G j)
include l

theorem ore {g} (m : g ∈ G) (x : O) : ∃ h ∈ G, ∃ k, x * j h = j g * j k :=
  let ⟨h, n, k, e⟩ := l.surj (↑(l.unit g m).unit⁻¹ * x)
  ⟨h, n, k, by simp [← e, ← mul_assoc]⟩

theorem central {y : Λ} (c : ∀ a, Commute y a) (x : O) : Commute (j y) x :=
  let ⟨g, m, a, e⟩ := l.surj x
  (l.unit g m).mul_right_cancel (by rw [mul_assoc, e, mul_assoc, (c g).map j, ← mul_assoc, e, (c a).map j])

theorem exists_extend {v : Λ → ℝ} (h : IsCorank v) (gen : ∀ g ∈ G, v g = 0) : ∃ u : O → ℝ, IsCorank u ∧ ∀ a, u (j a) = v a := by
  have same {a c} (e : j a = j c) : v a = v c := by
    obtain ⟨g, m, e⟩ := l.ker e
    rw [← h.mul_null a (gen g m), e, h.mul_null c (gen g m)]
  choose g m a e using l.surj
  have key {x g' a'} (m' : g' ∈ G) (e' : x * j g' = j a') : v (a x) = v a' := by
    obtain ⟨t, n, k, c⟩ := l.ore (m x) (j g')
    have z : v k = 0 := le_antisymm ((h.right (g x) k).trans ((same (by simpa using c.symm)).trans (gen _ (mul_mem m' n))).le) (h.nonneg _)
    rw [← h.mul_null (a x) z, ← h.mul_null a' (gen t n)]
    exact same (by simp [← e, ← e', mul_assoc, c])
  have val (c) : v (a (j c)) = v c := key (one_mem G) (by simp)
  have three (x y z : O) : ∃ p q r, v (a x) = v p ∧ v (a y) = v q ∧ v (a (x * y)) = v (p * q) ∧ v (a (y * z)) = v (q * r) ∧
      v (a (x * y * z)) = v (p * q * r) := by
    obtain ⟨s, ms, q, es⟩ := l.ore (m x) y
    obtain ⟨t, mt, r, et⟩ := l.ore ms z
    have drop (c) : v (g x * c) = v c := le_antisymm (by simpa [gen _ (m x)] using h.mul_le (g x) c) (h.right ..)
    have xy : x * y * j s = j (a x * q) := by simp [← e, mul_assoc, es]
    exact ⟨a x, q, r, rfl, (key ms (by simpa)).trans (drop _), key ms xy,
      (key mt (by rw [mul_assoc, et, ← mul_assoc, es]; simp [mul_assoc])).trans (drop _), key mt (by rw [mul_assoc, et, ← mul_assoc, xy, ← map_mul])⟩
  refine ⟨fun x => v (a x), ⟨by simpa [h.one] using val 1, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩, val⟩
  · obtain ⟨p, q, -, _, _, _, -⟩ := three x y 1; linarith [h.left p q]
  · obtain ⟨p, q, -, _, _, _, -⟩ := three x y 1; linarith [h.right p q]
  · obtain ⟨p, q, r, _, _, _, _, _⟩ := three x y z; linarith [h.frobenius p q r]

end Localises
end FormsAsCovers.Bound.Base
