import Mathlib

namespace AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels

open Classical in
theorem exists_rel_of_sum_eq_total_multiplicity {CC K : Type} (R : CC → CC → Prop) (hsymm : ∀ x y, R x y → R y x)
    (htrans : ∀ x y z, R x y → R y z → R x z) (f : CC → ℕ) (n : ℕ) (XX : Finset CC)
    (hXpos : ∀ x ∈ XX, 0 < f x) (hXcov : ∀ x, 0 < f x → ∃ x0 ∈ XX, R x0 x)
    (hfil : ∀ x', f x' = ∑ x ∈ XX.filter (fun x => R x' x), f x) (hsum : ∑ x ∈ XX, f x = n)
    (Y : Finset K) (e : K → CC) (hY : ∀ a ∈ Y, ∀ b ∈ Y, R (e a) (e b) → a = b) (hYsum : ∑ a ∈ Y, f (e a) = n)
    (x : CC) (hx : 0 < f x) : ∃ a ∈ Y, R (e a) x := by
  by_contra hno
  push Not at hno
  obtain ⟨x0, hx0, hR0⟩ := hXcov x hx
  have key : ∑ a ∈ Y, f (e a) = ∑ y ∈ XX, f y * (Y.filter (fun a => R (e a) y)).card := by
    rw [show ∑ a ∈ Y, f (e a) = ∑ a ∈ Y, ∑ y ∈ XX, if R (e a) y then f y else 0 from
      Finset.sum_congr rfl fun a _ => by rw [hfil, Finset.sum_filter], Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : ∀ y ∈ XX, (Y.filter (fun a => R (e a) y)).card ≤ 1 := fun y _ =>
    Finset.card_le_one.2 fun a ha b hb => by
      rw [Finset.mem_filter] at ha hb
      exact hY a ha.1 b hb.1 (htrans _ _ _ ha.2 (hsymm _ _ hb.2))
  have hz : (Y.filter (fun a => R (e a) x0)).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a ha hR => hno a ha (htrans _ _ _ hR hR0))
  have h1 : ∑ y ∈ XX, f y * (Y.filter (fun a => R (e a) y)).card ≤ ∑ y ∈ XX.erase x0, f y := by
    rw [← Finset.add_sum_erase XX _ hx0, hz, mul_zero, zero_add]
    exact Finset.sum_le_sum fun y hy =>
      (Nat.mul_le_mul_left _ (hle y (Finset.mem_of_mem_erase hy))).trans (mul_one _).le
  have h2 : ∑ y ∈ XX.erase x0, f y + f x0 = n := by rw [Finset.sum_erase_add _ _ hx0, hsum]
  have h3 := hXpos x0 hx0
  omega

end AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels
