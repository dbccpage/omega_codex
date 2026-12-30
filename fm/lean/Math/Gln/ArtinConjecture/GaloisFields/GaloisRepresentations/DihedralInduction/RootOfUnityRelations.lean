import Mathlib

set_option autoImplicit false
open Polynomial
namespace ArtinGaloisProofs.F8E_8a
variable {p : ℕ} [hp : Fact p.Prime]

theorem root_rel {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (f : ZMod p → ℤ)
    (h : ∑ x, (f x : ℂ) * ζ ^ x.val = 0) (x y : ZMod p) : f x = f y := by
  classical
  let q : ℚ[X] := ∑ z : ZMod p, C (f z : ℚ) * X ^ z.val
  have cq : ∀ z : ZMod p, q.coeff z.val = f z := fun z => by
    simp only [q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single z (fun w _ hw => by
      rw [if_neg fun e => hw (ZMod.val_injective p e.symm), mul_zero]) (by simp)]
    simp
  have hd : cyclotomic p ℚ ∣ q := by
    rw [cyclotomic_eq_minpoly_rat hζ hp.out.pos]
    exact minpoly.dvd ℚ ζ (by simpa [q, map_sum] using h)
  obtain ⟨r, hr⟩ := hd
  by_cases r0 : r = 0
  · have a := cq x; have b := cq y
    rw [hr, r0, mul_zero, coeff_zero] at a b
    exact_mod_cast a.symm.trans b
  have dq : q.natDegree ≤ p - 1 := natDegree_sum_le_of_forall_le _ _ fun z _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (ZMod.val_lt z))
  rw [hr, natDegree_mul (cyclotomic_ne_zero _ _) r0, natDegree_cyclotomic, Nat.totient_prime hp.out] at dq
  obtain ⟨c, rfl⟩ : ∃ c, C c = r := ⟨_, (eq_C_of_natDegree_eq_zero (by omega)).symm⟩
  have e : ∀ z : ZMod p, (f z : ℚ) = c := fun z => by
    rw [← cq, hr, coeff_mul_C, cyclotomic_prime, finsetSum_coeff]
    simp [coeff_X_pow, ZMod.val_lt z]
  exact_mod_cast (e x).trans (e y).symm

theorem shift_sum (v : ZMod p → ℤ) (J : Finset (ZMod p)) (h0 : J.Nonempty) (h1 : J ≠ Finset.univ)
    (S : ℤ) (h : ∀ k : ZMod p, ∑ x ∈ J, v (x - k) = S) (a b : ZMod p) : v a = v b := by
  classical
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ p := ⟨_, Complex.isPrimitiveRoot_exp p hp.out.ne_zero⟩
  let e : ZMod p → ℂ := fun x => ζ ^ x.val
  have ea : ∀ x y, e (x + y) = e x * e y := fun x y => by
    simp only [e, ← pow_add, ZMod.val_add]
    exact (pow_eq_pow_mod (x.val + y.val) hζ.pow_eq_one).symm
  have es : ∑ x : ZMod p, e x = 0 := by
    have h2 : e 1 ≠ 1 := by
      simpa [e, ZMod.val_one] using hζ.ne_one hp.out.one_lt
    have := Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) e
    simp only [Equiv.coe_addLeft, ea, ← Finset.mul_sum] at this
    by_contra hne
    exact h2 (mul_right_cancel₀ hne (this.trans (one_mul _).symm))
  have H : (∑ x ∈ J, e (-x)) * ∑ y, (v y : ℂ) * e y = 0 := by
    calc
      _ = ∑ x ∈ J, ∑ k, (v (x - k) : ℂ) * e (-k) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Equiv.sum_comp (Equiv.subLeft x) fun y => (v y : ℂ) * e y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Equiv.subLeft_apply]
        rw [mul_left_comm, ← ea]
        congr 2
        abel
      _ = ∑ k, (S : ℂ) * e (-k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, ← Int.cast_sum, h]
      _ = 0 := by
        rw [← Finset.mul_sum, show ∑ i, e (-i) = 0 from (Equiv.sum_comp (Equiv.neg (ZMod p)) e).trans es, mul_zero]
  rcases mul_eq_zero.1 H with H | H
  · obtain ⟨x, hx⟩ := h0
    obtain ⟨y, hy⟩ : ∃ y, y ∉ J := by
      by_contra hc
      push Not at hc
      exact h1 (Finset.eq_univ_of_forall hc)
    have := root_rel hζ (fun z => if -z ∈ J then 1 else 0) (by
      rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
      simpa [Finset.sum_ite_mem] using H) (-x) (-y)
    simp [hx, hy] at this
  · exact root_rel hζ v H a b

end ArtinGaloisProofs.F8E_8a
