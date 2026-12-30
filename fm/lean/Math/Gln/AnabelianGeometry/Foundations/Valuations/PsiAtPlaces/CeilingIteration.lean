import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

def CeilSubDiv (q : ℕ) (o N : ℤ) : ℤ := ⌈((N - o : ℤ) : ℚ) / q⌉

theorem ceilSubDiv_le (q : ℕ) (hq : 0 < q) (o N m : ℤ) :
    CeilSubDiv q o N ≤ m ↔ N - o ≤ m * q := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  unfold CeilSubDiv
  rw [Int.ceil_le, div_le_iff₀ hq']
  constructor <;> intro h <;> exact_mod_cast h

theorem int_eq_of_forall_le_iff_le {a b : ℤ} (h : ∀ m : ℤ, a ≤ m ↔ b ≤ m) : a = b :=
  le_antisymm ((h b).2 le_rfl) ((h a).1 le_rfl)

theorem ceilSubDiv_ceilSubDiv (q q' : ℕ) (hq : 0 < q) (hq' : 0 < q') (o o' N : ℤ) :
    CeilSubDiv q' o' (CeilSubDiv q o N) = CeilSubDiv (q * q') (o + q * o') N := by
  apply int_eq_of_forall_le_iff_le
  intro m
  rw [ceilSubDiv_le q' hq', ceilSubDiv_le (q * q') (Nat.mul_pos hq hq'),
    show CeilSubDiv q o N - o' ≤ m * q' ↔ CeilSubDiv q o N ≤ m * q' + o' by constructor <;> intro h <;> linarith,
    ceilSubDiv_le q hq]
  push_cast
  constructor <;> intro h <;> nlinarith

theorem ceilSubDiv_monotone (q : ℕ) (hq : 0 < q) (o : ℤ) : Monotone (CeilSubDiv q o) := by
  intro N N' h
  have := (ceilSubDiv_le q hq o N (CeilSubDiv q o N')).2
  apply this
  have h2 := (ceilSubDiv_le q hq o N' (CeilSubDiv q o N')).1 le_rfl
  linarith

theorem apply_add_mul_eq_apply_add {q : ℕ} {f : ℤ → ℤ} (hf : ∀ N, f (N + q) = f N + 1) (k : ℤ) (N : ℤ) :
    f (N + q * k) = f N + k := by
  induction k using Int.induction_on generalizing N with
  | zero => simp
  | succ k ih =>
    rw [show N + (q : ℤ) * (k + 1) = (N + q * k) + q by ring, hf, ih]; ring
  | pred k ih =>
    have := hf (N + q * (-(k : ℤ) - 1))
    rw [show N + (q : ℤ) * (-(k : ℤ) - 1) + q = N + q * (-(k : ℤ)) by ring, ih] at this
    linarith

theorem exists_eq_ceilSubDiv_of_monotone (q : ℕ) (hq : 0 < q) (f : ℤ → ℤ) (hm : Monotone f)
    (hf : ∀ N, f (N + q) = f N + 1) : ∃ o : ℤ, ∀ N, f N = CeilSubDiv q o N := by
  classical
  have hs := apply_add_mul_eq_apply_add hf
  obtain ⟨T, hT, hTm⟩ := Int.exists_greatest_of_bdd (P := fun z => f z ≤ 0)
    ⟨q * (1 - f 0) - 1, fun z hz => by
      by_contra hc
      push_neg at hc
      have h1 : f (0 + q * (1 - f 0)) ≤ f z := hm (by linarith)
      rw [hs] at h1
      linarith⟩
    ⟨0 + q * (-(f 0)), by rw [hs]; linarith⟩
  refine ⟨T, fun N => int_eq_of_forall_le_iff_le fun m => ?_⟩
  rw [ceilSubDiv_le q hq]
  constructor
  · intro h
    have e := hs (-m) N
    have : f (N + q * (-m)) ≤ 0 := by rw [e]; linarith
    have := hTm _ this
    nlinarith
  · intro h
    have h1 : f (N + q * (-m)) ≤ f T := hm (by nlinarith)
    rw [hs] at h1
    linarith

theorem ceilSubDiv_iterate (q : ℕ) (hq : 0 < q) (o : ℤ) (n : ℕ) (N : ℤ) :
    (CeilSubDiv q o)^[n] N = CeilSubDiv (q ^ n) (o * ∑ i ∈ Finset.range n, (q : ℤ) ^ i) N := by
  induction n generalizing N with
  | zero =>
    simp only [Function.iterate_zero, id, pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
    apply int_eq_of_forall_le_iff_le; intro m; rw [ceilSubDiv_le 1 one_pos]; push_cast; constructor <;> intro h <;> linarith
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ceilSubDiv_ceilSubDiv (q ^ n) q (pow_pos hq n) hq, ← pow_succ,
      Finset.sum_range_succ]
    congr 1; push_cast; ring

theorem int_sub_one_mul_geom_sum (q : ℕ) (n : ℕ) :
    ((q : ℤ) - 1) * ∑ i ∈ Finset.range n, (q : ℤ) ^ i = (q : ℤ) ^ n - 1 := by
  rw [mul_comm, geom_sum_mul]

end Hzk
end G
end PadicSections
