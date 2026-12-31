import Mathlib

namespace PadicSections
namespace V

section A

variable {A K : Type} [AddCommGroup A] [Field K] {N : ℕ} {e : A → A → K}

theorem weil_torsionPairing_ne_zero (hN : 1 ≤ N) (hpow : ∀ x y : A, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    {x y : A} (hx : N • x = 0) (hy : N • y = 0) : e x y ≠ 0 := by
  intro h
  have := hpow x y hx hy
  rw [h, zero_pow (by omega)] at this
  exact zero_ne_one this

theorem weil_nsmul_nsmul_eq_zero_of_torsion {x : A} (hx : N • x = 0) (c : ℕ) : N • (c • x) = 0 := by
  rw [smul_comm, hx, smul_zero]

theorem weil_torsionPairing_zero_left (hN : 1 ≤ N) (hpow : ∀ x y : A, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (hadd : ∀ x x' y : A, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    {y : A} (hy : N • y = 0) : e 0 y = 1 := by
  have h0 : N • (0 : A) = 0 := smul_zero _
  have h := hadd 0 0 y h0 h0 hy
  rw [add_zero] at h
  have hne := weil_torsionPairing_ne_zero hN hpow h0 hy
  have : e 0 y * 1 = e 0 y * e 0 y := by rw [mul_one]; exact h
  exact (mul_left_cancel₀ hne this).symm

theorem weil_torsionPairing_nsmul_left (hN : 1 ≤ N) (hpow : ∀ x y : A, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (hadd : ∀ x x' y : A, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    {x y : A} (hx : N • x = 0) (hy : N • y = 0) (c : ℕ) : e (c • x) y = e x y ^ c := by
  induction c with
  | zero => rw [zero_smul, pow_zero]; exact weil_torsionPairing_zero_left hN hpow hadd hy
  | succ c ih =>
    rw [succ_nsmul, hadd _ _ _ (weil_nsmul_nsmul_eq_zero_of_torsion hx c) hx hy, ih, pow_succ]

theorem weil_torsionPairing_add_right (hadd : ∀ x x' y : A, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    (hskew : ∀ x y : A, N • x = 0 → N • y = 0 → e y x = (e x y)⁻¹)
    {x y y' : A} (hx : N • x = 0) (hy : N • y = 0) (hy' : N • y' = 0) :
    e x (y + y') = e x y * e x y' := by
  have hyy : N • (y + y') = 0 := by rw [smul_add, hy, hy', add_zero]
  have h1 : e (y + y') x = (e x (y + y'))⁻¹ := hskew x (y + y') hx hyy
  have h2 : e y x = (e x y)⁻¹ := hskew x y hx hy
  have h3 : e y' x = (e x y')⁻¹ := hskew x y' hx hy'
  rw [hadd y y' x hy hy' hx, h2, h3, ← mul_inv] at h1
  exact (inv_injective h1).symm

theorem weil_torsionPairing_nsmul_right (hN : 1 ≤ N) (hpow : ∀ x y : A, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (hadd : ∀ x x' y : A, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    (hskew : ∀ x y : A, N • x = 0 → N • y = 0 → e y x = (e x y)⁻¹)
    {x y : A} (hx : N • x = 0) (hy : N • y = 0) (c : ℕ) : e x (c • y) = e x y ^ c := by
  rw [hskew _ _ (weil_nsmul_nsmul_eq_zero_of_torsion hy c) hx, weil_torsionPairing_nsmul_left hN hpow hadd hy hx, hskew _ _ hx hy,
    inv_pow, inv_inv]

end A

end V
end PadicSections

namespace PadicSections
namespace V

section A2

variable {A K : Type} [AddCommGroup A] [Field K] {N : ℕ} {e : A → A → K} {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem weil_nsmul_sum_nsmul_eq_zero_of_torsion (u : ι → A) (hu : ∀ i, N • u i = 0) (a : ι → ℕ) (s : Finset ι) :
    N • ∑ i ∈ s, a i • u i = 0 := by
  rw [Finset.smul_sum]
  exact Finset.sum_eq_zero fun i _ => weil_nsmul_nsmul_eq_zero_of_torsion (hu i) (a i)

theorem weil_torsionPairing_sum_left (hN : 1 ≤ N) (hpow : ∀ x y : A, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (hadd : ∀ x x' y : A, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    (u : ι → A) (hu : ∀ i, N • u i = 0) (a : ι → ℕ) {y : A} (hy : N • y = 0) :
    e (∑ i, a i • u i) y = ∏ i, e (u i) y ^ a i := by
  classical
  suffices h : ∀ s : Finset ι, e (∑ i ∈ s, a i • u i) y = ∏ i ∈ s, e (u i) y ^ a i from h _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact weil_torsionPairing_zero_left hN hpow hadd hy
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj,
      hadd _ _ _ (weil_nsmul_nsmul_eq_zero_of_torsion (hu j) (a j)) (weil_nsmul_sum_nsmul_eq_zero_of_torsion u hu a s) hy, ih,
      weil_torsionPairing_nsmul_left hN hpow hadd (hu j) hy]

theorem weil_torsionPairing_sum_right (hN : 1 ≤ N) (hpow : ∀ x y : A, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (hadd : ∀ x x' y : A, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    (hskew : ∀ x y : A, N • x = 0 → N • y = 0 → e y x = (e x y)⁻¹)
    (u : ι → A) (hu : ∀ i, N • u i = 0) (c : ι → ℕ) {x : A} (hx : N • x = 0) :
    e x (∑ j, c j • u j) = ∏ j, e x (u j) ^ c j := by
  classical
  suffices h : ∀ s : Finset ι, e x (∑ j ∈ s, c j • u j) = ∏ j ∈ s, e x (u j) ^ c j from h _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, hskew 0 x (smul_zero N) hx,
      weil_torsionPairing_zero_left hN hpow hadd hx, inv_one]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj,
      weil_torsionPairing_add_right hadd hskew hx (weil_nsmul_nsmul_eq_zero_of_torsion (hu j) (c j)) (weil_nsmul_sum_nsmul_eq_zero_of_torsion u hu c s), ih,
      weil_torsionPairing_nsmul_right hN hpow hadd hskew hx (hu j)]

theorem weil_torsionPairing_sum_sum_eq_pow (hN : 1 ≤ N) (hpow : ∀ x y : A, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (hadd : ∀ x x' y : A, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    (hskew : ∀ x y : A, N • x = 0 → N • y = 0 → e y x = (e x y)⁻¹)
    (u : ι → A) (hu : ∀ i, N • u i = 0) (a c : ι → ℕ) (ζ : K) (R : ι → ι → ℕ)
    (hR : ∀ i j, e (u i) (u j) = ζ ^ R i j) :
    e (∑ i, a i • u i) (∑ j, c j • u j) = ζ ^ (∑ i, ∑ j, a i * c j * R i j) := by
  rw [weil_torsionPairing_sum_left hN hpow hadd u hu a (weil_nsmul_sum_nsmul_eq_zero_of_torsion u hu c _), ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [weil_torsionPairing_sum_right hN hpow hadd hskew u hu c (hu i), ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hR, ← pow_mul, ← pow_mul]
  ring_nf

end A2

end V
end PadicSections
