import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.AveragingIdempotent
noncomputable section
open Classical
namespace PadicSections.G.UniformizerAdicCompleteness
open PadicSections.G.IdempotentQuotientTorsionFree

theorem quotient_exists_adic_series_sum {T : Type} [CommRing T] (I : Ideal T) (p : T)
    (hcpl : ∀ a : ℕ → T, ∃ s, ∀ N, ∃ b, s = ∑ n ∈ Finset.range N, p ^ n * a n + p ^ N * b)
    (a : ℕ → T ⧸ I) : ∃ s : T ⧸ I, ∀ N, ∃ b : T ⧸ I,
      s = ∑ n ∈ Finset.range N, Ideal.Quotient.mk I p ^ n * a n + Ideal.Quotient.mk I p ^ N * b := by
  choose a' ha' using fun n => Ideal.Quotient.mk_surjective (a n)
  obtain ⟨s, hs⟩ := hcpl a'
  refine ⟨Ideal.Quotient.mk I s, fun N => ?_⟩
  obtain ⟨b, hb⟩ := hs N
  refine ⟨Ideal.Quotient.mk I b, ?_⟩
  rw [hb, map_add, map_sum, map_mul, map_pow]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_pow, ha']

section S
variable {A : Type} [CommRing A] (p π u v : A) (e : ℕ) (he : 0 < e) (hπ : π ^ e = p * u) (huv : u * v = 1)

include he hπ huv in
theorem eq_zero_of_uniformizer_mul_eq_zero (hnz : ∀ a : A, p * a = 0 → a = 0) (a : A) (h : π * a = 0) : a = 0 := by
  have h1 : π ^ e * a = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt he
    rw [show 0 + d + 1 = d + 1 by omega, pow_succ, mul_assoc, h, mul_zero]
  rw [hπ] at h1
  have h2 : u * a = 0 := hnz _ (by linear_combination h1)
  linear_combination v * h2 - a * huv

include hπ in
theorem sepπ (hsep : ∀ y : A, (∀ m : ℕ, ∃ b, y = p ^ m * b) → y = 0) (y : A)
    (h : ∀ m : ℕ, ∃ b, y = π ^ m * b) : y = 0 := by
  apply hsep
  intro m
  obtain ⟨b, hb⟩ := h (e * m)
  refine ⟨u ^ m * b, ?_⟩
  rw [hb, pow_mul, hπ, mul_pow]; ring

include hπ huv in
theorem pM (M : ℕ) : p ^ M = π ^ (e * M) * v ^ M := by
  rw [pow_mul, hπ, mul_pow, mul_assoc, ← mul_pow, huv, one_pow, mul_one]

include hπ in
theorem reidx (a : ℕ → A) (M : ℕ) : ∑ n ∈ Finset.range (e * M), π ^ n * a n =
    ∑ j ∈ Finset.range e, π ^ j * ∑ m ∈ Finset.range M, p ^ m * (u ^ m * a (e * m + j)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show e * (M + 1) = e * M + e by ring, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ, mul_add, pow_add, pow_mul, hπ]
    ring

include he hπ huv in
theorem exists_uniformizer_adic_sum (hcpl : ∀ a : ℕ → A, ∃ s, ∀ N, ∃ b, s = ∑ n ∈ Finset.range N, p ^ n * a n + p ^ N * b)
    (a : ℕ → A) : ∃ s, ∀ N, ∃ b, s = ∑ n ∈ Finset.range N, π ^ n * a n + π ^ N * b := by
  choose s β hs using fun j => hcpl (fun m => u ^ m * a (e * m + j))
  refine ⟨∑ j ∈ Finset.range e, π ^ j * s j, fun N => ?_⟩
  have hN : N ≤ e * N := Nat.le_mul_of_pos_left N he
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hN
  refine ⟨∑ x ∈ Finset.range d, π ^ x * a (N + x) +
      π ^ d * ∑ j ∈ Finset.range e, π ^ j * (v ^ N * β j N), ?_⟩
  have h1 : ∑ j ∈ Finset.range e, π ^ j * s j = ∑ n ∈ Finset.range (e * N), π ^ n * a n +
      ∑ j ∈ Finset.range e, π ^ j * (p ^ N * β j N) := by
    rw [reidx p π u e hπ a N, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs j N]; ring
  rw [h1, hd, Finset.sum_range_add, pM p π u v e hπ huv N, hd]
  simp only [Finset.mul_sum, pow_add]
  rw [add_assoc]
  congr 1
  simp only [mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring
end S
end PadicSections.G.UniformizerAdicCompleteness
