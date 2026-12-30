import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ComparisonHomotopy.CycleFaces
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ComparisonHomotopy
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass ArtinGalois.GaussianPrismHomotopy

theorem prism_split (hPr : Prism) {V : Type} [Zero V] (p : ℕ) (T : (ℕ → V) → ℂ)
    (hT : ∀ f f' : ℕ → V, (∀ n ≤ p, f n = f' n) → T f = T f') (u u2 : Fin (p + 1) → V) :
    T (extendByZero₂ u2) - T (extendByZero₂ u) =
      ∑ i ∈ range (p + 1), (-1 : ℂ) ^ i * ∑ j ∈ range (p + 2), (-1 : ℂ) ^ j * T (pr i (extendByZero₂ u) (extendByZero₂ u2) ∘ sk j) +
      ∑ i ∈ range p, (-1 : ℂ) ^ i * ∑ k : Fin (p + 1), (-1 : ℂ) ^ k.val *
        T (pr i (extendByZero₂ (u ∘ k.succAbove)) (extendByZero₂ (u2 ∘ k.succAbove))) := by
  have h := hPr V p T hT (extendByZero₂ u) (extendByZero₂ u2)
  have e1 : ∑ i ∈ range (p + 1), ∑ j ∈ range (p + 2), (-1 : ℂ) ^ (i + j) * T (pr i (extendByZero₂ u) (extendByZero₂ u2) ∘ sk j) =
      ∑ i ∈ range (p + 1), (-1 : ℂ) ^ i * ∑ j ∈ range (p + 2), (-1 : ℂ) ^ j * T (pr i (extendByZero₂ u) (extendByZero₂ u2) ∘ sk j) := by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  have e2 : ∑ k ∈ range (p + 1), ∑ i ∈ range p, (-1 : ℂ) ^ (k + i) * T (pr i (extendByZero₂ u ∘ sk k) (extendByZero₂ u2 ∘ sk k)) =
      ∑ i ∈ range p, (-1 : ℂ) ^ i * ∑ k : Fin (p + 1), (-1 : ℂ) ^ k.val *
        T (pr i (extendByZero₂ (u ∘ k.succAbove)) (extendByZero₂ (u2 ∘ k.succAbove))) := by
    rw [Finset.sum_range (fun k => ∑ i ∈ range p, (-1 : ℂ) ^ (k + i) * T (pr i (extendByZero₂ u ∘ sk k) (extendByZero₂ u2 ∘ sk k))),
      Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [extendByZero_comp_skip, extendByZero_comp_skip, pow_add]; ring
  rw [e1, e2] at h
  linear_combination -h

theorem shuffle_boundary_left_succAbove (hEZ : EilenbergZilberShuffle) {V : Type} [Zero V] (S : Set V) (m m' : ℕ) (hm' : 0 < m') (C : (ℕ → V × V) → ℂ)
    (hC : Coc S (m + m' + 1) C) (W : ℕ → V) (u : Fin (m' + 1) → V) (hW : ∀ n ≤ m + 1, W n ∈ S)
    (hx : ∀ n ≤ m', extendByZero₂ u n ∈ S) :
    ∑ j ∈ Finset.range (m + 2), (-1 : ℂ) ^ j * shN m m' C (W ∘ sk j) (extendByZero₂ u) =
      (-1) ^ m * ∑ k : Fin (m' + 1), (-1 : ℂ) ^ k.val * shN (m + 1) (m' - 1) C W (extendByZero₂ (u ∘ k.succAbove)) := by
  rw [shuffle_boundary_left_of_pos hEZ S m m' hm' C hC W (extendByZero₂ u) hW hx,
    Finset.sum_range (fun k => (-1 : ℂ) ^ k * shN (m + 1) (m' - 1) C W (extendByZero₂ u ∘ sk k))]
  simp only [extendByZero_comp_skip]

theorem shuffle_boundary_right_succAbove (hEZ : EilenbergZilberShuffle) {V : Type} [Zero V] (S : Set V) (m m' : ℕ) (hm : 0 < m) (C : (ℕ → V × V) → ℂ)
    (hC : Coc S (m + m' + 1) C) (u : Fin (m + 1) → V) (W : ℕ → V) (hY : ∀ n ≤ m, extendByZero₂ u n ∈ S)
    (hW : ∀ n ≤ m' + 1, W n ∈ S) :
    ∑ k ∈ Finset.range (m' + 2), (-1 : ℂ) ^ k * shN m m' C (extendByZero₂ u) (W ∘ sk k) =
      (-1) ^ (m - 1) * ∑ j : Fin (m + 1), (-1 : ℂ) ^ j.val * shN (m - 1) (m' + 1) C (extendByZero₂ (u ∘ j.succAbove)) W := by
  rw [shuffle_boundary_right_of_pos hEZ S m m' hm C hC (extendByZero₂ u) W hY hW,
    Finset.sum_range (fun j => (-1 : ℂ) ^ j * shN (m - 1) (m' + 1) C (extendByZero₂ u ∘ sk j) W)]
  simp only [extendByZero_comp_skip]

theorem finsupp_sum_linearCombination_eq_zero {α M : Type} [Zero M] (f : α →₀ M) {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (g : ι → α → M → ℂ) (h : ∀ i ∈ s, f.sum (g i) = 0) : (f.sum fun a m => ∑ i ∈ s, c i * g i a m) = 0 := by
  unfold Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Finset.mul_sum]
  have h' := h i hi
  unfold Finsupp.sum at h'
  rw [h', mul_zero]

theorem finsupp_sum_eq_zero_of_support {α M : Type} [Zero M] (f : α →₀ M) (g : α → M → ℂ) (h : ∀ a ∈ f.support, g a (f a) = 0) :
    f.sum g = 0 := Finset.sum_eq_zero h

theorem pr_mem_of_le {V : Type} (S : Set V) (m i : ℕ) (hi : i ≤ m) (x y : ℕ → V) (hx : ∀ n ≤ m, x n ∈ S)
    (hy : ∀ n ≤ m, y n ∈ S) : ∀ n ≤ m + 1, pr i x y n ∈ S := by
  intro n hn
  unfold pr
  split_ifs with h
  · exact hx n (by omega)
  · exact hy (n - 1) (by omega)

theorem pr_mem_of_lt {V : Type} (S : Set V) (m i : ℕ) (hi : i < m) (f1 f2 : ℕ → V)
    (h : ∀ n < m, f1 n ∈ S ∧ f2 n ∈ S) : ∀ n ≤ m, pr i f1 f2 n ∈ S := by
  intro n hn
  unfold pr
  split_ifs with h'
  · exact (h n (by omega)).1
  · exact (h (n - 1) (by omega)).2

end ArtinGaloisProofs.ComparisonHomotopy
