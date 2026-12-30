import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.Leibniz
set_option autoImplicit false
open scoped Classical
namespace ArtinGaloisProofs.LabelHadamardSplit
open ArtinGaloisProofs.CapProductCycle

def prismPt {H : Type} (xs ys : ℕ → H) (j i : ℕ) : H := if i ≤ j then xs i else ys (i - 1)

theorem prism_comb {H : Type} (q : ℕ) (f : (Fin (q + 1) → H) → ℂ) (xs ys : ℕ → H)
    (hcoc : ∀ j ≤ q, ∑ i ∈ Finset.range (q + 2), (-1 : ℂ) ^ i * f (fun l => prismPt xs ys j (sk i l.val)) = 0) :
    f (fun l => ys l.val) - f (fun l => xs l.val) =
      ∑ k ∈ Finset.range (q + 1), (-1 : ℂ) ^ k *
        ∑ j ∈ Finset.range q, (-1 : ℂ) ^ j * f (fun l => prismPt (fun i => xs (sk k i)) (fun i => ys (sk k i)) j l.val) := by
  set F1 : ℕ → ℕ → ℂ := fun i j => f (fun l => prismPt (fun a => xs (sk i a)) (fun a => ys (sk i a)) j l.val) with hF1
  set A : ℕ → ℂ := fun j => f (fun l : Fin (q + 1) => if l.val < j then xs l.val else ys l.val) with hA
  have hj : ∀ j ≤ q, ∑ i ∈ Finset.range j, (-1 : ℂ) ^ i * F1 i (j - 1) + (-1 : ℂ) ^ j * A j +
      (-1 : ℂ) ^ (j + 1) * A (j + 1) + ∑ m ∈ Finset.range (q - j), (-1 : ℂ) ^ (j + 2 + m) * F1 (j + 1 + m) j = 0 := by
    intro j hjq
    rw [← hcoc j hjq, show q + 2 = j + (q - j + 1 + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ',
      Finset.sum_range_succ']
    have e1 : ∀ i ∈ Finset.range j, (-1 : ℂ) ^ i * F1 i (j - 1) =
        (-1 : ℂ) ^ i * f (fun l => prismPt xs ys j (sk i l.val)) := by
      intro i hi
      have := Finset.mem_range.1 hi
      simp only [hF1]
      congr 2
      funext l
      simp only [prismPt, sk]
      split_ifs <;> first | rfl | (congr 1; omega) | omega
    have e2 : A j = f (fun l => prismPt xs ys j (sk (j + 0) l.val)) := by
      simp only [hA]
      congr 1
      funext l
      simp only [prismPt, sk]
      split_ifs <;> first | rfl | (congr 1; omega) | omega
    have e3 : A (j + 1) = f (fun l => prismPt xs ys j (sk (j + (0 + 1)) l.val)) := by
      simp only [hA]
      congr 1
      funext l
      simp only [prismPt, sk]
      split_ifs <;> first | rfl | (congr 1; omega) | omega
    have e4 : ∀ m ∈ Finset.range (q - j), (-1 : ℂ) ^ (j + 2 + m) * F1 (j + 1 + m) j =
        (-1 : ℂ) ^ (j + (m + 1 + 1)) * f (fun l => prismPt xs ys j (sk (j + (m + 1 + 1)) l.val)) := by
      intro m hm
      simp only [hF1]
      rw [show j + (m + 1 + 1) = j + 2 + m by omega]
      congr 2
      funext l
      simp only [prismPt, sk]
      split_ifs <;> first | rfl | (congr 1; omega) | omega
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e4, e2, e3]
    ring
  have hsq : ∀ j : ℕ, (-1 : ℂ) ^ j * (-1) ^ j = 1 := fun j => by rw [← mul_pow]; norm_num
  have total : ∑ j ∈ Finset.range (q + 1), (-1 : ℂ) ^ j * ∑ i ∈ Finset.range j, (-1 : ℂ) ^ i * F1 i (j - 1) +
      ∑ j ∈ Finset.range (q + 1), (A j - A (j + 1)) +
      ∑ j ∈ Finset.range (q + 1), (-1 : ℂ) ^ j * ∑ m ∈ Finset.range (q - j), (-1 : ℂ) ^ (j + 2 + m) * F1 (j + 1 + m) j = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hjr => ?_
    have h := hj j (by have := Finset.mem_range.1 hjr; omega)
    linear_combination (-1 : ℂ) ^ j * h + (A (j + 1) - A j) * hsq j
  have hS1 : ∑ j ∈ Finset.range (q + 1), (-1 : ℂ) ^ j * ∑ i ∈ Finset.range j, (-1 : ℂ) ^ i * F1 i (j - 1) =
      ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range (j + 1), -((-1 : ℂ) ^ (i + j) * F1 i j) := by
    rw [Finset.sum_range_succ']
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_cancel]
    ring
  have hS2 : ∑ j ∈ Finset.range (q + 1), (-1 : ℂ) ^ j * ∑ m ∈ Finset.range (q - j), (-1 : ℂ) ^ (j + 2 + m) * F1 (j + 1 + m) j =
      ∑ j ∈ Finset.range q, ∑ m ∈ Finset.range (q - j), -((-1 : ℂ) ^ (j + 1 + m + j) * F1 (j + 1 + m) j) := by
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hR : ∑ k ∈ Finset.range (q + 1), (-1 : ℂ) ^ k * ∑ j ∈ Finset.range q, (-1 : ℂ) ^ j * F1 k j =
      ∑ j ∈ Finset.range q, (∑ i ∈ Finset.range (j + 1), (-1 : ℂ) ^ (i + j) * F1 i j +
        ∑ m ∈ Finset.range (q - j), (-1 : ℂ) ^ (j + 1 + m + j) * F1 (j + 1 + m) j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hjr => ?_
    rw [show q + 1 = (j + 1) + (q - j) by have := Finset.mem_range.1 hjr; omega, Finset.sum_range_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun m _ => by ring
  have hA0 : A 0 = f (fun l => ys l.val) := by simp [hA]
  have hAq : A (q + 1) = f (fun l => xs l.val) := by
    simp only [hA]
    congr 1
    funext l
    rw [if_pos l.isLt]
  rw [hS1, hS2, Finset.sum_range_sub' A (q + 1), hA0, hAq] at total
  simp only [Finset.sum_neg_distrib] at total
  rw [hR, Finset.sum_add_distrib]
  linear_combination total
end ArtinGaloisProofs.LabelHadamardSplit
