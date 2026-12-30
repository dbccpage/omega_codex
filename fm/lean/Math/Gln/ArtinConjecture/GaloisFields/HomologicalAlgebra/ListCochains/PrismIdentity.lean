import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.ComparisonHomotopy
set_option autoImplicit false
open Finset
noncomputable section
namespace ArtinGaloisProofs.z4prism
open ArtinGalois.GaussianPrismHomotopy
section prism
variable {V : Type}

theorem prism_face_self (x y : ℕ → V) (i : ℕ) : pr i x y ∘ sk i = fun n => if n < i then x n else y n := by
  funext n; simp only [Function.comp_apply, pr, sk]; split_ifs <;> first | rfl | omega

theorem prism_face_succ (x y : ℕ → V) (i : ℕ) : pr i x y ∘ sk (i + 1) = fun n => if n < i + 1 then x n else y n := by
  funext n; simp only [Function.comp_apply, pr, sk]; split_ifs <;> first | rfl | omega

theorem prism_face_of_lt (x y : ℕ → V) {i j : ℕ} (h : j < i) : pr i x y ∘ sk j = pr (i - 1) (x ∘ sk j) (y ∘ sk j) := by
  funext n; simp only [Function.comp_apply, pr, sk]; split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem prism_face_of_add_two_le (x y : ℕ → V) {i j : ℕ} (h : i + 2 ≤ j) :
    pr i x y ∘ sk j = pr i (x ∘ sk (j - 1)) (y ∘ sk (j - 1)) := by
  funext n; simp only [Function.comp_apply, pr, sk]; split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem neg_one_pow_add_self (i : ℕ) : (-1 : ℂ) ^ (i + i) = 1 := by
  rw [← two_mul, pow_mul]; simp

theorem neg_one_pow_add_succ (i : ℕ) : (-1 : ℂ) ^ (i + (i + 1)) = -1 := by
  rw [show i + (i + 1) = 2 * i + 1 by ring, pow_succ, pow_mul]; simp

theorem inner_split (p : ℕ) (T : (ℕ → V) → ℂ) (x y : ℕ → V) {i : ℕ} (hi : i ≤ p) :
    ∑ j ∈ range (p + 2), (-1 : ℂ) ^ (i + j) * T (pr i x y ∘ sk j) =
      (∑ j ∈ range i, (-1 : ℂ) ^ (i + j) * T (pr (i - 1) (x ∘ sk j) (y ∘ sk j))) +
      (T (fun n => if n < i then x n else y n) - T (fun n => if n < i + 1 then x n else y n)) +
      ∑ j ∈ Ico (i + 2) (p + 2), (-1 : ℂ) ^ (i + j) * T (pr i (x ∘ sk (j - 1)) (y ∘ sk (j - 1))) := by
  have e1 : ∑ j ∈ range i, (-1 : ℂ) ^ (i + j) * T (pr i x y ∘ sk j) =
      ∑ j ∈ range i, (-1 : ℂ) ^ (i + j) * T (pr (i - 1) (x ∘ sk j) (y ∘ sk j)) :=
    Finset.sum_congr rfl fun j hj => by rw [prism_face_of_lt x y (Finset.mem_range.1 hj)]
  have e2 : ∑ j ∈ Ico (i + 2) (p + 2), (-1 : ℂ) ^ (i + j) * T (pr i x y ∘ sk j) =
      ∑ j ∈ Ico (i + 2) (p + 2), (-1 : ℂ) ^ (i + j) * T (pr i (x ∘ sk (j - 1)) (y ∘ sk (j - 1))) :=
    Finset.sum_congr rfl fun j hj => by rw [prism_face_of_add_two_le x y (Finset.mem_Ico.1 hj).1]
  have e3 : ∑ j ∈ Ico i (p + 2), (-1 : ℂ) ^ (i + j) * T (pr i x y ∘ sk j) =
      (-1 : ℂ) ^ (i + i) * T (pr i x y ∘ sk i) + ((-1 : ℂ) ^ (i + (i + 1)) * T (pr i x y ∘ sk (i + 1)) +
        ∑ j ∈ Ico (i + 2) (p + 2), (-1 : ℂ) ^ (i + j) * T (pr i x y ∘ sk j)) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (show i < p + 2 by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show i + 1 < p + 2 by omega)]
  rw [← Finset.sum_range_add_sum_Ico _ (show i ≤ p + 2 by omega), e3, e1, e2, prism_face_self, prism_face_succ,
    neg_one_pow_add_self, neg_one_pow_add_succ]
  ring

end prism
end ArtinGaloisProofs.z4prism

open ArtinGaloisProofs.z4prism ArtinGalois.GaussianPrismHomotopy in
theorem ArtinGalois.GaussianPrismHomotopy.prism_holds : ArtinGalois.GaussianPrismHomotopy.Prism := by
  intro V p T hT x y
  have h1 : ∑ i ∈ range (p + 1), ∑ j ∈ range (p + 2), (-1 : ℂ) ^ (i + j) * T (pr i x y ∘ sk j) =
      ∑ i ∈ range (p + 1), ((∑ j ∈ range i, (-1 : ℂ) ^ (i + j) * T (pr (i - 1) (x ∘ sk j) (y ∘ sk j))) +
      (T (fun n => if n < i then x n else y n) - T (fun n => if n < i + 1 then x n else y n)) +
      ∑ j ∈ Ico (i + 2) (p + 2), (-1 : ℂ) ^ (i + j) * T (pr i (x ∘ sk (j - 1)) (y ∘ sk (j - 1)))) :=
    Finset.sum_congr rfl fun i hi => inner_split p T x y (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun i => T (fun n => if n < i then x n else y n))]
  have hx : T (fun n => if n < p + 1 then x n else y n) = T x := hT _ _ fun n hn => by simp [show n < p + 1 by omega]
  have hy : T (fun n => if n < 0 then x n else y n) = T y := by congr 1
  rw [hx, hy]
  set f : ℕ → ℕ → ℂ := fun k i => (-1 : ℂ) ^ (k + i) * T (pr i (x ∘ sk k) (y ∘ sk k)) with hf
  have A1 : ∑ i ∈ range (p + 1), ∑ j ∈ range i, (-1 : ℂ) ^ (i + j) * T (pr (i - 1) (x ∘ sk j) (y ∘ sk j)) =
      -∑ i ∈ range p, ∑ k ∈ range (i + 1), f k i := by
    rw [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hf, Nat.add_sub_cancel]
    rw [show i + 1 + k = (k + i) + 1 by ring, pow_succ]; ring
  have A2 : ∑ i ∈ range (p + 1), ∑ j ∈ Ico (i + 2) (p + 2), (-1 : ℂ) ^ (i + j) * T (pr i (x ∘ sk (j - 1)) (y ∘ sk (j - 1))) =
      -∑ i ∈ range p, ∑ k ∈ Ico (i + 1) (p + 1), f k i := by
    rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Ico (i + 2) (p + 2) = Ico (i + 1 + 1) (p + 1 + 1) by rfl, ← Finset.sum_Ico_add', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hf, Nat.add_sub_cancel]
    rw [show i + (k + 1) = (k + i) + 1 by ring, pow_succ]; ring
  have A3 : ∑ k ∈ range (p + 1), ∑ i ∈ range p, (-1 : ℂ) ^ (k + i) * T (pr i (x ∘ sk k) (y ∘ sk k)) =
      ∑ i ∈ range p, ∑ k ∈ range (i + 1), f k i + ∑ i ∈ range p, ∑ k ∈ Ico (i + 1) (p + 1), f k i := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ p + 1 by have := Finset.mem_range.1 hi; omega)]
  rw [A1, A2, A3]; ring
