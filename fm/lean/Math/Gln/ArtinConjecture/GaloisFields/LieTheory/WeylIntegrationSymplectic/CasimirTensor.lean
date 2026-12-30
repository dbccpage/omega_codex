import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments
open ArtinGalois.AW

variable {n : ℕ}

abbrev OddComplexMatrix (n : ℕ) := Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ

def ProjectionOffZeroEntry (n : ℕ) (i j : Fin (2 * n + 1)) : ℂ := if i = j ∧ i.val ≠ 0 then 1 else 0

lemma symplecticFormMatrix_apply (i j : Fin (2 * n + 1)) :
    DegenerateAlternatingMatrix n i j = if i.val + j.val = 2 * n + 1 then (if i < j then 1 else -1) else 0 := rfl

lemma Jm_apply_zero_left (j : Fin (2 * n + 1)) : DegenerateAlternatingMatrix n 0 j = 0 := by
  rw [symplecticFormMatrix_apply, if_neg]; have := j.isLt; simp only [Fin.val_zero]; omega

lemma Jm_apply_zero_right (i : Fin (2 * n + 1)) : DegenerateAlternatingMatrix n i 0 = 0 := by
  rw [symplecticFormMatrix_apply, if_neg]; have := i.isLt; simp only [Fin.val_zero]; omega

lemma Jm_apply_swap_eq_neg (i j : Fin (2 * n + 1)) : DegenerateAlternatingMatrix n j i = -DegenerateAlternatingMatrix n i j := by
  simp only [symplecticFormMatrix_apply, Fin.lt_def]
  split_ifs <;> first | omega | norm_num

lemma J_sq (i k : Fin (2 * n + 1)) : ∑ j, DegenerateAlternatingMatrix n i j * DegenerateAlternatingMatrix n j k = -ProjectionOffZeroEntry n i k := by
  by_cases hi : i.val = 0
  · have : i = 0 := Fin.ext hi
    subst this; simp [Jm_apply_zero_left, ProjectionOffZeroEntry]
  · have hlt := i.isLt
    rw [Finset.sum_eq_single ⟨2 * n + 1 - i.val, by omega⟩]
    · simp only [symplecticFormMatrix_apply, ProjectionOffZeroEntry, Fin.lt_def, Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · intro j _ hj; rw [symplecticFormMatrix_apply, if_neg, zero_mul]; intro h; apply hj; ext; simp only; omega
    · simp

lemma projectionOffZeroEntry_apply (i j : Fin (2 * n + 1)) : ProjectionOffZeroEntry n i j = if i = j ∧ i.val ≠ 0 then 1 else 0 := rfl

lemma Pm_apply_comm (i j : Fin (2 * n + 1)) : ProjectionOffZeroEntry n j i = ProjectionOffZeroEntry n i j := by
  simp only [projectionOffZeroEntry_apply]; by_cases h : i = j
  · subst h; rfl
  · rw [if_neg (fun h' => h h'.1.symm), if_neg (fun h' => h h'.1)]

lemma sum_P_left (i : Fin (2 * n + 1)) (f : Fin (2 * n + 1) → ℂ) :
    ∑ p, ProjectionOffZeroEntry n i p * f p = if i.val = 0 then 0 else f i := by
  rw [Finset.sum_eq_single i]
  · simp only [projectionOffZeroEntry_apply, true_and]; split_ifs <;> simp_all
  · intro b _ hb; simp only [projectionOffZeroEntry_apply]; rw [if_neg (fun h => hb h.1.symm), zero_mul]
  · simp

lemma sum_P_right (l : Fin (2 * n + 1)) (f : Fin (2 * n + 1) → ℂ) :
    ∑ p, f p * ProjectionOffZeroEntry n p l = if l.val = 0 then 0 else f l := by
  rw [← sum_P_left l f]; exact Finset.sum_congr rfl (fun p _ => by rw [mul_comm, Pm_apply_comm])

lemma P_sq (i l : Fin (2 * n + 1)) : ∑ p, ProjectionOffZeroEntry n i p * ProjectionOffZeroEntry n p l = ProjectionOffZeroEntry n i l := by
  rw [sum_P_left]; by_cases h : i.val = 0
  · rw [if_pos h, projectionOffZeroEntry_apply, if_neg (fun h' => h'.2 h)]
  · rw [if_neg h]

def pe (n : ℕ) (p q i j : Fin (2 * n + 1)) : ℂ := (ProjectionOffZeroEntry n i p * ProjectionOffZeroEntry n q j + DegenerateAlternatingMatrix n i q * DegenerateAlternatingMatrix n p j) / 2

abbrev SymplecticCasimirIndex (n : ℕ) := Fin (2 * n + 1) × Fin (2 * n + 1) × Bool

def SymplecticCasimirGenerator (a : SymplecticCasimirIndex n) : OddComplexMatrix n := of fun i j =>
  if a.2.2 then (pe n a.1 a.2.1 i j - pe n a.2.1 a.1 i j) / 2
  else Complex.I * (pe n a.1 a.2.1 i j + pe n a.2.1 a.1 i j) / 2

lemma sum_symplecticBasis_mul (i j k l : Fin (2 * n + 1)) :
    ∑ p, ∑ q, pe n p q i j * pe n q p k l = (ProjectionOffZeroEntry n i l * ProjectionOffZeroEntry n k j + DegenerateAlternatingMatrix n i k * DegenerateAlternatingMatrix n l j) / 2 := by
  have e : ∀ p q, pe n p q i j * pe n q p k l = ((ProjectionOffZeroEntry n i p * ProjectionOffZeroEntry n p l) * (ProjectionOffZeroEntry n k q * ProjectionOffZeroEntry n q j) +
      (ProjectionOffZeroEntry n i p * DegenerateAlternatingMatrix n k p) * (ProjectionOffZeroEntry n q j * DegenerateAlternatingMatrix n q l) + (DegenerateAlternatingMatrix n p j * ProjectionOffZeroEntry n p l) * (DegenerateAlternatingMatrix n i q * ProjectionOffZeroEntry n k q) +
      (DegenerateAlternatingMatrix n k p * DegenerateAlternatingMatrix n p j) * (DegenerateAlternatingMatrix n i q * DegenerateAlternatingMatrix n q l)) / 4 := by
    intro p q; simp only [pe]; ring
  simp_rw [e, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, P_sq, J_sq]
  have h1 : ∑ p, ProjectionOffZeroEntry n i p * DegenerateAlternatingMatrix n k p = DegenerateAlternatingMatrix n k i := by
    rw [sum_P_left]; split_ifs with h
    · rw [show i = 0 from Fin.ext h, Jm_apply_zero_right]
    · rfl
  have h2 : ∑ q, ProjectionOffZeroEntry n q j * DegenerateAlternatingMatrix n q l = DegenerateAlternatingMatrix n j l := by
    rw [Finset.sum_congr rfl (fun q _ => by rw [Pm_apply_comm j q]), sum_P_left]; split_ifs with h
    · rw [show j = 0 from Fin.ext h, Jm_apply_zero_left]
    · rfl
  have h3 : ∑ p, DegenerateAlternatingMatrix n p j * ProjectionOffZeroEntry n p l = DegenerateAlternatingMatrix n l j := by
    rw [sum_P_right]; split_ifs with h
    · rw [show l = 0 from Fin.ext h, Jm_apply_zero_left]
    · rfl
  have h4 : ∑ q, DegenerateAlternatingMatrix n i q * ProjectionOffZeroEntry n k q = DegenerateAlternatingMatrix n i k := by
    rw [Finset.sum_congr rfl (fun q _ => by rw [Pm_apply_comm q k]), sum_P_right]; split_ifs with h
    · rw [show k = 0 from Fin.ext h, Jm_apply_zero_right]
    · rfl
  rw [h1, h2, h3, h4, Jm_apply_swap_eq_neg i k, Jm_apply_swap_eq_neg l j]
  ring

theorem casimir (i j k l : Fin (2 * n + 1)) :
    ∑ a : SymplecticCasimirIndex n, SymplecticCasimirGenerator a i j * SymplecticCasimirGenerator a k l = -((ProjectionOffZeroEntry n i l * ProjectionOffZeroEntry n j k + DegenerateAlternatingMatrix n i k * DegenerateAlternatingMatrix n l j) / 2) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have e : ∀ p q, SymplecticCasimirGenerator (p, q, true) i j * SymplecticCasimirGenerator (p, q, true) k l + SymplecticCasimirGenerator (p, q, false) i j * SymplecticCasimirGenerator (p, q, false) k l =
      -(pe n p q i j * pe n q p k l + pe n q p i j * pe n p q k l) / 2 := by
    intro p q; simp only [SymplecticCasimirGenerator, of_apply, if_true]
    simp only [Bool.false_eq_true, if_false]
    ring_nf; rw [Complex.I_sq]; ring
  simp_rw [e, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q => pe n q p i j * pe n p q k l), sum_symplecticBasis_mul, Pm_apply_comm k j]
  ring

lemma pe_swap_swap (p q i j : Fin (2 * n + 1)) : pe n q p j i = pe n p q i j := by
  simp only [pe]; rw [Pm_apply_comm j q, Pm_apply_comm p i, Jm_apply_swap_eq_neg p j, Jm_apply_swap_eq_neg i q]; ring

lemma conj_projectionOffZeroEntry (i j : Fin (2 * n + 1)) : (starRingEnd ℂ) (ProjectionOffZeroEntry n i j) = ProjectionOffZeroEntry n i j := by
  simp only [projectionOffZeroEntry_apply]; split_ifs <;> simp

lemma conj_Jm_apply (i j : Fin (2 * n + 1)) : (starRingEnd ℂ) (DegenerateAlternatingMatrix n i j) = DegenerateAlternatingMatrix n i j := by
  simp only [symplecticFormMatrix_apply]; split_ifs <;> simp

lemma conj_pe_apply (p q i j : Fin (2 * n + 1)) : (starRingEnd ℂ) (pe n p q i j) = pe n p q i j := by
  simp only [pe, map_div₀, map_add, map_mul, conj_projectionOffZeroEntry, conj_Jm_apply, map_ofNat]

lemma symplecticBasis_apply_zero (p q i : Fin (2 * n + 1)) : pe n p q i 0 = 0 := by
  simp only [pe, Jm_apply_zero_right, projectionOffZeroEntry_apply]; simp

lemma sum_P_J (q j : Fin (2 * n + 1)) : ∑ k, ProjectionOffZeroEntry n q k * DegenerateAlternatingMatrix n k j = DegenerateAlternatingMatrix n q j := by
  rw [sum_P_left]; split_ifs with h
  · rw [show q = 0 from Fin.ext h, Jm_apply_zero_left]
  · rfl

lemma sum_J_P (i q : Fin (2 * n + 1)) : ∑ k, DegenerateAlternatingMatrix n i k * ProjectionOffZeroEntry n k q = DegenerateAlternatingMatrix n i q := by
  rw [sum_P_right]; split_ifs with h
  · rw [show q = 0 from Fin.ext h, Jm_apply_zero_right]
  · rfl

lemma sum_pe_mul_Jm_eq_neg_sum (p q i j : Fin (2 * n + 1)) :
    ∑ k, pe n p q i k * DegenerateAlternatingMatrix n k j = -∑ k, DegenerateAlternatingMatrix n i k * pe n q p k j := by
  have e1 : ∀ k, pe n p q i k * DegenerateAlternatingMatrix n k j = (ProjectionOffZeroEntry n i p * (ProjectionOffZeroEntry n q k * DegenerateAlternatingMatrix n k j) + DegenerateAlternatingMatrix n i q * (DegenerateAlternatingMatrix n p k * DegenerateAlternatingMatrix n k j)) / 2 := by
    intro k; simp only [pe]; ring
  have e2 : ∀ k, DegenerateAlternatingMatrix n i k * pe n q p k j = ((DegenerateAlternatingMatrix n i k * ProjectionOffZeroEntry n k q) * ProjectionOffZeroEntry n p j + (DegenerateAlternatingMatrix n i k * DegenerateAlternatingMatrix n k p) * DegenerateAlternatingMatrix n q j) / 2 := by
    intro k; simp only [pe]; ring
  simp only [e1, e2, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_P_J, sum_J_P, J_sq]
  ring

lemma conj_casimirBasis_apply (a : SymplecticCasimirIndex n) (i j : Fin (2 * n + 1)) : (starRingEnd ℂ) (SymplecticCasimirGenerator a j i) = -SymplecticCasimirGenerator a i j := by
  obtain ⟨p, q, b⟩ := a
  cases b <;> simp only [SymplecticCasimirGenerator, of_apply, Bool.false_eq_true, if_false, if_true, map_div₀, map_sub, map_add, map_mul,
    conj_pe_apply, Complex.conj_I, map_ofNat, pe_swap_swap] <;> ring

lemma casimirBasis_symplectic (a : SymplecticCasimirIndex n) (i j : Fin (2 * n + 1)) :
    ∑ k, DegenerateAlternatingMatrix n i k * -SymplecticCasimirGenerator a k j = ∑ k, SymplecticCasimirGenerator a k i * DegenerateAlternatingMatrix n k j := by
  obtain ⟨p, q, b⟩ := a
  have hs : ∀ k, pe n p q k i = pe n q p i k := fun k => (pe_swap_swap q p i k)
  have hs' : ∀ k, pe n q p k i = pe n p q i k := fun k => (pe_swap_swap p q i k)
  cases b
  · simp only [SymplecticCasimirGenerator, of_apply, Bool.false_eq_true, if_false, hs, hs']
    have h1 := sum_pe_mul_Jm_eq_neg_sum p q i j; have h2 := sum_pe_mul_Jm_eq_neg_sum q p i j
    have e1 : ∑ k, DegenerateAlternatingMatrix n i k * -(Complex.I * (pe n p q k j + pe n q p k j) / 2) =
        -(Complex.I / 2) * (∑ k, DegenerateAlternatingMatrix n i k * pe n p q k j + ∑ k, DegenerateAlternatingMatrix n i k * pe n q p k j) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, Complex.I * (pe n q p i k + pe n p q i k) / 2 * DegenerateAlternatingMatrix n k j =
        (Complex.I / 2) * (∑ k, pe n q p i k * DegenerateAlternatingMatrix n k j + ∑ k, pe n p q i k * DegenerateAlternatingMatrix n k j) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, h1, h2]; ring
  · simp only [SymplecticCasimirGenerator, of_apply, if_true, hs, hs']
    have h1 := sum_pe_mul_Jm_eq_neg_sum p q i j; have h2 := sum_pe_mul_Jm_eq_neg_sum q p i j
    have e1 : ∑ k, DegenerateAlternatingMatrix n i k * -((pe n p q k j - pe n q p k j) / 2) =
        -(1 / 2) * (∑ k, DegenerateAlternatingMatrix n i k * pe n p q k j - ∑ k, DegenerateAlternatingMatrix n i k * pe n q p k j) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, (pe n q p i k - pe n p q i k) / 2 * DegenerateAlternatingMatrix n k j =
        (1 / 2) * (∑ k, pe n q p i k * DegenerateAlternatingMatrix n k j - ∑ k, pe n p q i k * DegenerateAlternatingMatrix n k j) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, h1, h2]; ring

lemma casimirBasis_apply_zero (a : SymplecticCasimirIndex n) (i : Fin (2 * n + 1)) : SymplecticCasimirGenerator a i 0 = 0 := by
  obtain ⟨p, q, b⟩ := a
  cases b <;> simp [SymplecticCasimirGenerator, symplecticBasis_apply_zero]

end ArtinGaloisProofs.SymplecticWeylMoments
