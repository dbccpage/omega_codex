import Mathlib

namespace PadicSections
namespace V

open Polynomial

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem sum_residues_partial_fractions {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → k)
    (hc : ∀ i ∈ s, ∀ j ∈ s, c i = c j → i = j) (m : ι → ℕ) (θ : F)
    (A : ι → Subring F) (R : ι → F →ₗ[k] k)
    (hinv : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → (θ - algebraMap k F (c j))⁻¹ ∈ A i)
    (hreg : ∀ i ∈ s, ∀ y ∈ A i, R i y = 0)
    (hpole : ∀ i ∈ s, ∀ l : ℕ, 1 ≤ l → l ≤ m i →
      R i ((θ - algebraMap k F (c i)) ^ l)⁻¹ = if l = 1 then 1 else 0)
    (hne : ∀ i ∈ s, θ - algebraMap k F (c i) ≠ 0)
    (β : k[X]) (hβ : β.degree < ((∑ i ∈ s, m i : ℕ) : WithBot ℕ)) :
    ∑ i ∈ s, R i (aeval θ β / aeval θ (∏ i ∈ s, (X - C (c i)) ^ m i)) =
      β.coeff (∑ i ∈ s, m i - 1) := by
  classical
  set g : ι → k[X] := fun i => X - C (c i) with hg_def
  set n := ∑ i ∈ s, m i with harderNarasimhan_def
  have hg : ∀ i ∈ s, (g i).Monic := fun i _ => monic_X_sub_C _
  have hgg : Set.Pairwise (s : Set ι) fun i j => IsCoprime (g i) (g j) := by
    intro i hi j hj hij
    refine isCoprime_X_sub_C_of_isUnit_sub ?_
    rw [isUnit_iff_ne_zero, sub_ne_zero]
    exact fun h => hij (hc i hi j hj h)
  obtain ⟨q, r, hr, hf⟩ := eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow β hg hgg m
  set a : (i : ι) → Fin (m i) → k := fun i j => (r i j).coeff 0 with ha_def
  have hra : ∀ i ∈ s, ∀ j, r i j = C (a i j) := by
    intro i hi j
    have h := hr i hi j
    rw [hg_def, degree_X_sub_C] at h
    exact eq_C_of_degree_le_zero (by simpa using Nat.WithBot.lt_one_iff_le_zero.mp h)
  obtain ⟨P, hP_def⟩ : ∃ P : (i : ι) → Fin (m i) → k[X],
      P = fun i (j : Fin (m i)) => g i ^ (j : ℕ) * ∏ l ∈ s.erase i, g l ^ m l := ⟨_, rfl⟩
  have hPmon : ∀ i j, (P i j).Monic := fun i j => by
    rw [hP_def]
    exact ((monic_X_sub_C _).pow _).mul (monic_prod_of_monic _ _ fun l _ => (monic_X_sub_C _).pow _)
  have hPdeg : ∀ i ∈ s, ∀ j : Fin (m i), (P i j).natDegree + m i = j + n := by
    intro i hi j
    rw [hP_def]
    dsimp only
    rw [(((monic_X_sub_C _).pow _)).natDegree_mul
      (monic_prod_of_monic _ _ fun l _ => (monic_X_sub_C _).pow _),
      natDegree_prod_of_monic _ _ fun l _ => (monic_X_sub_C _).pow _]
    simp only [hg_def, natDegree_pow, natDegree_X_sub_C, mul_one]
    rw [harderNarasimhan_def, ← Finset.add_sum_erase s m hi]
    ring
  obtain ⟨fb, hfb_def⟩ : ∃ fb, fb = ∏ i ∈ s, g i ^ m i := ⟨_, rfl⟩
  have hfbmon : fb.Monic := by
    rw [hfb_def]; exact monic_prod_of_monic _ _ fun l _ => (monic_X_sub_C _).pow _
  have hfbdeg : fb.natDegree = n := by
    rw [hfb_def, natDegree_prod_of_monic _ _ fun l _ => (monic_X_sub_C _).pow _]
    simp [hg_def, natDegree_pow]
    exact harderNarasimhan_def.symm
  obtain ⟨Ssum, hS_def⟩ : ∃ S, S = ∑ i ∈ s, ∑ j, C (a i j) * P i j := ⟨_, rfl⟩
  have hf' : β = q * fb + Ssum := by
    rw [hf, hfb_def, hS_def, add_right_inj]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    rw [hra i hi j, mul_assoc, hP_def]
  have hSc : ∀ N, n ≤ N → Ssum.coeff N = 0 := by
    intro N hN
    rw [hS_def, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    have := hPdeg i hi j
    have := j.2
    omega
  have hq : q = 0 := by
    by_contra hq0
    have h1 : β.coeff (q.natDegree + n) = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hβ (by exact_mod_cast Nat.le_add_left n _))
    have h2 : (q * fb).coeff (q.natDegree + n) = q.leadingCoeff := by
      rw [← hfbdeg, coeff_mul_degree_add_degree, hfbmon.leadingCoeff, mul_one]
    rw [hf', coeff_add, h2, hSc _ (Nat.le_add_left n _), add_zero] at h1
    exact hq0 (leadingCoeff_eq_zero.1 h1)
  rw [hq, zero_mul, zero_add] at hf'
  have hPc : ∀ i ∈ s, ∀ j : Fin (m i),
      (P i j).coeff (n - 1) = if (j : ℕ) + 1 = m i then 1 else 0 := by
    intro i hi j
    have hd := hPdeg i hi j
    have hj := j.2
    split_ifs with h
    · have : (P i j).natDegree = n - 1 := by omega
      rw [← this]; exact (hPmon i j).coeff_natDegree
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoef : β.coeff (n - 1) =
      ∑ i ∈ s, ∑ j : Fin (m i), a i j * (if (j : ℕ) + 1 = m i then 1 else 0) := by
    rw [hf', hS_def, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, hPc i hi j]
  have hEr : ∀ i ∈ s, aeval θ (∏ l ∈ s.erase i, g l ^ m l) ≠ 0 := by
    intro i hi
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun l hl => ?_
    rw [map_pow, hg_def]
    simp only [map_sub, aeval_X, aeval_C]
    exact pow_ne_zero _ (hne l (Finset.mem_of_mem_erase hl))
  have hquot : aeval θ β / aeval θ fb =
      ∑ i ∈ s, ∑ j : Fin (m i), a i j • ((θ - algebraMap k F (c i)) ^ (m i - j))⁻¹ := by
    rw [hf', hS_def, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfbi : fb = g i ^ m i * ∏ l ∈ s.erase i, g l ^ m l := by
      rw [hfb_def, Finset.mul_prod_erase s (fun l => g l ^ m l) hi]
    rw [map_mul, aeval_C, hfbi, hP_def, map_mul, map_mul, Algebra.smul_def]
    have hX := hne i hi
    have hE := hEr i hi
    have hgi : aeval θ (g i) = θ - algebraMap k F (c i) := by
      rw [hg_def]; simp only [map_sub, aeval_X, aeval_C]
    rw [map_pow, map_pow, hgi]
    generalize aeval θ (∏ l ∈ s.erase i, g l ^ m l) = E at hE ⊢
    generalize θ - algebraMap k F (c i) = Y at hX ⊢
    have hpow : Y ^ m i = Y ^ (m i - (j : ℕ)) * Y ^ (j : ℕ) := by
      rw [← _root_.pow_add]; congr 1; have := j.2; omega
    rw [hpow]
    field_simp
  have hres : ∀ l ∈ s, R l (aeval θ β / aeval θ fb) =
      ∑ j : Fin (m l), a l j * (if (j : ℕ) + 1 = m l then 1 else 0) := by
    intro l hl
    rw [hquot, map_sum, Finset.sum_eq_single l]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := j.2
      rw [map_smul, smul_eq_mul, hpole l hl (m l - j) (by omega) (by omega)]
      by_cases h : (j : ℕ) + 1 = m l
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    · intro i hi hil
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, hreg l hl _ (by rw [← inv_pow]; exact (A l).pow_mem (hinv l hl i hi hil) _),
        smul_zero]
    · intro h; exact (h hl).elim
  rw [← hfb_def, Finset.sum_congr rfl hres, hcoef]

end

end V
end PadicSections
