import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms

open Polynomial

noncomputable section
namespace GeneralLinearForms.GodementJacquet.MonicProductDivisibility
open GeneralLinearForms.GodementJacquet

abbrev P (s : Multiset ℂ) : ℂ[X] := (s.map fun r => X + C r).prod

theorem P_monic (s : Multiset ℂ) : (P s).Monic :=
  monic_multiset_prod_of_monic _ _ (fun r _ => monic_X_add_C r)

theorem P_eq (s : Multiset ℂ) : P s = ((s.map fun r => -r).map fun a => X - C a).prod := by
  unfold P; rw [Multiset.map_map]; congr 2; funext r; simp [sub_eq_add_neg]

theorem P_natDegree (s : Multiset ℂ) : (P s).natDegree = Multiset.card s := by
  rw [P_eq, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]

theorem P_roots (s : Multiset ℂ) : (P s).roots = s.map (fun r => -r) := by
  rw [P_eq, roots_multiset_prod_X_sub_C]

theorem P_coeff (s : Multiset ℂ) (u : ℕ) :
    (P s).coeff u = if u ≤ Multiset.card s then s.esymm (Multiset.card s - u) else 0 := by
  split_ifs with h
  · exact Multiset.prod_X_add_C_coeff s h
  · exact coeff_eq_zero_of_natDegree_lt (by rw [P_natDegree]; omega)

def ReversedCoefficientPolynomial (l : ℕ) (x : ℕ → ℂ) : ℂ[X] := ∑ r ∈ Finset.range (l + 1), C (x r) * X ^ (l - r)

theorem Q_coeff (l : ℕ) (x : ℕ → ℂ) (w : ℕ) : (ReversedCoefficientPolynomial l x).coeff w = if w ≤ l then x (l - w) else 0 := by
  unfold ReversedCoefficientPolynomial
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (l - w)]
    · rw [if_pos (by omega)]
    · intro r hr hne; rw [if_neg]; intro e; apply hne; have := Finset.mem_range.mp hr; omega
    · intro h'; exact absurd (Finset.mem_range.mpr (by omega)) h'
  · refine Finset.sum_eq_zero fun r hr => ?_
    rw [if_neg]; intro e; have := Finset.mem_range.mp hr; omega

theorem key (i l : ℕ) (a b : Multiset ℂ) (x : ℕ → ℂ) (ha : Multiset.card a = i + l) (hb : Multiset.card b = i)
    (h : ∀ j ≤ i + l, ∑ p ∈ ad i l j, b.esymm p.1 * x p.2 = a.esymm j * x 0) :
    P b * ReversedCoefficientPolynomial l x = C (x 0) * P a := by
  ext n
  rw [coeff_mul, coeff_C_mul, P_coeff a n, ha]
  by_cases hn : n ≤ i + l
  · rw [if_pos hn, mul_comm, ← h (i + l - n) (by omega)]
    simp_rw [P_coeff b, Q_coeff, hb, ite_zero_mul_ite_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p => (i - p.1, l - p.2)) (fun p => (i - p.1, l - p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [ad, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro p hp
      simp only [ad, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      ext <;> simp <;> omega
    · intro p hp
      simp only [ad, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      ext <;> simp <;> omega
    · intro p _; rfl
  · rw [if_neg hn, mul_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [P_coeff, Q_coeff]
    split_ifs <;> first | omega | simp

theorem main : St_dvd := by
  intro i l a b x ha hb h
  have hk := key i l a b x ha hb h
  constructor
  · intro hx
    have hdvd : P b ∣ P a := ⟨C (x 0)⁻¹ * ReversedCoefficientPolynomial l x, by
      rw [mul_left_comm, hk, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hx, C_1, one_mul]⟩
    have hle := roots.le_of_dvd (P_monic a).ne_zero hdvd
    rw [P_roots, P_roots] at hle
    exact (Multiset.map_le_map_iff neg_injective).mp hle
  · intro hba r hr
    have hsplit : P a = P b * P (a - b) := by
      conv_lhs => rw [← add_tsub_cancel_of_le hba]
      unfold P; rw [Multiset.map_add, Multiset.prod_add]
    rw [hsplit, mul_left_comm] at hk
    have hQ := mul_left_cancel₀ (P_monic b).ne_zero hk
    have hc := congrArg (fun p => p.coeff (l - r)) hQ
    simp only [Q_coeff, coeff_C_mul, P_coeff] at hc
    have hcard : Multiset.card (a - b) = l := by rw [Multiset.card_sub hba, ha, hb]; omega
    rw [if_pos (by omega), hcard, if_pos (by omega), show l - (l - r) = r by omega] at hc
    rw [hc, mul_comm]

end GeneralLinearForms.GodementJacquet.MonicProductDivisibility
