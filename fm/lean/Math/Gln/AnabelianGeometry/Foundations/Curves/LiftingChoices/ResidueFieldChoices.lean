import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.DistinctFibres
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V
open Classical

theorem residueField_lifting_choices : ResidueFieldLiftingChoices := by
  intro k Fb _ _ _ _ hK γ hγ l hl2 hl0 gb Db hgb hDb
  obtain ⟨-, hunif, hdiv, -, -, hall, -⟩ := CBaseT_base k Fb hK
  have hfd := finiteDimensional_lSp_of_isGenus hγ
  obtain ⟨m, hm1, hm2⟩ := exists_large_not_ringChar_dvd k γ
  obtain ⟨W, hWi, hWl⟩ := exists_injective_finrank_lSp_sum_single_eq_one hK hγ γ le_rfl
  obtain ⟨W', hW'i, hd⟩ := exists_injective_places_ne hK W m
  obtain ⟨tb, htb, hnW', hnW⟩ := exists_simplePoleFunction hK hγ W m hm1 W'
  obtain ⟨ta, htai, htau⟩ := exists_injective_isUnif_sub_const hK hγ W hWi m hm1 W' hd htb hnW
  obtain ⟨Zt, hZd, hZ0, hZW⟩ := exists_effective_divisorOfZeros_of_simplePoles hK (by omega) W' htb hnW'
  set G : HDiv k Fb := ∑ j, Finsupp.single (W' j) (1 : ℤ) with hG
  set SW : HDiv k Fb := ∑ i, Finsupp.single (W i) (1 : ℤ) with hSW
  have hdG : HDiv.deg G = m := hDiv_deg_sum_single_one_eq_card hall W'
  have hdSW : HDiv.deg SW = γ := hDiv_deg_sum_single_one_eq_card hall W
  have hdDb : HDiv.deg Db = 0 := PadicSections.K.deg_principal_eq_zero k Fb hK Db ⟨gb, hgb, hDb⟩
  set N : ℕ := 2 * γ + l * γ with hN
  have hNm : N ≤ N * m := Nat.le_mul_of_pos_right N (by omega)
  have hlγ : 2 * γ ≤ l * γ := Nat.mul_le_mul_right γ hl2
  set D1 : HDiv k Fb := N • G - l • SW + Db with hD1
  have hdD1 : HDiv.deg D1 = (N * m : ℕ) - (l * γ : ℕ) := by
    rw [hD1, hDiv_deg_add, hDiv_deg_sub, hDiv_deg_nsmul,
      hDiv_deg_nsmul, hdG, hdSW, hdDb]
    push_cast; ring
  have hne : ∀ i, tb - algebraMap k Fb (ta i) ≠ 0 := fun i h => by
    have := Voc_unif_ne_zero (W i) (htau i)
    rw [h, map_zero] at this
    exact this rfl
  choose Yd hYd using fun i => hdiv _ (hne i)
  let S : Finset (HPlace k Fb) := Finset.univ.biUnion fun i => (Yd i).support
  obtain ⟨ψ, hψ0, Bb, hBd, hB0, hBS⟩ := exists_function_effective_divisor_avoiding_places hK hγ D1
    (by rw [hdD1]; push_cast; omega) S
  have exists_place_above₆ : ∀ i (V : HPlace k Fb), V.1.valuation (tb - algebraMap k Fb (ta i)) < 1 → Bb V = 0 := by
    intro i V hV
    obtain ⟨t, ht⟩ := hunif V
    have := pos_of_isDivOf_of_valuation_lt_one₂ ht (hYd i) hV
    exact hBS V (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finsupp.mem_support_iff.2 (ne_of_gt this)⟩)
  set D2 : HDiv k Fb := N • G - Bb with hD2
  have hdB : HDiv.deg Bb = HDiv.deg D1 := by
    have h0 : HDiv.deg (Bb - D1) = 0 := PadicSections.K.deg_principal_eq_zero k Fb hK _ ⟨ψ, hψ0, hBd⟩
    rw [hDiv_deg_sub] at h0; omega
  have hdD2 : HDiv.deg D2 = (l * γ : ℕ) := by
    rw [hD2, hDiv_deg_sub, hDiv_deg_nsmul, hdG, hdB, hdD1]
    push_cast; ring
  have hr2 := riemannRoch_finrank_LSp_of_isGenus hK hγ D2 (by rw [hdD2]; push_cast; omega)
  rw [hdD2] at hr2
  have hf0d : IsDivOf k Fb (gb * ψ) (l • SW - D2) := by
    have := isDivOf_mul_add₅ hDb hBd
    have e : Db + (Bb - D1) = l • SW - D2 := by rw [hD1, hD2]; abel
    rwa [e] at this
  have hf0m : gb * ψ ∈ LSp D2 := (mem_riemannRochSpace_iff_add_nonneg hunif hf0d).2 fun V => by
    have h0 : 0 ≤ SW V := sum_single_one_apply_nonneg W V
    have key : ∀ X Y : HDiv k Fb, 0 ≤ Y V → 0 ≤ X V + (Y - X) V := fun X Y h => by
      rw [Finsupp.sub_apply]; omega
    exact key D2 (l • SW) (by rw [Finsupp.smul_apply, nsmul_eq_mul]; positivity)
  have hrank : Module.finrank k (LSp D2) = (l * γ - γ) + 1 := by
    have : γ ≤ l * γ := by omega
    push_cast at hr2
    omega
  have := hfd D2
  obtain ⟨fb, hfbi, hfbm, hfb0⟩ := exists_linearIndependent_mem_head_eq (LSp D2) hrank hf0m (mul_ne_zero hgb hψ0)
  refine ⟨m, N, l * γ - γ, W', tb, Zt, W, ta, Bb, ψ, fb, ?_⟩
  refine ⟨by omega, hm1, hm2, by omega, hW'i, hZd, hZ0, hZW, htai, htau, hWl, hψ0, hBd, hB0,
    exists_place_above₆, hfbi, hfbm, hfb0 ▸ hf0d, by rw [hrank]⟩

end G
end PadicSections
