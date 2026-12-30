import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.HeckeSumIntegral
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials
section
open NumberField IsDedekindDomain Finset Polynomial
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer

theorem esymm_smul {N : ℕ} (κ : ℂ) (α : Fin N → ℂ) (j : ℕ) :
    (univ.val.map fun i => κ * α i).esymm j = κ ^ j * ∑ S ∈ powersetCard j univ, ∏ i ∈ S, α i := by
  rw [Finset.esymm_map_val, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 hS).2]

theorem hpoly_eq (N q : ℕ) (α : Fin N → ℂ) (c t : ℕ → ℂ)
    (hc : ∀ j ≤ N, (q : ℂ) ^ (j * (j - 1) / 2) * c j = ((q : ℂ) ^ ((N - 1) / 2)) ^ j)
    (ht : ∀ j ≤ N, t j = c j * ∑ S ∈ powersetCard j univ, ∏ i ∈ S, α i) :
    hpoly N q t = (univ.val.map fun i => X - C ((q : ℂ) ^ ((N - 1) / 2) * α i)).prod := by
  rw [show (univ.val.map fun i => X - C ((q : ℂ) ^ ((N - 1) / 2) * α i)) =
      (univ.val.map fun i => (q : ℂ) ^ ((N - 1) / 2) * α i).map fun r => X - C r by
    rw [Multiset.map_map]; rfl, Multiset.prod_X_sub_X_eq_sum_esymm]
  simp only [Multiset.card_map, card_val, card_univ, Fintype.card_fin, hpoly]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [esymm_smul, ht j hj, ← mul_assoc, mul_assoc _ _ (c j), hc j hj, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Sph
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem sum_Ico_two (a j : ℕ) : (∑ x ∈ Ico a (a + j), (x : ℝ)) * 2 = j * (2 * a + j - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega), add_mul, ih]; push_cast; ring

theorem sum_lastIndices_mul_two {N j : ℕ} (hj : j ≤ N) : (∑ i ∈ Lj N j, ((i : ℕ) : ℝ)) * 2 = j * (2 * N - j - 1) := by
  have e : (Lj N j).map Fin.valEmbedding = Ico (N - j) (N - j + j) := by
    ext x; simp only [Lj, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    exact ⟨by rintro ⟨a, h, rfl⟩; exact ⟨h, by omega⟩, fun h => ⟨⟨x, by omega⟩, h.1, rfl⟩⟩
  have := sum_Ico_two (N - j) j
  rw [← e, sum_map] at this
  simp only [Fin.valEmbedding_apply] at this
  rw [this, Nat.cast_sub hj]; ring

theorem pow_mul_modulusChar_lastIndices {N j : ℕ} (hN : Odd N) (hj : j ≤ N) :
    (qv v : ℂ) ^ (j * (j - 1) / 2) * (δnh v (ind (Lj N j)) : ℂ) = ((qv v : ℂ) ^ ((N - 1) / 2)) ^ j := by
  obtain ⟨m, rfl⟩ := hN
  have h2 : (((j * (j - 1) / 2 : ℕ)) : ℝ) = j * (j - 1) / 2 := by
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self j
    rw [hk, show k + k = 2 * k by ring, Nat.mul_div_cancel_left _ two_pos]
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp at hk ⊢; omega
    · have : ((j * (j - 1) : ℕ) : ℝ) = 2 * k := by rw [hk]; push_cast; ring
      rw [Nat.cast_mul, Nat.cast_sub h] at this; push_cast at this; linarith
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm]
  have q0 := residueCard_pos₃ v
  have key : qv v ^ (j * (j - 1) / 2) * δnh v (ind (Lj (2 * m + 1) j)) = (qv v ^ m) ^ j := by
    rw [δnh, ← Real.rpow_sum_of_pos q0, ← Real.rpow_natCast, h2, ← pow_mul, ← Real.rpow_natCast,
      ← Real.rpow_add q0]
    congr 1
    have s := sum_lastIndices_mul_two (N := 2 * m + 1) hj
    have : ∑ i : Fin (2 * m + 1), -(((((2 * m + 1 : ℕ) : ℝ)) - 1) / 2 - ((i : ℕ) : ℝ)) *
        ((ind (Lj (2 * m + 1) j) i : ℤ) : ℝ) = ∑ i ∈ Lj (2 * m + 1) j, (((i : ℕ) : ℝ) - m) := by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ Lj (2 * m + 1) j), filter_mem_eq_inter, univ_inter]
      rw [sum_eq_zero (s := filter _ _) fun i hi => by simp [ind, (mem_filter.1 hi).2], add_zero]
      refine sum_congr rfl fun i hi => ?_
      simp only [ind, hi, if_true]; push_cast; ring
    rw [this, sum_sub_distrib, sum_const, card_Lj hj, nsmul_eq_mul]
    push_cast at s ⊢
    linear_combination (1 / 2 : ℝ) * s
  have := congrArg (fun x : ℝ => (x : ℂ)) key
  push_cast at this
  exact this

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
