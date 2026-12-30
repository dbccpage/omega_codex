import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.TamagawaSum
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.JacobiTrudi

open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacobiTrudiLemmas
open GeneralLinearForms.SphericalZetaIntegral GeneralLinearForms.EigenvectorFromZeros

theorem esymm0 (b : Multiset ℂ) : b.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem hZ_eq_zero_of_neg (b : Multiset ℂ) {t : ℤ} (h : t < 0) : hZ b t = 0 := by
  rw [hZ, if_neg (not_le.2 h)]

theorem hZ_natCast_eq_hs_esymm (b : Multiset ℂ) (j : ℕ) : hZ b (j : ℤ) = hs (fun i => b.esymm i) b.card j := by
  rw [hZ, if_pos (Int.natCast_nonneg j), Int.toNat_natCast]

theorem hZ_zero_eq_one (b : Multiset ℂ) : hZ b 0 = 1 := by
  have := hZ_natCast_eq_hs_esymm b 0
  rw [hs] at this
  simpa using this

theorem sum_swap (m j : ℕ) (F : ℕ → ℂ) :
    ∑ i ∈ Finset.range m, (if i < j then F i else 0) = ∑ i ∈ Finset.range j, (if i < m then F i else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext i
  simp [and_comm]

theorem sum_neg_one_pow_mul_esymm_mul_hZ_eq_zero (b : Multiset ℂ) {n : ℤ} (hn : 0 < n) :
    ∑ i ∈ Finset.range (b.card + 1), (-1) ^ i * b.esymm i * hZ b (n - (i : ℤ)) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = ((j + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by push_cast; omega⟩
  rw [Finset.sum_range_succ']
  have h0 : (-1 : ℂ) ^ 0 * b.esymm 0 * hZ b (((j + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) =
      ∑ i ∈ Finset.range (j + 1), if i < b.card then (-1) ^ i * b.esymm (i + 1) * hs (fun i => b.esymm i) b.card (j - i) else 0 := by
    rw [Nat.cast_zero, sub_zero, hZ_natCast_eq_hs_esymm, hs, Finset.sum_range, esymm0]
    simp
  rw [h0, ← sum_swap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i < j + 1
  · rw [if_pos hi]
    have : (((j + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) = ((j - i : ℕ) : ℤ) := by omega
    rw [this, hZ_natCast_eq_hs_esymm]
    ring
  · rw [if_neg hi, hZ_eq_zero_of_neg b (by push_cast; omega)]
    simp

end GeneralLinearForms.Proofs₂.JacobiTrudiLemmas
