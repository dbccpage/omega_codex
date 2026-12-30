import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.ActionOnRoot
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem fin_eq_of_eq_add_mul (n : ℕ) (i j : Fin n) (t : ℤ) (h : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) + (n : ℤ) * t) :
    i = j := by
  have hi := i.isLt
  have hj := j.isLt
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have : (n : ℤ) * t ≤ -(n : ℤ) := by nlinarith
    have : (0 : ℤ) ≤ (i : ℕ) := by positivity
    have : ((j : ℕ) : ℤ) < n := by exact_mod_cast hj
    linarith
  · subst ht; apply Fin.ext; simpa using h
  · have : (n : ℤ) ≤ (n : ℤ) * t := by nlinarith
    have : (0 : ℤ) ≤ (j : ℕ) := by positivity
    have : ((i : ℕ) : ℤ) < n := by exact_mod_cast hi
    linarith

theorem T3a_c1 (hG1 : G1) (ν M : ℕ) (hν : 1 ≤ ν) (hνM : ν ≤ M) (σ : Au l) (hσ : Iso σ)
    (hc : ‖chi σ - 1‖ ≤ ((l : ℝ) ^ ν)⁻¹) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1))) :
    ∀ a ∈ PadicCyclotomicLayer l M, ‖σ a - a‖ ≤ ‖z - 1‖ ^ (l * (l ^ ν - 1)) * ‖a‖ := by
  intro a ha
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hM1 : 1 ≤ M := le_trans hν hνM
  have hy : IsPrimitiveRoot (z ^ l) (l ^ ((M - 1) + 1)) := by
    have := hz.pow_of_dvd hl0 (dvd_pow_self l (by omega : M + 1 ≠ 0))
    rwa [show l ^ (M + 1) / l = l ^ (M - 1 + 1) by
      rw [show M + 1 = (M - 1 + 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hl0)]] at this
  have hFM : PadicCyclotomicLayer l M = PadicCyclotomicLayer l ((M - 1) + 1) := by congr 1; omega
  rw [hFM] at ha
  set π := z ^ l - 1 with hπ
  have hπmem : π ∈ PadicCyclotomicLayer l ((M - 1) + 1) :=
    sub_mem (T3a_root _ _ hy.pow_eq_one) (one_mem _)
  obtain ⟨c, hac, hcb⟩ := T3a_bas hG1 (M - 1) (z ^ l) hy (ι := Fin (l ^ (M - 1) * (l - 1)))
    (Fintype.card_fin _) (fun j => π ^ (j : ℕ)) (fun j => ((j : ℕ) : ℤ))
    (fun j => pow_mem hπmem _) (fun j => by rw [norm_pow, zpow_natCast])
    (fun i j t h => fin_eq_of_eq_add_mul _ i j t h) a ha
  have hπn : ‖π‖ = ‖z - 1‖ ^ l := by
    have := T3a_Ppow hG1 M 1 hM1 z hz; rwa [pow_one] at this
  have hσπ : ‖σ π‖ = ‖π‖ := hσ π
  have hmv : ‖σ π - π‖ ≤ ‖z - 1‖ ^ l ^ (ν + 1) := by
    have := norm_map_pow_sub_pow_le hG1 ν M hν hνM σ hc z hz
    rw [hπ, map_sub, map_one]; convert this using 2; ring
  have hsa : σ a - a = ∑ j : Fin (l ^ (M - 1) * (l - 1)),
      algebraMap ℚ_[l] ℂ_[l] (c j) * ((σ π) ^ (j : ℕ) - π ^ (j : ℕ)) := by
    conv_lhs => rw [hac]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, G0_A_fixQ σ hσ, mul_sub]
  rw [hsa]
  have hP0 : 0 ≤ ‖z - 1‖ := norm_nonneg _
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro j _
  have hb := hcb j
  rw [norm_mul]
  rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | hpos
  · rw [h0, pow_zero, pow_zero, sub_self, norm_zero, mul_zero]; positivity
  obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
  rw [hk] at hb ⊢
  have hg := T3a_geom (σ π) π ‖π‖ hσπ rfl k
  rw [norm_mul, norm_pow] at hb
  have hexp : l * (l ^ ν - 1) + l * (k + 1) = l ^ (ν + 1) + l * k := by
    obtain ⟨B, hB⟩ : ∃ B, l ^ ν = B + 1 := ⟨l ^ ν - 1, by have := Nat.one_le_pow ν l (by omega); omega⟩
    rw [pow_succ, hB, Nat.add_sub_cancel]; ring
  have hcn := norm_nonneg (algebraMap ℚ_[l] ℂ_[l] (c j))
  calc ‖algebraMap ℚ_[l] ℂ_[l] (c j)‖ * ‖σ π ^ (k + 1) - π ^ (k + 1)‖
      ≤ ‖algebraMap ℚ_[l] ℂ_[l] (c j)‖ * (‖z - 1‖ ^ l ^ (ν + 1) * ‖π‖ ^ k) :=
        mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_right hmv (by positivity))) hcn
    _ = ‖z - 1‖ ^ (l * (l ^ ν - 1)) * (‖algebraMap ℚ_[l] ℂ_[l] (c j)‖ * ‖π‖ ^ (k + 1)) := by
        rw [hπn, ← pow_mul, ← pow_mul]
        have : ‖z - 1‖ ^ (l * (l ^ ν - 1)) * ‖z - 1‖ ^ (l * (k + 1)) =
            ‖z - 1‖ ^ l ^ (ν + 1) * ‖z - 1‖ ^ (l * k) := by rw [← pow_add, ← pow_add, hexp]
        linear_combination ‖algebraMap ℚ_[l] ℂ_[l] (c j)‖ * this.symm
    _ ≤ ‖z - 1‖ ^ (l * (l ^ ν - 1)) * ‖a‖ := mul_le_mul_of_nonneg_left hb (by positivity)

end PadicSections.G.SectionDatumSenTheory
