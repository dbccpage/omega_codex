import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RootsOfUnityNorms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.FourierExpansion

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
open Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {e : ℚ_[p] → ℂ_[p]}

theorem int_e_int (he : AbsoluteGrothendieck.SecondMomentDistributions.IsAddCharWithIntegerKernel p e) (m : ℤ) : e (m : ℚ_[p]) = 1 :=
  (he.2 _).2 (Padic.norm_int_le_one m)

theorem int_e_nat_div (he : AbsoluteGrothendieck.SecondMomentDistributions.IsAddCharWithIntegerKernel p e) (N c : ℕ) :
    e ((c : ℚ_[p]) / (p : ℚ_[p]) ^ N) = e (1 / (p : ℚ_[p]) ^ N) ^ c := by
  rw [← AbsoluteGrothendieck.SecondMomentDistributions.D.d_e_nat he, mul_one_div]

theorem int_e_int_div (he : AbsoluteGrothendieck.SecondMomentDistributions.IsAddCharWithIntegerKernel p e) (N : ℕ) (n : ℤ) :
    e ((n : ℚ_[p]) / (p : ℚ_[p]) ^ N) = e (1 / (p : ℚ_[p]) ^ N) ^ (n % ((p : ℤ) ^ N)).toNat := by
  have hp0 : ((p : ℚ_[p]) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hq0 : ((p : ℤ) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hnn : 0 ≤ n % ((p : ℤ) ^ N) := Int.emod_nonneg _ hq0
  have h1 : (((n % ((p : ℤ) ^ N)).toNat : ℕ) : ℚ_[p]) = ((n % ((p : ℤ) ^ N) : ℤ) : ℚ_[p]) := by
    rw [show (((n % ((p : ℤ) ^ N)).toNat : ℕ) : ℚ_[p]) =
      ((((n % ((p : ℤ) ^ N)).toNat : ℕ) : ℤ) : ℚ_[p]) by norm_cast, Int.toNat_of_nonneg hnn]
  have h2 : (n : ℚ_[p]) = ((n % ((p : ℤ) ^ N) : ℤ) : ℚ_[p]) +
      (p : ℚ_[p]) ^ N * ((n / ((p : ℤ) ^ N) : ℤ) : ℚ_[p]) := by
    have := congrArg (fun z : ℤ => (z : ℚ_[p])) (Int.emod_add_mul_ediv n ((p : ℤ) ^ N))
    push_cast at this ⊢
    exact this.symm
  rw [← int_e_nat_div he, h1, h2, add_div, mul_div_cancel_left₀ _ hp0, he.1, int_e_int he, mul_one]

theorem int_prim (he : AbsoluteGrothendieck.SecondMomentDistributions.IsAddCharWithIntegerKernel p e) (N : ℕ) :
    IsPrimitiveRoot (e (1 / (p : ℚ_[p]) ^ N)) (p ^ N) := by
  have hpos : (0 : ℝ) < ‖(p : ℚ_[p]) ^ N‖ :=
    norm_pos_iff.2 (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have key : ∀ l : ℕ, e (1 / (p : ℚ_[p]) ^ N) ^ l = 1 ↔ p ^ N ∣ l := by
    intro l
    rw [← int_e_nat_div he, he.2, norm_div, div_le_one hpos, Padic.norm_p_pow,
      show ((l : ℕ) : ℚ_[p]) = ((l : ℤ) : ℚ_[p]) by norm_cast,
      Padic.norm_int_le_pow_iff_dvd]
    exact_mod_cast Iff.rfl
  exact ⟨(key _).2 dvd_rfl, fun l hl => (key l).1 hl⟩

theorem int_coeff_le {N : ℕ} (hN : 1 ≤ N) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ N))
    (R : ℚ_[p][X]) (hR : R.natDegree < (p ^ N).totient) (i : ℕ) :
    ‖R.coeff i‖ ≤ p * ‖aeval (ζ - 1) R‖ := by
  classical
  set φ := (p ^ N).totient with hφ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hφpos : 0 < φ := Nat.totient_pos.2 (pow_pos (Fact.out : p.Prime).pos _)
  have hφR : (0 : ℝ) < φ := by exact_mod_cast hφpos
  set π := ζ - 1 with hπdef
  have hπ : ‖π‖ = (p : ℝ) ^ (-(1 : ℝ) / (φ : ℝ)) := AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms.rho_prim_norm N hN hζ
  set y := aeval π R with hy
  set t : ℕ → ℂ_[p] := fun i => algebraMap ℚ_[p] ℂ_[p] (R.coeff i) * π ^ i with htdef
  have hsum : y = ∑ i ∈ Finset.range φ, t i := by
    rw [hy, aeval_eq_sum_range' hR]
    apply Finset.sum_congr rfl; intro i _; rw [Algebra.smul_def]
  have ht : ∀ i, ‖t i‖ = ‖R.coeff i‖ * (p : ℝ) ^ ((-(1 : ℝ) / (φ : ℝ)) * i) := by
    intro i
    simp only [htdef]
    rw [norm_mul, norm_algebraMap', norm_pow, hπ, Real.rpow_mul_natCast hp0.le]
  have hdist : ∀ i j, i < φ → j < φ → i ≠ j → R.coeff i ≠ 0 → R.coeff j ≠ 0 → ‖t i‖ ≠ ‖t j‖ := by
    intro i j hi hj hij hri hrj heq
    rw [ht, ht, Padic.norm_eq_zpow_neg_valuation hri, Padic.norm_eq_zpow_neg_valuation hrj,
      ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add hp0, ← Real.rpow_add hp0] at heq
    have hex : ((-(R.coeff i).valuation : ℤ) : ℝ) + (-(1 : ℝ) / φ) * i =
        ((-(R.coeff j).valuation : ℤ) : ℝ) + (-(1 : ℝ) / φ) * j := by
      rcases lt_trichotomy (((-(R.coeff i).valuation : ℤ) : ℝ) + (-(1 : ℝ) / φ) * i)
        (((-(R.coeff j).valuation : ℤ) : ℝ) + (-(1 : ℝ) / φ) * j) with h | h | h
      · exact absurd heq (ne_of_lt ((Real.rpow_lt_rpow_left_iff hp1).2 h))
      · exact h
      · exact absurd heq (ne_of_gt ((Real.rpow_lt_rpow_left_iff hp1).2 h))
    set d : ℤ := (R.coeff i).valuation - (R.coeff j).valuation with hd
    have hd' : (d : ℝ) * φ = (j : ℝ) - i := by
      have h3 : ((d : ℤ) : ℝ) = (((R.coeff i).valuation : ℤ) : ℝ) - (((R.coeff j).valuation : ℤ) : ℝ) := by
        rw [hd]; push_cast; ring
      rw [h3]
      push_cast at hex
      field_simp at hex
      linarith
    have hiR : (i : ℝ) < φ := by exact_mod_cast hi
    have hjR : (j : ℝ) < φ := by exact_mod_cast hj
    have hi0 : (0 : ℝ) ≤ i := by positivity
    have hj0 : (0 : ℝ) ≤ j := by positivity
    rcases lt_trichotomy d 0 with h | h | h
    · have : (d : ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
      nlinarith
    · rw [h] at hd'; push_cast at hd'
      have : (i : ℝ) = j := by linarith
      exact hij (by exact_mod_cast this)
    · have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      nlinarith
  have hterm : ∀ i, i < φ → ‖t i‖ ≤ ‖y‖ := by
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range φ) (fun i => ‖t i‖)
      ⟨0, Finset.mem_range.2 hφpos⟩
    intro i hi
    have hle : ‖t i‖ ≤ ‖t i₀‖ := hmax i (Finset.mem_range.2 hi)
    by_cases h0 : ‖t i₀‖ = 0
    · rw [h0] at hle; exact hle.trans (norm_nonneg _)
    have h0' : 0 < ‖t i₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hr0 : R.coeff i₀ ≠ 0 := by
      intro h; apply h0; simp [htdef, h]
    have hi₀' : i₀ < φ := Finset.mem_range.1 hi₀
    have hrest : ‖∑ j ∈ (Finset.range φ).erase i₀, t j‖ < ‖t i₀‖ := by
      rcases ((Finset.range φ).erase i₀).eq_empty_or_nonempty with he' | hne
      · rw [he', Finset.sum_empty, norm_zero]; exact h0'
      · obtain ⟨j, hj, hjle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne t
        refine lt_of_le_of_lt hjle ?_
        have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        have hjφ : j < φ := Finset.mem_range.1 (Finset.mem_of_mem_erase hj)
        refine lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj)) ?_
        by_cases hrj : R.coeff j = 0
        · have : t j = 0 := by simp [htdef, hrj]
          rw [this, norm_zero]; exact ne_of_lt h0'
        · exact hdist j i₀ hjφ hi₀' hjne hrj hr0
    have hy' : y = t i₀ + ∑ j ∈ (Finset.range φ).erase i₀, t j := by
      rw [hsum, Finset.add_sum_erase _ _ hi₀]
    have hny : ‖y‖ = ‖t i₀‖ := by
      rw [hy', IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hrest),
        max_eq_left hrest.le]
    rw [hny]; exact hle
  by_cases hi : i < φ
  · have h1 := hterm i hi
    rw [ht] at h1
    have hexp : (-1 : ℝ) ≤ (-(1 : ℝ) / φ) * i := by
      have hiR : (i : ℝ) ≤ φ := by exact_mod_cast hi.le
      rw [neg_div, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, one_mul, div_le_one hφR]
      exact hiR
    have hpow : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ ((-(1 : ℝ) / φ) * i) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hp1.le hexp
    have h2 : ‖R.coeff i‖ * (p : ℝ)⁻¹ ≤ ‖y‖ :=
      (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans h1
    have h3 : ‖R.coeff i‖ = (‖R.coeff i‖ * (p : ℝ)⁻¹) * p := by field_simp
    rw [h3, mul_comm (p : ℝ)]
    exact mul_le_mul_of_nonneg_right h2 hp0.le
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    positivity

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
