import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.CriterionProof

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem W_thm : W_Cut p := by
  classical
  intro ν R e hRat hB he hlim
  by_contra hne
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hq : ∀ n a, ∃ q : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] q = ν (residueCellIndicator n a) := fun n a =>
    Set.mem_range.1 (hRat _ _ (χ_ind n a))
  choose q hqv using hq
  have hqn : ∀ n a, ‖q n a‖ = ‖ν (residueCellIndicator n a)‖ := fun n a => by rw [← hqv, norm_algebraMap']
  have hqR : ∀ n a, ‖q n a‖ ≤ R := fun n a => by rw [hqn]; exact hB _ _ (χ_ind n a)
  have hqz : ∀ n a, p ^ n ≤ a → q n a = 0 := fun n a ha => by
    have h := hqv n a
    rw [residueCellIndicator_eq_zero n a ha, map_zero] at h
    exact (map_eq_zero_iff _ (algebraMap ℚ_[p] ℂ_[p]).injective).1 h
  have hex : ∃ n a, q n a ≠ 0 := by
    by_contra h0
    push_neg at h0
    apply hne
    apply LinearMap.ext
    intro f
    obtain ⟨n, hn⟩ := exists_level_padicDigits f
    rw [eq_sum_smul_residueCellIndicator n f hn, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [map_smul, ← hqv, h0 n a, map_zero, smul_zero]
  obtain ⟨n0, a0, hq0⟩ := hex
  obtain ⟨z0, hz0A, hyp532⟩ := Int.exists_least_of_bdd
    (P := fun z : ℤ => ∀ n a, ‖q n a‖ ≤ (p : ℝ) ^ z)
    ⟨-(q n0 a0).valuation, fun z hz => by
      have := hz n0 a0
      rw [Padic.norm_eq_zpow_neg_valuation hq0] at this
      exact (zpow_le_zpow_iff_right₀ hp1).1 this⟩
    (by
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R hp1
      exact ⟨N, fun n a => (hqR n a).trans (by rw [zpow_natCast]; exact hN.le)⟩)
  obtain ⟨n1, a1, hq1⟩ : ∃ n a, ‖q n a‖ = (p : ℝ) ^ z0 := by
    have hnot : ¬ ∀ n a, ‖q n a‖ ≤ (p : ℝ) ^ (z0 - 1) := fun h => by
      have := hyp532 _ h; omega
    push_neg at hnot
    obtain ⟨n, a, hlt⟩ := hnot
    refine ⟨n, a, ?_⟩
    have hqne : q n a ≠ 0 := by
      intro h; rw [h, norm_zero] at hlt; exact absurd hlt (not_lt.2 (zpow_pos hp0 _).le)
    have hle := hz0A n a
    rw [Padic.norm_eq_zpow_neg_valuation hqne] at hlt hle ⊢
    have h1 := (zpow_lt_zpow_iff_right₀ hp1).1 hlt
    have h2 := (zpow_le_zpow_iff_right₀ hp1).1 hle
    congr 1; omega
  have ha1 : a1 < p ^ n1 := by
    by_contra h
    rw [hqz n1 a1 (not_lt.1 h), norm_zero] at hq1
    exact absurd hq1 (zpow_pos hp0 _).ne
  have hdle : ∀ n a, ‖q n a * (p : ℚ_[p]) ^ z0‖ ≤ 1 := fun n a => by
    rw [norm_mul, padic_norm_prime_zpow]
    calc ‖q n a‖ * (p : ℝ) ^ (-z0) ≤ (p : ℝ) ^ z0 * (p : ℝ) ^ (-z0) :=
          mul_le_mul_of_nonneg_right (hz0A n a) (zpow_pos hp0 _).le
      _ = 1 := by rw [← zpow_add₀ hp0.ne', add_neg_cancel, zpow_zero]
  let d : ℕ → ℕ → ℤ_[p] := fun n a => ⟨q n a * (p : ℚ_[p]) ^ z0, hdle n a⟩
  set W : ℂ_[p] := algebraMap ℚ_[p] ℂ_[p] ((p : ℚ_[p]) ^ z0) with hW
  have hd : ∀ n a, padicIntToPadicComplex₄ (d n a) = ν (residueCellIndicator n a) * W := fun n a => by
    rw [← hqv, hW, ← map_mul]; rfl
  have hadd : ∀ n a, d n a =
      ∑ c ∈ (Finset.range (p ^ (n + 1))).filter (fun c => c % p ^ n = a), d (n + 1) c := by
    intro n a
    apply padicIntToPadicComplex_injective
    rw [map_sum, hd]
    simp_rw [hd]
    rw [← Finset.sum_mul, ← map_sum, ← residueCellIndicator_eq_sum]
  have hd1 : ‖d n1 a1‖ = 1 := by
    show ‖q n1 a1 * (p : ℚ_[p]) ^ z0‖ = 1
    rw [norm_mul, padic_norm_prime_zpow, hq1, ← zpow_add₀ hp0.ne', add_neg_cancel, zpow_zero]
  have hQ1 : shiftedPowerSumPolyModP d n1 ≠ 0 := by
    intro h
    have := eq_zero_of_sum_C_mul_X_add_one_pow (p ^ n1) (fun a => PadicInt.toZMod (d n1 a)) h a1 ha1
    rw [toZMod_eq_zero_iff_norm_lt_one₂, hd1] at this
    exact lt_irrefl _ this
  set la := (shiftedPowerSumPolyModP d n1).natTrailingDegree with hla_def
  have hla : (shiftedPowerSumPolyModP d n1).coeff la ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.1 hQ1
  have hlow : ∀ i < la, (shiftedPowerSumPolyModP d n1).coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
  have hlap : la < p ^ n1 := by
    by_contra h
    exact hla (coeff_Q_big d n1 la (not_lt.1 h))
  have hε : (0 : ℝ) < (p : ℝ)⁻¹ * (p : ℝ) ^ z0 := by positivity
  obtain ⟨M0, hM0⟩ := hlim _ hε
  set k := max M0 (max n1 la) with hk
  set ζ : ℕ → ℂ_[p] := fun M => e (((p : ℚ_[p]) ^ M)⁻¹) with hζ
  let fM : LocallyConstant ℤ_[p] ℂ_[p] :=
    ∑ a ∈ Finset.range (p ^ (k + 1)), ζ (k + 1) ^ a • residueCellIndicator (k + 1) a
  have hf : ∀ y : ℤ_[p], fM y = e ((y : ℚ_[p]) / (p : ℚ_[p]) ^ (k + 1)) := by
    intro y
    rw [e_char e he]
    show (∑ a ∈ Finset.range (p ^ (k + 1)), ζ (k + 1) ^ a • residueCellIndicator (k + 1) a) y = _
    rw [locallyConstant_sum_apply]
    simp only [LocallyConstant.coe_smul, Pi.smul_apply, residueCellIndicator_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (padicDigits_lt _ y))]
  have hbound := hM0 (k + 1) (by omega) fM hf
  have hνf : ν fM = ∑ a ∈ Finset.range (p ^ (k + 1)), ζ (k + 1) ^ a * ν (residueCellIndicator (k + 1) a) := by
    simp only [fM, map_sum, map_smul, smul_eq_mul]
  have heval : (shiftedPowerSumPoly d (k + 1)).eval₂ padicIntToPadicComplex₄ (ζ (k + 1) - 1) = ν fM * W := by
    rw [hνf, Finset.sum_mul]
    simp only [shiftedPowerSumPoly, eval₂_finset_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_one,
      sub_add_cancel, hd]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  have hMge : n1 ≤ k + 1 := by omega
  have hlow' : ∀ i < la, ‖(shiftedPowerSumPoly d (k + 1)).coeff i‖ < 1 := fun i hi => by
    rw [← toZMod_eq_zero_iff_norm_lt_one₂, toZMod_coeff_shiftedPowerSumPoly, coeff_shiftedPowerSumPolyModP_eq_of_le d hadd n1 (k + 1) i hMge (by omega),
      hlow i hi]
  have hla' : ‖(shiftedPowerSumPoly d (k + 1)).coeff la‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 (fun h => hla ?_))
    rw [← coeff_shiftedPowerSumPolyModP_eq_of_le d hadd n1 (k + 1) la hMge hlap, ← toZMod_coeff_shiftedPowerSumPoly, toZMod_eq_zero_iff_norm_lt_one₂]
    exact h
  have hlak : la < p ^ k := lt_of_lt_of_le (Nat.lt_pow_self hp.out.one_lt)
    (Nat.pow_le_pow_right hp.out.pos (by omega))
  obtain ⟨r0, r1, rbig⟩ :=
    root_big ζ (e_h0 e he) (e_hs e he) (e_h1 e he) la k hlak
  have hn := norm_eval_eq_norm_pow_of_unit_coeff (shiftedPowerSumPoly d (k + 1)) la hlow' hla' _ r0 r1 rbig
  rw [heval, norm_mul, hW, norm_algebraMap', padic_norm_prime_zpow] at hn
  have hfin : (p : ℝ)⁻¹ * (p : ℝ) ^ z0 < ‖ν fM‖ := by
    have h2 : ‖ν fM‖ = ‖ζ (k + 1) - 1‖ ^ la * (p : ℝ) ^ z0 := by
      rw [← hn, mul_assoc, ← zpow_add₀ hp0.ne', neg_add_cancel, zpow_zero, mul_one]
    rw [h2]
    exact mul_lt_mul_of_pos_right rbig (zpow_pos hp0 _)
  linarith

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
