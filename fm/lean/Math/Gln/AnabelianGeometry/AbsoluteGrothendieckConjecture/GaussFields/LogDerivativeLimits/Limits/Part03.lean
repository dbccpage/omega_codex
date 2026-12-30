import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Limits.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Part03
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CommutatorCochain

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem tendsto_toZModPow_val_zp (S : gaussFieldSetting p CC) (a : ℤ_[p]) :
    Filter.Tendsto (fun k => ((PadicInt.toZModPow k a).val : CC)) Filter.atTop
      (nhds (S.zp a)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (tendsto_prime_rpow_neg_natCast_zero (p := p))
  rw [norm_sub_rev]
  exact norm_zp_sub_toZModPow_val_le S k a

theorem logDerivApproximant_le {S : gaussFieldSetting p CC} {D : Fin S.g → CC → CC} (hde : S.de ≠ 0)
    (hbd : ∀ j, ∀ a ∈ S.FF, ‖S.de ^ 3 * D j a‖ ≤ ‖a‖) {a : CC} (ha : a ∈ S.FF) (h0 : a ≠ 0)
    (j : Fin S.g) : ‖D j a / a‖ ≤ ‖S.de‖⁻¹ ^ 3 := by
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
  exact norm_derivation_le_inv_pow_three_mul hde hbd j ha

theorem logDerivLimitWedgeRelation_thm_at (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC) {h : ℕ}
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC) (rf : Fin h → ℕ → ℕ → CC)
    (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p]) (w : Fin S.g → Fin h → CC) :
    logDerivLimitWedgeRelationAt S ε r κ D P f rf ka w := by
  intro hS hd la hla m hm ψ hM3 j j'
  obtain ⟨hK, hD, hbd, -, hde, -, hR, hAx, hAxF, -⟩ := id hS
  have hH6 : cupSymmetryBoundAt S := cupSymmetryBoundOfInputs_thm p CC S hR hAx
  obtain ⟨m0, -, hL⟩ := cupCoefficientBoundKummerAt_thm S hH6
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hf : ∀ i k, f i k ∈ S.FF := fun i k => (hd.1 i k).1
  have hne : ∀ i k, f i k ≠ 0 := fun i k => (hd.1 i k).2.1
  set Bd : ℝ := max 1 (‖S.de‖⁻¹ ^ 3) with hBd
  have hBd0 : 0 ≤ Bd := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (p : ℝ) ^ 2 * Bd < (p : ℝ) ^ c := pow_unbounded_of_one_lt _ hp1
  have hBdc : Bd ≤ (p : ℝ) ^ c := by
    refine le_trans ?_ hc.le
    exact le_mul_of_one_le_left hBd0 (one_le_pow₀ hp1.le)
  have hpc : ∀ t : CC, ‖t‖ ≤ (p : ℝ) ^ c → ‖(p : CC) ^ c * t‖ ≤ 1 := by
    intro t ht
    rw [norm_mul, norm_pow, S.norm_p]
    calc ((p : ℝ)⁻¹) ^ c * ‖t‖ ≤ ((p : ℝ)⁻¹) ^ c * (p : ℝ) ^ c :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hp0.ne', one_pow]
  have hbe : ∀ i k j, ‖logDerivApproximant D f i k j‖ ≤ Bd := fun i k j =>
    (logDerivApproximant_le hde hbd (hf i k) (hne i k) j).trans (le_max_right _ _)
  have hU : ∀ i k, ∃ u : CC, ‖u‖ ≤ (p : ℝ) ^ c ∧ ∀ σ : isometricAutFixing S.FF,
      S.zp (ka i k σ) = ∑ j, logDerivApproximant D f i k j * S.zp (κ j σ) + (σ.1 u - u) := by
    intro i k
    obtain ⟨u, hu⟩ := zp_sub_sum_logDerivApproximant_eq_coboundary hS hd i k
    have hb : ∀ σ : isometricAutFixing S.FF, ‖σ.1 u - u‖ ≤ Bd := by
      intro σ
      rw [← hu σ]
      refine nonarch_norm_sub_le_bound ((norm_zp_apply_le_one S _).trans (le_max_left _ _))
        (nonarch_norm_sum_le_bound _ _ hBd0 fun j _ => ?_)
      exact (norm_mul_le _ _).trans (by
        nlinarith [hbe i k j, norm_zp_apply_le_one S (κ j σ), norm_nonneg (logDerivApproximant D f i k j),
          norm_nonneg (S.zp (κ j σ))])
    obtain ⟨x'', hx''m, hx''⟩ := hAxF u Bd hb
    refine ⟨u - x'', hx''.trans hc.le, fun σ => ?_⟩
    rw [map_sub, isometricAutFixing_fix σ hx''m]
    linear_combination hu σ
  choose U hUle hUdec using hU
  have hm0 : (m : CC) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpne : (p : CC) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set K : CC := S.de * (p : CC) ^ (3 + 2 * m0) * ((m : CC) * (p : CC) ^ (2 * c)) with hK'
  have hKne : K ≠ 0 := mul_ne_zero (mul_ne_zero hde (pow_ne_zero _ hpne))
    (mul_ne_zero hm0 (pow_ne_zero _ hpne))
  let X : ℕ → CC := fun k => ∑ i, ∑ l, if l < i then
    ((PadicInt.toZModPow k (ψ i l)).val : CC) *
      (logDerivApproximant D f i k j * logDerivApproximant D f l k j' - logDerivApproximant D f i k j' * logDerivApproximant D f l k j) else 0
  have hX : ∀ k, ‖X k‖ ≤ ‖K‖⁻¹ * (p : ℝ) ^ (-(k : ℝ)) := by
    intro k
    obtain ⟨n, hnf, hn⟩ := hM3 k
    have hPk : ∀ i σ, PadicInt.toZModPow k (P i σ) = PadicInt.toZModPow k (ka i k σ) :=
      fun i σ => (hd.1 i k).2.2.2.2 σ
    have hlink := hL ε r κ hK h k m c (fun i => f i k) (fun i => rf i k) (fun i => ka i k)
      (fun i j => logDerivApproximant D f i k j) (fun i => U i k) (fun i l => PadicInt.toZModPow k (ψ i l)) n
      (fun i => ⟨hf i k, hne i k⟩) (fun i => ⟨(hd.1 i k).2.2.1, (hd.1 i k).2.2.2.1⟩)
      (fun i j => ⟨logDerivApproximant_mem hD hf i k j, hpc _ ((hbe i k j).trans hBdc)⟩)
      (fun i => hpc _ (hUle i k)) (fun i σ => hUdec i k σ) hnf
      (fun σ τ => by rw [hn σ τ]; simp only [cupCochainModPow, hPk]) j j'
    have descentField2 : cupCoefficientMatrix S m c (fun i l => PadicInt.toZModPow k (ψ i l))
        (fun i j => logDerivApproximant D f i k j) j j' -
        cupCoefficientMatrix S m c (fun i l => PadicInt.toZModPow k (ψ i l))
        (fun i j => logDerivApproximant D f i k j) j' j = (m : CC) * (p : CC) ^ (2 * c) * X k := by
      simp only [cupCoefficientMatrix, X, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [descentField2, ← mul_assoc] at hlink
    have hKp : 0 < ‖K‖ := norm_pos_iff.2 hKne
    rw [norm_mul] at hlink
    rw [inv_mul_eq_div, le_div_iff₀ hKp]
    linarith [mul_comm ‖X k‖ ‖K‖]
  have t0 : Filter.Tendsto X Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm hX ?_
    have := (tendsto_prime_rpow_neg_natCast_zero (p := p)).const_mul ‖K‖⁻¹
    rwa [mul_zero] at this
  have t1 : Filter.Tendsto X Filter.atTop (nhds (∑ i, ∑ l, (if l < i then
      S.zp (ψ i l) * (la i j * la l j' - la i j' * la l j) else 0))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ => ?_
    by_cases hli : l < i
    · simp only [hli, if_true]
      exact (tendsto_toZModPow_val_zp S (ψ i l)).mul
        (((hla i j).mul (hla l j')).sub ((hla i j').mul (hla l j)))
    · simp only [hli, if_false]
      exact tendsto_const_nhds
  exact tendsto_nhds_unique t1 t0

theorem logDerivLimitWedgeRelation_thm : logDerivLimitWedgeRelation := by
  intro p _ CC _ _ _ _ _ S ε r κ D h P f rf ka w
  exact logDerivLimitWedgeRelation_thm_at S ε r κ D P f rf ka w

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
