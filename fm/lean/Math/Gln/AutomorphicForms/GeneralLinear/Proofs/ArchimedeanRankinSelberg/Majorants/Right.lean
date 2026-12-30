import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Majorants.RightWhittakerBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightMajorant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → JacquetFunctionals.St_k2 → St_tor → ZetaMajorantFarRight := by
  intro _ hk2 htor 𝕜 _ _ _ μ hμ n r hr ν hν r₀ r₁ B₀ B₁ M₀ M₁
  refine ⟨((n : ℝ) - r) / 2 + r + ((r₀ + r₁ : ℕ) : ℝ), fun R a b hσ => ?_⟩
  have hd : 1 ≤ dd 𝕜 := GeneralLinearForms.Proofs₂.DeterminantAdjugateBound.realDegree_pos₆
  have hdR : (1 : ℝ) ≤ (dd 𝕜 : ℝ) := by exact_mod_cast hd
  have hc0 : (0 : ℝ) ≤ ((r₀ + r₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcd : ((r₀ + r₁ : ℕ) : ℝ) / dd 𝕜 ≤ ((r₀ + r₁ : ℕ) : ℝ) := div_le_self hc0 hdR
  have hcd0 : 0 ≤ ((r₀ + r₁ : ℕ) : ℝ) / dd 𝕜 := div_nonneg hc0 (by linarith)
  have hnr : (0 : ℝ) ≤ ((n : ℝ) - r) / 2 := by
    have : (r : ℝ) ≤ n := by exact_mod_cast hr.le
    linarith
  obtain ⟨Nt, hN⟩ := htor 𝕜 μ hμ r (a + 2 * r + 1)
  set e : Fin r → ℝ := fun i => a - ((n : ℝ) - r) / 2 + (2 * (i.val : ℝ) - r) - ((r₀ + r₁ : ℕ) : ℝ) / dd 𝕜 + 1 with he
  have hI := hN e (fun i => by
    have h1 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have h2 : (i.val : ℝ) ≤ r := by exact_mod_cast i.2.le
    have h3 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    simp only [he]
    constructor <;> linarith)
  set L := ⌈b - a⌉₊ with hL
  set N' := Nt + 2 * r₁ + dd 𝕜 * L with hN'
  set K₁ : ℝ := |B₀ (r * (2 * r₀ + N'))| * ((n : ℝ) + 1) ^ M₀ (r * (2 * r₀ + N')) with hK₁
  set K₂ : ℝ := |B₁ 0| * (max R 1) ^ M₁ 0 with hK₂
  have k1 : 0 ≤ K₁ := by positivity
  have k2 : 0 ≤ K₂ := by positivity
  have := hν.1
  refine ⟨fun p => K₁ * K₂ * ∏ i, md (p.2 i) ^ (e i - 1) * ((1 + ‖p.2 i‖) ^ Nt)⁻¹, M₀ (r * (2 * r₀ + N')),
    (hI.comp_snd ν).const_mul _, fun W W' hW hW' y z B s hB hy hz has hsb p hp => ?_⟩
  have hmd0 : ∀ x : 𝕜, 0 ≤ md x := fun x => by unfold md; positivity
  have hG0 : 0 ≤ ∏ i, md (p.2 i) ^ (e i - 1) * ((1 + ‖p.2 i‖) ^ Nt)⁻¹ :=
    Finset.prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hmd0 _) _) (by positivity)
  by_cases ht : ∀ i, p.2 i ≠ 0
  · rw [nrm hr W W' y z s p.1 hp p.2 ht]
    have w1 := wb hr W r₀ B₀ M₀ hW.2.2 y B hB hy N' (fun i => Units.mk0 _ (ht i)) p.1 ((hk2 𝕜 r).2.1 p.1 p.1 hp hp).1
    have w2 := wb' W' r₁ B₁ M₁ hW'.2.2 z R hz (fun i => Units.mk0 _ (ht i)) p.1 hp
    simp only [Units.val_mk0] at w1 w2
    have g0 : 0 ≤ ∏ i : Fin r, md (p.2 i) ^ (s.re - ((n : ℝ) - r) / 2 + (2 * (i.val : ℝ) - r)) :=
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hmd0 _) _
    have a0 : 0 ≤ ∏ i, (‖p.2 i‖ ^ r₀)⁻¹ * ((1 + ‖p.2 i‖) ^ N')⁻¹ := Finset.prod_nonneg fun i _ => by positivity
    have hB0 : 0 ≤ B := by linarith
    refine (mul_le_mul_of_nonneg_right (mul_le_mul w1 w2 (norm_nonneg _) (by positivity)) g0).trans ?_
    have hfin : ∏ i, ((‖p.2 i‖ ^ r₀)⁻¹ * ((1 + ‖p.2 i‖) ^ N')⁻¹ * ((1 + ‖p.2 i‖) ^ 2 * ‖p.2 i‖⁻¹) ^ r₁ *
        md (p.2 i) ^ (s.re - ((n : ℝ) - r) / 2 + (2 * (i.val : ℝ) - r))) ≤
        ∏ i, md (p.2 i) ^ (e i - 1) * ((1 + ‖p.2 i‖) ^ Nt)⁻¹ := by
      refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hmd0 _) _)) fun i _ => ?_
      refine coord ‖p.2 i‖ (norm_pos_iff.2 (ht i)) (dd 𝕜) r₀ r₁ Nt L hd _ (e i - 1) (s.re - a) ?_ (by linarith) ?_
      · simp only [he]; ring
      · exact le_trans (by linarith) (Nat.le_ceil (b - a))
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hfin
    calc _ = B ^ M₀ (r * (2 * r₀ + N')) * (K₁ * K₂ * ((∏ i, (‖p.2 i‖ ^ r₀)⁻¹ * ((1 + ‖p.2 i‖) ^ N')⁻¹) *
          (∏ i, ((1 + ‖p.2 i‖) ^ 2 * ‖p.2 i‖⁻¹) ^ r₁) *
          ∏ i : Fin r, md (p.2 i) ^ (s.re - ((n : ℝ) - r) / 2 + (2 * (i.val : ℝ) - r)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfin (by positivity)) (by positivity)
  · have : inI (archZetaIntegrand hr.le (fun g => W (g * y)) (fun g => W' (g * z)) s) p.1 p.2 = 0 := by
      unfold inI; rw [dif_neg ht]
    rw [this, norm_zero]
    have hB0 : 0 ≤ B := by linarith
    positivity

end GeneralLinearForms.Proofs₂.RightMajorant
