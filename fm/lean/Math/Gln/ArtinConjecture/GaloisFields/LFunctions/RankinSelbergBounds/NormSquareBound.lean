import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.ConclusionPart04
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.DiagonalContinuation
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Complex Filter
open scoped Classical
noncomputable section
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW ArtinGaloisProofs.NormSquareSeriesBound

theorem ArtinGalois.PW.secondEstimateOfBridge_holds : ArtinGalois.PW.SecondEstimateOfBridge := by
  unfold ArtinGalois.PW.SecondEstimateOfBridge ArtinGalois.PW.SecondEstimateOfMajorant
  intro hq h2 hd hSubgroupTreeOfCharts hMS hBTZ hHT hBr hL1D hOne hComp hCD k k' L K _ _ _ _ hS T hb
  obtain ⟨A₂, hA₂⟩ := h2 hq hSubgroupTreeOfCharts hMS hBTZ hHT hBr hL1D hOne hComp hCD k k' L K hS T hb
  obtain ⟨Ad, hAd⟩ := hd hSubgroupTreeOfCharts hMS hBTZ hHT hBr hL1D hOne hComp hCD k k' L K hS T hb
  refine ⟨max A₂ Ad, fun A hA => ?_⟩
  obtain ⟨C₂, -, hC₂⟩ := hA₂ A (le_of_max_le_left hA)
  obtain ⟨Cd, hCd1, hCd⟩ := hAd A (le_of_max_le_right hA)
  refine ⟨1, le_rfl, fun C₁ Tw n gc D => ?_⟩
  intro W c E δ hδ
  obtain ⟨b, r, G, Kd, -, hbm, hb0, -, -, hGb, hGs⟩ := hCd C₁ Tw n gc D
  set ε : ℝ := δ / (4 * (|E| + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨K2, hK2⟩ := hC₂ C₁ Tw n gc D ε hε
  obtain ⟨T₁, -, hT₁⟩ := loglog (Real.log Kd + Cd * Real.log 3) (10 * r) δ hδ
  obtain ⟨T₂, -, hT₂⟩ := loglog (Real.log K2 + ε * Real.log 3) 10 (δ / 2) (by positivity)
  refine ⟨max (max T₁ T₂) (Real.exp 2), fun T' hT' x hx => ?_⟩
  have hT'1 : T₁ ≤ T' := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT')
  have hT'2 : T₂ ≤ T' := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT')
  have hT'e : Real.exp 2 ≤ T' := le_trans (le_max_right _ _) hT'
  have hParameterPos : 0 < T' := lt_of_lt_of_le (Real.exp_pos 2) hT'e
  have hlT2 : 2 ≤ Real.log T' := (Real.le_log_iff_exp_le hParameterPos).2 hT'e
  have hy : 0 < Real.log T' ^ (-10 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hy2 : Real.log T' ^ (-10 : ℝ) ≤ 1 / 2 := by
    have h1 : Real.log T' ^ (-10 : ℝ) ≤ Real.log T' ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have : (Real.log T')⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hlT2
    linarith
  have hylog : Real.log (Real.log T' ^ (-10 : ℝ)) = -10 * Real.log (Real.log T') :=
    Real.log_rpow (by linarith) _
  have hxpos : 0 < x := lt_of_lt_of_le hy hx
  refine ⟨?_, fun π hπR hπc => ?_⟩
  · have hbnn : ∀ m, 0 ≤ b m := fun m =>
      le_trans (finsum_nonneg fun p => finsum_nonneg fun _ => by positivity) (hbm m)
    have hsumt : ∀ t : ℝ, 0 < t → Summable fun m : ℕ => b m * (m : ℝ) ^ (-(2 * t)) := fun t ht => by
      have := (hGs ((2 * t : ℝ) : ℂ) (by simp; linarith)).1
      rwa [Complex.ofReal_re] at this
    have h1 := normSq_shift_le_tsum_majorant _ b x (primePowerNorm_base_pos T) (fib_fin T) hbm (hsumt x hxpos)
    have h2 := tsum_anti b hbnn hb0 hx (hsumt x hxpos) (hsumt _ hy)
    have hzr : -(⟨A, C₁, Cd⟩ : Consts).ϑ ≤ ((2 * Real.log T' ^ (-10 : ℝ) : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]
      have : 0 < (⟨A, C₁, Cd⟩ : Consts).ϑ := by unfold Consts.ϑ; positivity
      linarith
    have h3 := tsum_le_of_G b r G Kd Cd _ hy (hsumt _ hy) (hGs ((2 * Real.log T' ^ (-10 : ℝ) : ℝ) : ℂ) (by rw [Complex.ofReal_re]; linarith)).2 (hGb _ hzr)
    have h4 := real_phi hy hy2 hylog (by linarith) (Nat.cast_nonneg r) h3
    have h5 := hT₁ T' hT'1
    linarith
  · by_cases h0 : (base T).rank π = 0
    · have hz : W.dat π = 0 := by
        funext p
        show off (PlacesOfRealSubfield Tw) ((base T).dat π) p = 0
        rw [dat_zero T π h0]
        simp [off]
      rw [hz]
      have : nsq (sh (0 : (base T).P → ℂ) (x : ℂ)) = 0 := by simp [nsq, sh]
      rw [this]
      exact mul_nonneg hδ.le (by linarith)
    · have h1 : 1 ≤ (base T).rank π := Nat.one_le_iff_ne_zero.2 h0
      obtain ⟨hFa, hF⟩ := DD_self_eq_div_mul_D hL1D hb T Tw n gc D c.R π h1 hπR
      have hr1 : (1 : ℝ) ≤ ((base T).rank π : ℝ) := by exact_mod_cast h1
      have hx0 : -1 ≤ -2 / (((base T).rank π : ℝ) ^ 2 + 1) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hx0' : -2 / (((base T).rank π : ℝ) ^ 2 + 1) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (by positivity)
      have hm := normSq_shift_antitone _ (primePowerNorm_base_pos T) _ _ hx0 hx0' hFa hF hy hx
      have hn := norm_F _ (primePowerNorm_base_pos T) _ hF hy
      have hϑ : 0 < c.ϑ := by unfold Consts.ϑ; positivity
      have hzr : -c.ϑ ≤ ((2 * Real.log T' ^ (-10 : ℝ) : ℝ) : ℂ).re := by
        rw [Complex.ofReal_re]
        linarith
      have hb2 := hK2 π π hπR hπR _ hzr
      rw [hn, Complex.ofReal_re, max_eq_right (by linarith), mul_zero, zero_add, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at hb2
      have hεE : ε * (2 * E) ≤ δ / 2 := by
        have hE : E ≤ |E| + 1 := by linarith [le_abs_self E]
        calc ε * (2 * E) ≤ ε * (2 * (|E| + 1)) := mul_le_mul_of_nonneg_left (by linarith) hε.le
          _ = δ / 2 := by
            rw [hεdef]
            field_simp
            ring
      have hf := real_forms hy hy2 hylog (by linarith) hε hεE (cond_nonneg T π) hπc
        (Real.rpow_pos_of_pos hParameterPos E) (Real.log_rpow hParameterPos E) hb2
      have h5 := hT₂ T' hT'2
      linarith
