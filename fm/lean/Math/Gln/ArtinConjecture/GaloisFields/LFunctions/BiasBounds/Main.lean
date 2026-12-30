import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.BiasBounds.Coefficients
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BiasLengthSymmetrySize
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

theorem sum_J (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (i : W.Fam) (a : B.P → ℂ) (hι : 0 ≤ W.ι i) (L : ℝ)
    (hs : Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2) (ha : nsq (sh a (W.ι i / 2 : ℝ)) ≤ L)
    (hd : ∀ π, W.Pool c i π → Summable (fun p => ‖sh (W.dat π) (W.ι i / 2 : ℝ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) (W.ι i / 2 : ℝ)) ≤ L)
    (s : Finset B.P) (cf : List (Ptc B)) (h : ∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i) :
    ∑ p ∈ s, ‖a p‖ * (nm p : ℝ) ^ (-(2 * W.ι i)) * ‖W.J cf (bar p)‖ ≤ cf.length * (2 * L) := by
  induction cf with
  | nil => simp [J_nil]
  | cons ξ l ih =>
    obtain ⟨hπ, hre⟩ := h ξ (List.mem_cons_self ..)
    have ih' := ih fun η hη => h η (List.mem_cons_of_mem _ hη)
    have hπ' : W.Pool c i (B.star ξ.1) :=
      ⟨(ax.a4.star _).2.1.le.trans hπ.1, (ax.a4.star _).2.2.1.le.trans hπ.2⟩
    have h1 := sum_pair hM ax a (W.ι i / 2) L (by linarith) s hs ha ξ.1 ξ.2
      (by rw [hre, abs_of_nonneg hι]; linarith) (fun ρ hρ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
        rcases hρ with rfl | rfl
        · exact hd _ hπ
        · exact hd _ hπ')
    rw [show (4 : ℝ) * (W.ι i / 2) = 2 * W.ι i by ring] at h1
    calc _ ≤ ∑ p ∈ s, (‖a p‖ * (nm p : ℝ) ^ (-(2 * W.ι i)) * ‖W.chg ξ (bar p)‖ +
            ‖a p‖ * (nm p : ℝ) ^ (-(2 * W.ι i)) * ‖W.J l (bar p)‖) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [J_cons, ← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ 2 * L + l.length * (2 * L) := by
          rw [Finset.sum_add_distrib]
          exact add_le_add h1 ih'
      _ = _ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

theorem e71 (hT : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (hJetProductMassStatement : ArtinGalois.A6.Mass) : ArtinGalois.LabelledConfigurationBounds.BiasLengthSymmetrySize₂ := by
  obtain ⟨⟨hM, hE, hP, hTr, -, -, -⟩, -, -, -, hS, h61, hC⟩ := hT
  intro c e₂ he₂
  obtain ⟨Cm, hCm⟩ := hJetProductMassStatement c
  refine ⟨Cm + 1 + 3 * e₂, fun B W ax nB => ?_⟩
  obtain ⟨Km, Tm, hKm, hm⟩ := hCm B W ax
  obtain ⟨Ka, Ta, -, hTa⟩ := (h61 B c W ax nB).2.1 1 one_pos
  obtain ⟨Tb, hTb⟩ := ax.a4.b43 c.C₁ 1 one_pos
  obtain ⟨Kc, hKc, hcut⟩ := norm_cutV_le hM hE hP hTr ax hC
  set K₁ : ℝ := Real.exp W.N + Real.exp (2 * c.A * W.N) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨max 3 (Km * (2 * c.R * K₁ * Kc)), max (max Tm Ta) (max Tb (Real.exp (10 / c.ϑ))), by positivity,
    fun i hTi => ?_⟩
  simp only [max_le_iff] at hTi
  obtain ⟨⟨hTm, hTa'⟩, hTb', hTe⟩ := hTi
  have hθ := ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c
  have hθ1 : c.ϑ ≤ 1 := by
    unfold Consts.ϑ
    exact (div_le_one (by positivity)).2 (by nlinarith)
  have hT2 := ax.T1 i
  have hT0 : 0 < W.T i := by linarith
  have hLθ : 10 / c.ϑ ≤ W.𝓛 i := (Real.le_log_iff_exp_le hT0).2 hTe
  have tightHullExists₂ : 10 ≤ W.𝓛 i := le_trans (by rw [le_div_iff₀ hθ]; linarith) hLθ
  have hL0 : 0 < W.𝓛 i := by linarith
  have hι0 : 0 < W.ι i := one_div_pos.2 hL0
  have hιy : W.ι i ≤ 2 * c.y := by
    rw [TowerWithFamilies.ι, Consts.y, div_le_iff₀ hL0]
    rw [div_le_iff₀ hθ] at hLθ
    linarith
  have hι1 : W.ι i ≤ 1 := by
    rw [TowerWithFamilies.ι, div_le_iff₀ hL0]; linarith
  have hY : 1 ≤ W.T i ^ e₂ := Real.one_le_rpow (by linarith) he₂
  have hLen : 3 * W.T i ^ e₂ ≤ max 3 (Km * (2 * c.R * K₁ * Kc)) * W.T i ^ e₂ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hmem := fun p => beta_mem hM hP ax hC i e₂ hιy hι0 hLen p
  refine ⟨fun p => ⟨hmem p, beta_bar hM hE hP hS ax hC i e₂ hιy hι0 p⟩, fun a ha u hu => ?_⟩
  obtain ⟨hsa, hna, -⟩ := hTa i hTa' a ha
  rw [one_mul] at hna
  have hd : ∀ π, W.Pool c i π → Summable (fun p => ‖sh (W.dat π) (W.ι i / 2 : ℝ) p‖ ^ 2) ∧
      nsq (sh (W.dat π) (W.ι i / 2 : ℝ)) ≤ W.𝓛 i := by
    intro π hπ
    refine ⟨ax.a4.summ π hπ.1 _ (by linarith), ?_⟩
    have hx : Real.log (W.T i) ^ (-10 : ℝ) ≤ W.ι i / 2 := by
      have e : Real.log (W.T i) = W.𝓛 i := rfl
      rw [e, TowerWithFamilies.ι]
      calc W.𝓛 i ^ (-10 : ℝ) ≤ W.𝓛 i ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 1 / W.𝓛 i / W.𝓛 i := by
          rw [Real.rpow_neg hL0.le, Real.rpow_two]; field_simp
        _ ≤ 1 / W.𝓛 i / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have := (hTb (W.T i) hTb' _ hx).2 π hπ.1 hπ.2
    simpa [TowerWithFamilies.𝓛] using this
  have hCp : 0 ≤ W.T i ^ (Cm + 1 + 3 * e₂) := by positivity
  set r := u.re
  set bJ : ℝ := K₁ * W.X i ^ (-r / 2) * (c.R * (2 * W.𝓛 i)) with hbJ
  have hX0 : 0 < W.X i := by unfold TowerWithFamilies.X; positivity
  have hbJ0 : 0 ≤ bJ := by positivity
  set bd : ℝ := Km * W.T i ^ Cm * (bJ * (Kc * (W.T i ^ e₂) ^ (3 : ℝ))) with hbd
  have hbd0 : 0 ≤ bd := by positivity
  have key : ∀ (z : W.Pt i) (s : Finset B.P), ∑ p ∈ s, ‖sh a u p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ ≤ bd := by
    intro z s
    let φ : B.P → ℂ := fun p => conj (sh a u p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z) / (‖sh a u p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ : ℂ)
    let w : B.P → ℂ := fun p => if W.X i ^ (1 / 2 : ℝ) < nm p then φ p * sh a u p else 0
    have hφ : ∀ p, ‖φ p‖ ≤ 1 := fun p => by
      simp only [φ, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
      exact div_self_le_one _
    have e : ∀ p, (‖sh a u p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ : ℂ) =
        w p * W.nu c i (W.ι i) fun cf => W.J cf (bar p) * ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf (W.T i ^ e₂) z := by
      intro p
      have h1 : (‖sh a u p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ : ℂ) = φ p * (sh a u p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z) := by
        by_cases h0 : sh a u p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z = 0
        · simp [h0]
        · simp only [φ]
          rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          push_cast
          field_simp
      rw [h1]
      simp only [w, ArtinGalois.LabelledConfigurationBounds.β]
      split <;> simp [mul_assoc]
    have e' : ((∑ p ∈ s, ‖sh a u p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ : ℝ) : ℂ) = W.nu c i (W.ι i) fun cf =>
        ∑ p ∈ s, w p * (W.J cf (bar p) * ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf (W.T i ^ e₂) z) := by
      rw [nu_sum ax i hι0 hιy s w (fun p cf => W.J cf (bar p) * ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf (W.T i ^ e₂) z)
        fun p _ => continuousOnLine_J_mul_cutV hM ax hC i _ (by positivity) (bar p) z]
      push_cast
      exact Finset.sum_congr rfl fun p _ => e p
    have hb := hm i hTm (W.ι i) le_rfl hιy (fun cf => if cf.length ≤ c.R then
        ∑ p ∈ s, w p * (W.J cf (bar p) * ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf (W.T i ^ e₂) z) else 0)
      (bJ * (Kc * (W.T i ^ e₂) ^ (3 : ℝ))) 0 (fun cf hcf => ⟨?_, fun h => absurd h (Nat.not_lt_zero _)⟩)
    · rw [nu_congr ax i _ _ (fun cf => ∑ p ∈ s, w p * (W.J cf (bar p) * ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf (W.T i ^ e₂) z))
        (fun k π t hk => by simp [hk]), ← e', Complex.norm_real, Real.norm_eq_abs] at hb
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] at hb
      exact (le_abs_self _).trans hb
    · split
      next hl =>
        simp only [← mul_assoc (w _), ← Finset.sum_mul, norm_mul]
        refine mul_le_mul ?_ (hcut i cf _ z hY hl fun ξ hξ => ⟨(hcf ξ hξ).1, by
          rw [(hcf ξ hξ).2.1, abs_of_pos hι0]; exact hι1⟩) (norm_nonneg _) hbJ0
        refine (norm_sum_le _ _).trans ?_
        calc ∑ p ∈ s, ‖w p * W.J cf (bar p)‖
            ≤ ∑ p ∈ s, K₁ * W.X i ^ (-r / 2) * (‖a p‖ * (nm p : ℝ) ^ (-(2 * W.ι i)) * ‖W.J cf (bar p)‖) := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [norm_mul]
              have hw : ‖w p‖ ≤ K₁ * W.X i ^ (-r / 2) * (‖a p‖ * (nm p : ℝ) ^ (-(2 * W.ι i))) := by
                simp only [w]
                split
                next hp =>
                  have hp0 : 0 < nm p := by linarith [((hM B.toPlaces ax.pl).1 p).2.2.2]
                  rw [norm_mul]
                  refine (mul_le_of_le_one_left (norm_nonneg _) (hφ p)).trans ?_
                  by_cases h0 : a p = 0
                  · simp [sh, h0]
                  · have hs' : (nm p : ℝ) ^ (-r) ≤ K₁ * W.X i ^ (-r / 2) * (nm p : ℝ) ^ (-(2 * W.ι i)) := by
                      refine shift_le ax i hp (hu.imp id fun h => ⟨h.1, ?_⟩)
                      by_contra hc
                      exact h0 (h.2 p (lt_of_not_ge hc))
                    simp only [sh, norm_mul, Complex.norm_natCast_cpow_of_pos hp0, Complex.neg_re]
                    exact (mul_le_mul_of_nonneg_left hs' (norm_nonneg _)).trans_eq (by ring)
                next hp =>
                  rw [norm_zero]; positivity
              exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq (by ring)
          _ ≤ K₁ * W.X i ^ (-r / 2) * ((cf.length : ℝ) * (2 * W.𝓛 i)) := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (sum_J hM ax i a hι0.le _ hsa hna hd s cf
                fun ξ hξ => ⟨(hcf ξ hξ).1, (hcf ξ hξ).2.1⟩) (by positivity)
          _ ≤ bJ := by
              rw [hbJ]
              have : (cf.length : ℝ) ≤ c.R := by exact_mod_cast hl
              gcongr
      next => rw [norm_zero]; positivity
  have hsum : ∀ z, Summable fun p => ‖sh a u p * ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ := fun z =>
    summable_of_sum_le (fun p => norm_nonneg _) (key z)
  have hz : ∀ z, ‖ArtinGalois.LabelledConfigurationBounds.bias W c i e₂ (sh a u) z‖ ≤ bd := fun z =>
    (norm_tsum_le_tsum_norm (hsum z)).trans ((hsum z).tsum_le_of_sum_le (key z))
  have hB : bd ≤ max 3 (Km * (2 * c.R * K₁ * Kc)) * W.T i ^ (Cm + 1 + 3 * e₂) * W.X i ^ (-r / 2) := by
    have h1 : W.𝓛 i ≤ W.T i ^ (1 : ℝ) := by rw [Real.rpow_one]; exact Real.log_le_self hT0.le
    calc bd = Km * (2 * c.R * K₁ * Kc) * (W.T i ^ Cm * W.𝓛 i * (W.T i ^ e₂) ^ (3 : ℝ)) * W.X i ^ (-r / 2) := by
          rw [hbd, hbJ]; ring
      _ ≤ max 3 (Km * (2 * c.R * K₁ * Kc)) * (W.T i ^ Cm * W.T i ^ (1 : ℝ) * (W.T i ^ e₂) ^ (3 : ℝ)) *
            W.X i ^ (-r / 2) := by
          gcongr
          exact le_max_right _ _
      _ = _ := by
          rw [← Real.rpow_mul hT0.le, ← Real.rpow_add hT0, ← Real.rpow_add hT0, mul_comm e₂]
  refine ⟨?_, ?_⟩
  · have hh : HasSum (fun p => sh a u p • ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p) (ArtinGalois.LabelledConfigurationBounds.bias W c i e₂ (sh a u)) := by
      rw [Pi.hasSum]
      exact fun z => (Summable.of_norm (hsum z)).hasSum
    obtain ⟨-, -, -, -, -, hfin, -⟩ := (hP B c W ax.pl ax.a3).2 i
    have := hfin (max 3 (Km * (2 * c.R * K₁ * Kc)) * W.T i ^ e₂)
    exact (Submodule.closed_of_finiteDimensional _).mem_of_tendsto hh
      (Eventually.of_forall fun s => Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hmem p))
  · refine le_trans ?_ hB
    refine Real.iSup_le (fun o => ?_) hbd0
    have : IsProbabilityMeasure W.μK := (hP B c W ax.pl ax.a3).1
    rw [TowerWithFamilies.integralLpNorm]
    calc _ ≤ (bd ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          refine Real.rpow_le_rpow (integral_nonneg fun g => by positivity) ?_ (by norm_num)
          calc _ ≤ ∫ _ : W.K, bd ^ (2 : ℝ) ∂W.μK :=
                integral_mono_of_nonneg (Eventually.of_forall fun g => by positivity) (integrable_const _)
                  (Eventually.of_forall fun g => Real.rpow_le_rpow (norm_nonneg _) (hz (o, g)) (by norm_num))
            _ = _ := by simp
      _ = bd := by rw [← Real.rpow_mul hbd0]; norm_num

end ArtinGaloisProofs.BiasLengthSymmetrySize

namespace ArtinGalois.MeanValueTheory
theorem biasPropertiesReduction_holds : ArtinGalois.MeanValueTheory.BiasPropertiesReduction := ArtinGaloisProofs.BiasLengthSymmetrySize.e71
end ArtinGalois.MeanValueTheory
