import Gln.ArtinConjecture.GaloisFields.LFunctions.BiasBounds.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.SquareSummability
import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.TameData
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.WeightedCoefficientSums
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LowProductMeanSteps
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base} {W : TowerWithFamilies B} {c : Consts}

theorem beta_sup (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hE : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hTr : ArtinGalois.MeanValueSeriesProperties.Triv) (hC : ArtinGalois.MeanValueIntermediateSteps.LengthTruncationCompatibility)
    {Cm : ℝ} (hm : W.EventuallyWithUniformConstant fun i K => ∀ σ : ℝ, W.ι i ≤ σ → σ ≤ 2 * c.y → ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ) (r : ℕ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ ∧ |ξ.2.im| ≤ 3 * W.H c i) →
        ‖Φ cf‖ ≤ b ∧ (rkL cf < r → Φ cf = 0)) →
      ‖W.nu c i σ Φ‖ ≤ K * W.T i ^ Cm * W.X i ^ (-(r : ℝ) * σ) * b) (ax : W.Ax c) {e₂ : ℝ} (he₂ : 0 ≤ e₂) :
    ∃ K, 0 ≤ K ∧ ∃ T₀, ∀ i, T₀ ≤ W.T i → ∀ p z, ‖ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ ≤ K * W.T i ^ (Cm + 3 * e₂) := by
  obtain ⟨Km, Tm, hKm, hm⟩ := hm
  obtain ⟨Kc, hKc, hcut⟩ := ArtinGaloisProofs.BiasLengthSymmetrySize.norm_cutV_le hM hE hP hTr ax hC
  obtain ⟨Kb, hKb, hJ⟩ := ArtinGaloisProofs.NonemptyConfigurationTerms.configuration_data_bound_and_summable ax hM
  have hθ := ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c
  refine ⟨Km * (2 * Kb * c.R * Kc), by positivity, max Tm (Real.exp (max 1 (max (1 / c.y) 1))), fun i hTi p z => ?_⟩
  simp only [max_le_iff] at hTi
  obtain ⟨hTm, hTe⟩ := hTi
  have hT0 : 0 < W.T i := by linarith [ax.T1 i]
  have hl := (Real.le_log_iff_exp_le hT0).2 hTe
  simp only [max_le_iff] at hl
  have hL0 : 0 < W.𝓛 i := by unfold TowerWithFamilies.𝓛; linarith [hl.1]
  have hy : 0 < c.y := by unfold Consts.y; positivity
  have hι0 : 0 < W.ι i := one_div_pos.2 hL0
  have hιy : W.ι i ≤ c.y := by
    rw [TowerWithFamilies.ι, div_le_iff₀ hL0]
    have := hl.2.1
    rw [div_le_iff₀ hy] at this
    unfold TowerWithFamilies.𝓛
    linarith
  have hι1 : W.ι i ≤ 1 := by
    rw [TowerWithFamilies.ι, div_le_iff₀ hL0]; unfold TowerWithFamilies.𝓛; linarith [hl.1]
  have hY : 1 ≤ W.T i ^ e₂ := Real.one_le_rpow (by linarith [ax.T1 i]) he₂
  simp only [ArtinGalois.LabelledConfigurationBounds.β]
  split
  · set b₀ : ℝ := 2 * Kb * c.R * (Kc * (W.T i ^ e₂) ^ (3 : ℝ)) with hb₀
    have hb : 0 ≤ b₀ := by positivity
    have h := hm i hTm (W.ι i) le_rfl (by linarith) (fun cf => if cf.length ≤ c.R then
        W.J cf (bar p) * ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf (W.T i ^ e₂) z else 0) b₀ 0 fun cf hcf =>
      ⟨by
        split
        · next hl =>
          have hr : ∀ ξ ∈ cf, B.rank ξ.1 ≤ c.R ∧ ξ.2.re = W.ι i := fun ξ hξ => ⟨(hcf ξ hξ).1.1, (hcf ξ hξ).2.1⟩
          have h1 := (hJ i (W.ι i) (W.ι i + 1) cf hι0.le hιy (by linarith) hr).1 (bar p)
          have hn : (1 : ℝ) ≤ nm (bar p) := by
            exact_mod_cast le_trans one_le_two ((hM B.toPlaces ax.pl).1 (bar p)).2.2.2
          rw [norm_mul]
          refine mul_le_mul (h1.trans ?_) (hcut i cf _ z hY hl fun ξ hξ => ⟨(hcf ξ hξ).1, by
            rw [(hcf ξ hξ).2.1, abs_of_pos hι0]; exact hι1⟩) (norm_nonneg _) (by positivity)
          calc 2 * Kb * (cf.length : ℝ) * (nm (bar p) : ℝ) ^ (-c.ϑ / 2) ≤ 2 * Kb * c.R * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity))
                  (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)) (by positivity) (by positivity)
            _ = _ := mul_one _
        · simpa using hb, fun h => absurd h (Nat.not_lt_zero _)⟩
    rw [ArtinGaloisProofs.BiasLengthSymmetrySize.nu_congr ax i _ _ (fun cf => W.J cf (bar p) * ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf (W.T i ^ e₂) z)
      (fun k π t hk => by simp [hk])] at h
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] at h
    refine h.trans (le_of_eq ?_)
    rw [hb₀, Real.rpow_add hT0, ← Real.rpow_mul hT0.le, mul_comm e₂ 3]
    ring
  · rw [norm_zero]; positivity

theorem series_bd (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (B' : Places) (hB : B'.HasBoundedNormMultiplicity) {K₁ m : ℝ} (hK₁ : 0 ≤ K₁) (hm : 0 ≤ m) :
    ∃ K, 0 ≤ K ∧ ∀ (l : B'.P → ℂ) (Y : ℝ) (s : Finset (B'.P →₀ ℕ)), 1 ≤ Y → (∀ p, ‖l p‖ ≤ m * nm p) →
      (∀ μ ∈ s, (len μ : ℝ) ≤ Y) →
      ∑ μ ∈ s, ‖mono (fun _ : B'.P => (K₁ : ℂ)) μ‖ * ‖MvPowerSeries.coeff μ (QuadraticExpSeries l)‖ ≤ K * Y ^ (3 : ℕ) := by
  obtain ⟨hbar, -, hsum, hlen, hsh, -, -, -⟩ := hM B' hB
  have hS := hsum 2 (by norm_num)
  set S := ∑' p : B'.P, (nm p : ℝ) ^ (-(2 : ℝ))
  set a : B'.P → ℂ := fun _ => (K₁ : ℂ) with had
  set b : B'.P → ℂ := sh a ((3 : ℝ) : ℂ) with hbdef
  have hn : ∀ p : B'.P, (1 : ℝ) ≤ nm p := fun p => by exact_mod_cast le_trans one_le_two (hbar p).2.2.2
  have hb : ∀ p, ‖b p‖ = K₁ * (nm p : ℝ) ^ (-(3 : ℝ)) := fun p => by
    have hp : (0 : ℝ) < nm p := by linarith [hn p]
    have e : ((nm p : ℂ)) = ((nm p : ℝ) : ℂ) := by norm_cast
    simp only [hbdef, sh, had, norm_mul]
    rw [e, Complex.norm_cpow_eq_rpow_re_of_pos hp]
    simp [abs_of_nonneg hK₁]
  let w := fun μ : B'.P →₀ ℕ => ‖mono b μ‖
  have hwm : ∀ μ ν, w (μ + ν) = w μ * w ν := fun μ ν => by simp only [w, (hlen μ ν).2.2 b, norm_mul]
  have hw0 : ∀ μ, 0 ≤ w μ := fun μ => norm_nonneg _
  have hw1 : w 0 = 1 := by simp [w, mono]
  have hws : ∀ p, w (Finsupp.single p 1) = ‖b p‖ := fun p => by simp [w, mono, Finsupp.prod_single_index]
  refine ⟨Real.exp (K₁ * m * S + 1 / 2 * (K₁ * K₁ * S)), (Real.exp_pos _).le, fun l Y s hY hl hs => ?_⟩
  have hq : ∀ p : B'.P, (nm p : ℝ) ^ (-(3 : ℝ)) * nm p = (nm p : ℝ) ^ (-(2 : ℝ)) := fun p => by
    rw [← Real.rpow_add_one (by linarith [hn p])]; norm_num
  have h1 : ArtinGaloisProofs.A6Triv.Bd w (lin l) (K₁ * m * S) := by
    have hle : ∀ p, w (Finsupp.single p 1) * ‖l p‖ ≤ K₁ * m * (nm p : ℝ) ^ (-(2 : ℝ)) := fun p => by
      rw [hws, hb, ← hq p]
      calc K₁ * (nm p : ℝ) ^ (-(3 : ℝ)) * ‖l p‖ ≤ K₁ * (nm p : ℝ) ^ (-(3 : ℝ)) * (m * nm p) :=
            mul_le_mul_of_nonneg_left (hl p) (by positivity)
        _ = _ := by ring
    have hs' : Summable fun p => w (Finsupp.single p 1) * ‖l p‖ :=
      (hS.mul_left _).of_nonneg_of_le (fun p => mul_nonneg (hw0 _) (norm_nonneg _)) hle
    intro t
    refine le_trans (Finset.sum_le_sum fun μ _ => ?_)
      ((ArtinGaloisProofs.A6Triv.bd_shape w hw0 (fun p => Finsupp.single p 1) (fun p => ‖l p‖) (fun p => norm_nonneg _) hs' t).trans
        ((hs'.tsum_le_tsum hle (hS.mul_left _)).trans_eq tsum_mul_left))
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))) (hw0 μ)
    split <;> simp
  have h2 : ArtinGaloisProofs.A6Triv.Bd w (quad (B := B') (R := ℂ)) (K₁ * K₁ * S) := by
    let e := fun p : B'.P => Finsupp.single p 1 + Finsupp.single (bar p) 1
    have hle : ∀ p, w (e p) * 1 ≤ K₁ * K₁ * (nm p : ℝ) ^ (-(2 : ℝ)) := fun p => by
      simp only [e, hwm, hws, mul_one, hb]
      calc K₁ * (nm p : ℝ) ^ (-(3 : ℝ)) * (K₁ * (nm (bar p) : ℝ) ^ (-(3 : ℝ)))
          ≤ K₁ * (nm p : ℝ) ^ (-(2 : ℝ)) * (K₁ * 1) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hn p) (by norm_num)) hK₁)
              (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (hn _) (by norm_num)) hK₁)
              (by positivity) (by positivity)
        _ = _ := by ring
    have hs' : Summable fun p => w (e p) * (1 : ℝ) :=
      (hS.mul_left _).of_nonneg_of_le (fun p => mul_nonneg (hw0 _) zero_le_one) hle
    intro t
    refine le_trans (Finset.sum_le_sum fun μ _ => ?_)
      ((ArtinGaloisProofs.A6Triv.bd_shape w hw0 e (fun _ => 1) (fun _ => zero_le_one) hs' t).trans
        ((hs'.tsum_le_tsum hle (hS.mul_left _)).trans_eq tsum_mul_left))
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))) (hw0 μ)
    split <;> simp
  have hV : ArtinGaloisProofs.A6Triv.Bd w (QuadraticExpSeries l) (Real.exp (K₁ * m * S + 1 / 2 * (K₁ * K₁ * S))) := by
    refine ArtinGaloisProofs.A6Triv.Bd.exp hwm hw0 hw1 fun t => ?_
    calc _ ≤ ∑ μ ∈ t, (w μ * ‖MvPowerSeries.coeff μ (lin l)‖ +
          1 / 2 * (w μ * ‖MvPowerSeries.coeff μ (quad (B := B') (R := ℂ))‖)) := by
          refine Finset.sum_le_sum fun μ _ => ?_
          refine (mul_le_mul_of_nonneg_left (le_of_eq_of_le (by rw [map_sub]) (norm_sub_le _ _)) (hw0 μ)).trans_eq ?_
          rw [map_smul, norm_smul]; norm_num; ring
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; gcongr
          exacts [h1 t, h2 t]
  calc _ ≤ ∑ μ ∈ s, Y ^ (3 : ℕ) * (w μ * ‖MvPowerSeries.coeff μ (QuadraticExpSeries l)‖) := by
        refine Finset.sum_le_sum fun μ hμ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hl1 : (1 : ℝ) ≤ len μ := by exact_mod_cast (hlen μ μ).2.1
        have hp : (0 : ℝ) < len μ := by linarith
        have e : ((len μ : ℂ)) = ((len μ : ℝ) : ℂ) := by norm_cast
        simp only [w, hbdef, hsh μ a ((3 : ℝ) : ℂ), norm_mul]
        rw [e, Complex.norm_cpow_eq_rpow_re_of_pos hp]
        have h : (len μ : ℝ) ^ (3 : ℕ) ≤ Y ^ (3 : ℕ) := pow_le_pow_left₀ hp.le (hs μ hμ) _
        have hr : (-((3 : ℝ) : ℂ)).re = -(3 : ℝ) := by simp
        rw [hr, Real.rpow_neg hp.le, show (len μ : ℝ) ^ (3 : ℝ) = (len μ : ℝ) ^ (3 : ℕ) from Real.rpow_natCast _ 3]
        calc ‖mono a μ‖ = (len μ : ℝ) ^ (3 : ℕ) * (‖mono a μ‖ * ((len μ : ℝ) ^ (3 : ℕ))⁻¹) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
        rw [← Finset.mul_sum, mul_comm]
        exact mul_le_mul_of_nonneg_right (hV s) (by positivity)

end ArtinGaloisProofs.LowProductMeanSteps
