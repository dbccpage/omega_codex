import Gln.ArtinConjecture.GaloisFields.LFunctions.BiasBounds.TruncatedSeriesBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BiasLengthSymmetrySize
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

theorem continuousOnLine_J_mul_cutV (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (hC : ArtinGalois.MeanValueIntermediateSteps.LengthTruncationCompatibility) (i : W.Fam) (σ : ℝ) {Y : ℝ} (hY : 0 < Y)
    (q : B.P) (z : W.Pt i) : ArtinGalois.MeanValueSeriesProperties.ContinuousOnLine W c i σ fun cf => W.J cf q * ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf Y z := by
  intro k π hπ
  simp only [cutV_eq_sum hM ax hC i _ hY, Finset.mul_sum, ← mul_assoc]
  exact continuous_finsetSum _ fun μ _ => (cc_line hM ax i σ Y μ q k π hπ).mul continuous_const

theorem beta_mem (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (ax : W.Ax c) (hC : ArtinGalois.MeanValueIntermediateSteps.LengthTruncationCompatibility) (i : W.Fam) (e₂ : ℝ)
    (hi : W.ι i ≤ 2 * c.y) (hi0 : 0 < W.ι i) {l : ℝ} (hl : 3 * W.T i ^ e₂ ≤ l) (p : B.P) :
    ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p ∈ W.Len i l := by
  set Y := W.T i ^ e₂
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith [ax.T1 i]) _
  by_cases hp : W.X i ^ (1 / 2 : ℝ) < nm p
  · have e : ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p = ∑ μ ∈ short hM ax Y,
        W.nu c i (W.ι i) (fun cf => W.J cf (bar p) * cc W cf Y μ) • MvPowerSeries.coeff μ (W.V i) := by
      funext z
      rw [ArtinGalois.LabelledConfigurationBounds.β, if_pos hp, Finset.sum_apply]
      rw [show W.T i ^ e₂ = Y from rfl]
      simp only [cutV_eq_sum hM ax hC i _ hY, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      rw [show (fun cf => ∑ μ ∈ short hM ax Y, W.J cf (bar p) * (cc W cf Y μ * MvPowerSeries.coeff μ (W.V i) z)) =
        fun cf => ∑ μ ∈ short hM ax Y, MvPowerSeries.coeff μ (W.V i) z * (W.J cf (bar p) * cc W cf Y μ) from
          funext fun cf => Finset.sum_congr rfl fun μ _ => by ring,
        nu_sum ax i hi0 hi _ _ _ fun μ _ => cc_line hM ax i _ Y μ (bar p)]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
    rw [e]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    by_cases hS : ∀ q ∈ μ.support, pl q ∉ W.S
    · refine Submodule.smul_mem _ _ (((hP B c W ax.pl ax.a3).2 i).2.1 ?_ (coeff_len hP ax i μ hS))
      simp only [short, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hμ
      linarith
    · push Not at hS
      obtain ⟨q, hq, hqS⟩ := hS
      have : W.nu c i (W.ι i) (fun cf => W.J cf (bar p) * cc W cf Y μ) = 0 := by
        simp [ArtinGaloisProofs.ConfigMeasureFubini.nu_eq ax, cc, mono_S _ μ hq hqS]
      simp [this]
  · have : ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p = 0 := funext fun z => by rw [ArtinGalois.LabelledConfigurationBounds.β, if_neg hp]; rfl
    rw [this]
    exact Submodule.zero_mem _

theorem beta_bar (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hE : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hS : ArtinGalois.A6.Symm) (ax : W.Ax c)
    (hC : ArtinGalois.MeanValueIntermediateSteps.LengthTruncationCompatibility) (i : W.Fam) (e₂ : ℝ) (hi : W.ι i ≤ 2 * c.y) (hi0 : 0 < W.ι i) (p : B.P) :
    ArtinGalois.LabelledConfigurationBounds.β W c i e₂ (bar p) = star (ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p) := by
  obtain ⟨hb, hn, -, -⟩ := (hM B.toPlaces ax.pl).1 p
  funext z
  simp only [Pi.star_apply, ArtinGalois.LabelledConfigurationBounds.β, hn, hb]
  split
  · have hY : 0 < W.T i ^ e₂ := Real.rpow_pos_of_pos (by linarith [ax.T1 i]) _
    rw [← starRingEnd_apply, conj_nu hS ax i hi0 hi]
    congr 1
    funext cf
    have e : (cf.map cj).map cj = cf := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id cf]
      exact List.map_congr_left fun ξ _ => by simp [cj, (ax.a4.star ξ.1).1]
    rw [map_mul, conj_cutV hM hE hP ax hC i _ hY, e, J_map_conj hM ax, hb, Complex.conj_conj]
  · simp

theorem X_pow_iota (ax : W.Ax c) (i : W.Fam) (k : ℝ) : W.X i ^ (k * W.ι i) = Real.exp (k * W.N) := by
  have hT : 1 < W.T i := by linarith [ax.T1 i]
  have hL : Real.log (W.T i) ≠ 0 := (Real.log_pos hT).ne'
  have hX : 0 < W.X i := by unfold TowerWithFamilies.X; positivity
  rw [Real.rpow_def_of_pos hX]
  congr 1
  simp only [TowerWithFamilies.X, TowerWithFamilies.ι, TowerWithFamilies.𝓛, Real.log_pow]
  field_simp

theorem shift_le (ax : W.Ax c) (i : W.Fam) {n : ℝ} (hn : W.X i ^ (1 / 2 : ℝ) < n) {r : ℝ}
    (hr : 2 * W.ι i ≤ r ∨ (0 ≤ r ∧ n ≤ W.X i ^ c.A)) :
    n ^ (-r) ≤ (Real.exp W.N + Real.exp (2 * c.A * W.N)) * W.X i ^ (-r / 2) * n ^ (-(2 * W.ι i)) := by
  have hT : 1 < W.T i := by linarith [ax.T1 i]
  have hX : 0 < W.X i := by unfold TowerWithFamilies.X; positivity
  have hX2 : 0 < W.X i ^ (1 / 2 : ℝ) := by positivity
  have hn0 : 0 < n := hX2.trans hn
  have hι : 0 ≤ W.ι i := (one_div_pos.2 (Real.log_pos hT)).le
  have hN := Real.exp_pos (W.N : ℝ)
  have hA := Real.exp_pos (2 * c.A * W.N : ℝ)
  rcases hr with hr | ⟨hr, hA'⟩
  · calc n ^ (-r) = n ^ (-(r - 2 * W.ι i)) * n ^ (-(2 * W.ι i)) := by rw [← Real.rpow_add hn0]; ring_nf
      _ ≤ (W.X i ^ (1 / 2 : ℝ)) ^ (-(r - 2 * W.ι i)) * n ^ (-(2 * W.ι i)) := by
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hX2 hn.le (by linarith)) (by positivity)
      _ = W.X i ^ (1 * W.ι i) * W.X i ^ (-r / 2) * n ^ (-(2 * W.ι i)) := by
          rw [← Real.rpow_mul hX.le, ← Real.rpow_add hX]; ring_nf
      _ ≤ _ := by
          rw [X_pow_iota ax, one_mul]
          gcongr
          linarith
  · have h1 : n ^ (2 * W.ι i) ≤ Real.exp (2 * c.A * W.N) := by
      calc n ^ (2 * W.ι i) ≤ (W.X i ^ c.A) ^ (2 * W.ι i) := Real.rpow_le_rpow hn0.le hA' (by linarith)
        _ = W.X i ^ ((2 * c.A : ℝ) * W.ι i) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]; ring_nf
        _ = _ := X_pow_iota ax i _
    calc n ^ (-r) ≤ (W.X i ^ (1 / 2 : ℝ)) ^ (-r) := Real.rpow_le_rpow_of_nonpos hX2 hn.le (by linarith)
      _ = 1 * W.X i ^ (-r / 2) := by rw [← Real.rpow_mul hX.le]; ring_nf
      _ = (n ^ (2 * W.ι i) * n ^ (-(2 * W.ι i))) * W.X i ^ (-r / 2) := by
          rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
      _ ≤ ((Real.exp W.N + Real.exp (2 * c.A * W.N)) * n ^ (-(2 * W.ι i))) * W.X i ^ (-r / 2) := by
          gcongr
          linarith
      _ = _ := by ring

theorem sum_pair (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (a : B.P → ℂ) (x L : ℝ) (hx : 0 ≤ x) (s : Finset B.P)
    (hs : Summable fun p => ‖sh a x p‖ ^ 2) (ha : nsq (sh a x) ≤ L) (π : B.Form) (z : ℂ) (hz : |z.re| ≤ 2 * x)
    (hπ : ∀ ρ ∈ [π, B.star π], Summable (fun p => ‖sh (W.dat ρ) x p‖ ^ 2) ∧ nsq (sh (W.dat ρ) x) ≤ L) :
    ∑ p ∈ s, ‖a p‖ * (nm p : ℝ) ^ (-(4 * x)) * ‖W.chg (π, z) (bar p)‖ ≤ 2 * L := by
  have hm := (hM B.toPlaces ax.pl).1
  obtain ⟨s1, n1⟩ := hπ π (by simp)
  obtain ⟨s2, n2⟩ := hπ (B.star π) (by simp)
  have inj : Function.Injective (bar (B := B.toPlaces)) := fun p q h => by rw [← (hm p).1, h, (hm q).1]
  have key : ∀ (f : B.P → ℂ), Summable (fun p => ‖sh f x p‖ ^ 2) →
      ∑ p ∈ s, ‖sh f x (bar p)‖ ^ 2 ≤ nsq (sh f x) := by
    intro f hf
    rw [← Finset.sum_image (f := fun p => ‖sh f x p‖ ^ 2) inj.injOn]
    exact hf.sum_le_tsum _ fun p _ => by positivity
  calc _ ≤ ∑ p ∈ s, (‖sh a x p‖ ^ 2 + (‖sh (W.dat (B.star π)) x (bar p)‖ ^ 2 + ‖sh (W.dat π) x (bar p)‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hp0 : 0 < nm p := by linarith [(hm p).2.2.2]
        have hp1 : (1 : ℝ) ≤ nm p := by exact_mod_cast hp0
        simp only [TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, Pi.sub_apply, sh, (hm p).2.1, norm_mul,
          Complex.norm_natCast_cpow_of_pos hp0, Complex.neg_re, Complex.ofReal_re, neg_neg]
        have a0 := norm_nonneg (a p)
        have d0 := norm_nonneg (W.dat (B.star π) (bar p))
        have d1 := norm_nonneg (W.dat π (bar p))
        have e : (nm p : ℝ) ^ (-(4 * x)) * (nm p : ℝ) ^ (2 * x) = (nm p : ℝ) ^ (-x) * (nm p : ℝ) ^ (-x) := by
          rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; ring_nf
        have b1 : (nm p : ℝ) ^ z.re ≤ (nm p : ℝ) ^ (2 * x) := Real.rpow_le_rpow_of_exponent_le hp1 (abs_le.1 hz).2
        have b2 : (nm p : ℝ) ^ (-z.re) ≤ (nm p : ℝ) ^ (2 * x) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [(abs_le.1 hz).1])
        refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
        simp only [norm_mul, Complex.norm_natCast_cpow_of_pos hp0, Complex.neg_re]
        calc ‖a p‖ * (nm p : ℝ) ^ (-(4 * x)) *
              (‖W.dat (B.star π) (bar p)‖ * (nm p : ℝ) ^ z.re + ‖W.dat π (bar p)‖ * (nm p : ℝ) ^ (-z.re))
            ≤ ‖a p‖ * (nm p : ℝ) ^ (-(4 * x)) *
              (‖W.dat (B.star π) (bar p)‖ * (nm p : ℝ) ^ (2 * x) + ‖W.dat π (bar p)‖ * (nm p : ℝ) ^ (2 * x)) := by gcongr
          _ = (‖a p‖ * (nm p : ℝ) ^ (-x)) * (‖W.dat (B.star π) (bar p)‖ * (nm p : ℝ) ^ (-x)) +
              (‖a p‖ * (nm p : ℝ) ^ (-x)) * (‖W.dat π (bar p)‖ * (nm p : ℝ) ^ (-x)) := by
              linear_combination (‖a p‖ * (‖W.dat (B.star π) (bar p)‖ + ‖W.dat π (bar p)‖)) * e
          _ ≤ _ := by
              nlinarith [sq_nonneg (‖a p‖ * (nm p : ℝ) ^ (-x) - ‖W.dat (B.star π) (bar p)‖ * (nm p : ℝ) ^ (-x)),
                sq_nonneg (‖a p‖ * (nm p : ℝ) ^ (-x) - ‖W.dat π (bar p)‖ * (nm p : ℝ) ^ (-x))]
    _ ≤ 2 * L := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
        have h0 := (hs.sum_le_tsum s fun p _ => by positivity).trans ha
        have h1 := (key _ s2).trans n2
        have h2 := (key _ s1).trans n1
        linarith

end ArtinGaloisProofs.BiasLengthSymmetrySize
