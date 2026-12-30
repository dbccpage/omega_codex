import Gln.ArtinConjecture.GaloisFields.LFunctions.KernelProducts.LargeMember
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LowProductMeanSteps
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.CutoffMomentBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ}
variable {NB : ℕ} {R : ℝ}

theorem e_cs (hmass : ∀ τ, 0 ≤ W.mass i τ) (f F : W.Pt i → ℂ) :
    ‖W.E i fun z => f z * F z‖ ^ 2 ≤
      ArtinGalois.A9.MassWeightedMean W i (fun z => ‖f z‖ ^ 2) * ArtinGalois.A9.MassWeightedMean W i (fun z => ‖F z‖ ^ 2) := by
  have h1 : ‖W.E i fun z => f z * F z‖ ≤ ∑ τ, (Real.sqrt (W.mass i τ) * ‖f (W.ev i τ)‖) *
      (Real.sqrt (W.mass i τ) * ‖F (W.ev i τ)‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmass τ)]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hmass τ)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
  unfold ArtinGalois.A9.MassWeightedMean
  congr 1 <;>
    exact Finset.sum_congr rfl fun τ _ => by rw [mul_pow, Real.sq_sqrt (hmass τ)]

theorem nrm_two (f : W.K → ℂ) : W.integralLpNorm 2 f = Real.sqrt (∫ g, ‖f g‖ ^ 2 ∂W.μK) := by
  simp only [TowerWithFamilies.integralLpNorm, Real.rpow_two, Real.sqrt_eq_rpow]

theorem norm_one_le_norm_two [IsProbabilityMeasure W.μK] {f : W.K → ℂ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ g, ‖f g‖ ≤ M) : W.integralLpNorm 1 f ≤ W.integralLpNorm 2 f := by
  have h1 : Integrable (fun g => ‖f g‖) W.μK :=
    Integrable.of_bound hf.norm.aestronglyMeasurable M (ae_of_all _ fun g => by simpa using hM g)
  have h2 : Integrable (fun g => ‖f g‖ ^ 2) W.μK :=
    Integrable.of_bound (hf.norm.pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM g) 2)
  set a := ∫ g, ‖f g‖ ∂W.μK
  have h3 : a ^ 2 ≤ ∫ g, ‖f g‖ ^ 2 ∂W.μK := by
    have h : 0 ≤ ∫ g, (‖f g‖ - a) ^ 2 ∂W.μK := integral_nonneg fun g => sq_nonneg _
    have e : (fun g => (‖f g‖ - a) ^ 2) = fun g => ‖f g‖ ^ 2 - (2 * a * ‖f g‖ - a ^ 2) := by
      funext g; ring
    have h4 : Integrable (fun g => 2 * a * ‖f g‖ - a ^ 2) W.μK := (h1.const_mul _).sub (integrable_const _)
    rw [e, integral_sub h2 h4,
      integral_sub (h1.const_mul _) (integrable_const _), integral_const_mul] at h
    simp at h
    nlinarith
  rw [nrm_two]
  simp only [TowerWithFamilies.integralLpNorm, Real.rpow_one, one_div_one]
  exact (Real.le_sqrt (integral_nonneg fun g => norm_nonneg _) (integral_nonneg fun g => by positivity)).2 h3

theorem g_sq (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hPt : ArtinGalois.MeanValueSeriesProperties.Point) (h52 : ArtinGalois.A6.ShortFunctionEstimate) (c : Consts) {e₃ : ℝ} (he₃ : 0 ≤ e₃) :
    ∃ N₀ : ℕ, ∀ (B : Base) (W : TowerWithFamilies B), N₀ ≤ W.N → W.Ax c → ∀ ε > (0 : ℝ), W.EventuallyWithUniformConstant fun i K =>
      ∀ g, g ∈ W.Len i ((W.T i ^ e₃) ^ 4) → W.nrm i 2 g ≤ 1 →
        ArtinGalois.A9.MassWeightedMean W i (fun z => ‖g z‖ ^ 2) ≤ (K * W.T i ^ ε) ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := h52 c (8 * e₃)
  refine ⟨N₀, fun B W hN hW ε hε => ?_⟩
  obtain ⟨K, T₀, hK, hi⟩ := hN₀ B W hN hW 1
  obtain ⟨Kl, hKl⟩ := hW.a3.l31 4 (by norm_num) (ε / (4 * e₃ + 1)) (by positivity)
  obtain ⟨hprob, hPW⟩ := hP B c W hW.pl hW.a3
  have := hprob
  refine ⟨1 + (1 + K * max Kl 0 ^ 2), max T₀ 2, by positivity, fun i hTi g hg hn => ?_⟩
  simp only [max_le_iff] at hTi
  have hT1 : 1 ≤ W.T i := by linarith
  have hT : 0 < W.T i := by linarith
  set l := (W.T i ^ e₃) ^ 4 with hl
  have hll : l = W.T i ^ (4 * e₃) := by
    rw [hl, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hT.le]; push_cast; ring_nf
  have hl1 : 1 ≤ l := hll ▸ Real.one_le_rpow hT1 (by positivity)
  obtain ⟨-, -, -, -, hLen, -⟩ := hPW i
  obtain ⟨hgm, ⟨Mg, hMg⟩, hgs, hgo, -, hgx⟩ := hLen l g hg
  obtain ⟨hmem, -, hnm⟩ := hgx l (star g) hgs
  obtain ⟨o₀, -, -, hpt⟩ := hPt B c W hW i
  have h4 : W.nrm i 4 g ≤ max Kl 0 * W.T i ^ ε := by
    rw [(hpt g).1 4]
    refine (hKl i l hl1 _ (hgo o₀)).trans ?_
    have h1 : W.integralLpNorm 1 (fun x => g (o₀, x)) ≤ 1 :=
      (norm_one_le_norm_two (hgm.comp measurable_prodMk_left) fun x => hMg (o₀, x)).trans ((hpt g).1 2 ▸ hn)
    have h2 : l ^ (ε / (4 * e₃ + 1)) ≤ W.T i ^ ε := by
      rw [hll, ← Real.rpow_mul hT.le]
      refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    refine (mul_le_mul (mul_le_mul (le_max_left Kl 0) h2 (by positivity) (le_max_right _ _)) h1
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)).trans_eq (mul_one _)
  have h4' : W.nrm i 4 (star g) = W.nrm i 4 g := by
    rw [(hpt (star g)).1 4, (hpt g).1 4]
    simp [TowerWithFamilies.integralLpNorm]
  have h40 : 0 ≤ W.nrm i 4 g := by
    rw [(hpt g).1 4]; exact Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hE := hi i hTi.1 (g * star g) (by
    rw [one_mul]
    have : l * l = W.T i ^ (8 * e₃) := by rw [hll, ← Real.rpow_add hT]; ring_nf
    exact this ▸ hmem)
  have hE0 : ‖W.E₀ i (g * star g)‖ ≤ 1 := by
    rw [(hpt (g * star g)).2.2.2]
    have e : ∀ x, (g * star g) (o₀, x) = ((‖g (o₀, x)‖ ^ 2 : ℝ) : ℂ) := fun x => by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [e, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (integral_nonneg fun _ => by positivity)]
    have := (hpt g).1 2 ▸ hn
    rw [nrm_two, Real.sqrt_le_one] at this
    exact this
  have hR : ArtinGalois.A9.MassWeightedMean W i (fun z => ‖g z‖ ^ 2) = (W.E i (g * star g)).re := by
    simp only [ArtinGalois.A9.MassWeightedMean, TowerWithFamilies.E, Complex.re_sum, Pi.mul_apply, Pi.star_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hX : W.X i ^ (-c.y / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hT1) (by
    have : 0 ≤ c.y := by unfold Consts.y Consts.ϑ; positivity
    linarith)
  have hX0 : 0 ≤ W.X i ^ (-c.y / 2) := Real.rpow_nonneg (pow_nonneg hT.le _) _
  have hn2 : W.nrm i 2 (g * star g) ≤ (max Kl 0 * W.T i ^ ε) ^ 2 := by
    refine hnm.trans ?_
    rw [h4', sq]
    exact mul_le_mul h4 h4 h40 (by positivity)
  have hd : ‖W.E i (g * star g) - W.E₀ i (g * star g)‖ ≤ K * (max Kl 0 * W.T i ^ ε) ^ 2 := by
    refine hE.trans ?_
    calc K * W.X i ^ (-c.y / 2) * W.nrm i 2 (g * star g)
        ≤ K * W.X i ^ (-c.y / 2) * (max Kl 0 * W.T i ^ ε) ^ 2 := by gcongr
      _ ≤ K * 1 * (max Kl 0 * W.T i ^ ε) ^ 2 := by gcongr
      _ = _ := by rw [mul_one]
  have hTe : 1 ≤ W.T i ^ ε := Real.one_le_rpow hT1 hε.le
  calc ArtinGalois.A9.MassWeightedMean W i (fun z => ‖g z‖ ^ 2) ≤ ‖W.E i (g * star g)‖ := hR ▸ Complex.re_le_norm _
    _ ≤ 1 + K * (max Kl 0 * W.T i ^ ε) ^ 2 := by
        linarith [norm_le_norm_add_norm_sub' (W.E i (g * star g)) (W.E₀ i (g * star g))]
    _ ≤ (1 + K * max Kl 0 ^ 2) * (W.T i ^ ε) ^ 2 := by nlinarith [one_le_pow₀ hTe (n := 2)]
    _ ≤ _ := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [mul_nonneg hK.le (sq_nonneg (max Kl 0))]

end ArtinGaloisProofs.LowProductMeanSteps
