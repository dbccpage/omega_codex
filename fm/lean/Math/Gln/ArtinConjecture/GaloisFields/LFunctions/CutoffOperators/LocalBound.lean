import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.ExponentialFactorBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.AbstractInequality
import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.NumericalEstimate
set_option autoImplicit false
open MeasureTheory Complex Real
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

lemma bounds_of_mem_II (t : ℤ) (ht : t ∈ DyadicIntegerInterval W i) : W.T i ≤ t ∧ (t : ℝ) ≤ 2 * W.T i := by
  unfold DyadicIntegerInterval at ht
  rw [Finset.mem_Icc] at ht
  exact ⟨(Int.ceil_le.mp ht.1), Int.le_floor.mp ht.2⟩

lemma abs_gp_im_le (t k : ℤ) (ht : t ∈ DyadicIntegerInterval W i) (hk : |(k : ℝ)| ≤ ng W i * W.T i ^ ε₁ B) (hn : 1 ≤ ng W i)
    (hTε : W.T i ^ ε₁ B ≤ W.T i) (hT : 0 ≤ W.T i) : |(gp W i t k).im| ≤ 4 * W.T i := by
  have h1 := bounds_of_mem_II W i t ht
  have hn' : (0 : ℝ) < ng W i := by exact_mod_cast hn
  have hq : |(k : ℝ) / ng W i| ≤ W.T i ^ ε₁ B := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hn']; linarith
  simp only [gp, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add, add_zero]
  calc |(t : ℝ) + k / ng W i| ≤ |(t : ℝ)| + |(k : ℝ) / ng W i| := abs_add_le _ _
    _ ≤ 2 * W.T i + W.T i := by
        rw [abs_of_nonneg (by linarith [h1.1])]; linarith
    _ ≤ 4 * W.T i := by linarith

lemma le_two_mul_one_add_pow_three (β : ℝ) (h : 0 ≤ β) : β ≤ 2 * (1 + β) ^ 3 ∧ β * β ≤ 2 * (1 + β) ^ 3 ∧
    β * β ^ 2 ≤ 2 * (1 + β) ^ 3 ∧ (β + β) * β ≤ 2 * (1 + β) ^ 3 := by
  refine ⟨by nlinarith [sq_nonneg β, pow_nonneg h 3], by nlinarith [sq_nonneg β, pow_nonneg h 3],
    by nlinarith [sq_nonneg β, pow_nonneg h 3], by nlinarith [sq_nonneg β, pow_nonneg h 3]⟩

set_option maxHeartbeats 800000 in
theorem local_bound (c : Consts) (e₂ e₄ C'' : ℝ) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form)
    (η : Fin h → ℝ → ℂ) (j : ℤ) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hA : B.toPlaces.HasBoundedNormMultiplicity) (hG : Grid)
    (τ : W.Mem i) (l : ℤ → ℝ) (P : ℤ → ℤ → ℂ) (hN : Nice W c i vdm ψ η j e₂ e₄ C'' (W.ev i τ) l P)
    (K9 M : ℝ) (hK9 : 0 ≤ K9)
    (hE91 : ∀ u : ℂ, u.re = σ W → |u.im| ≤ 4 * W.T i →
      ‖ss W.S vdm h ψ η j * CutoffExpSeriesValue W c i e₂ (aa B) u (W.ev i τ) + op (ηP W i (aa B)) (fun v =>
        (CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) v (W.ev i τ) + CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηhi W i) v (W.ev i τ)) *
          CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) v (W.ev i τ)) u‖ ≤ K9 * W.X i ^ (-M))
    (hE92 : ∀ x : ℕ, x ≤ 3 * aa B + 4 → ∀ u : ℂ, u.re = σ W → |u.im| ≤ 4 * W.T i →
      ‖CutoffExpSeriesValue W c i e₂ x u (W.ev i τ) - op (ηP W i x) (fun v => act W i (ηP W i (x + 1)) (V0i W c i e₂) v (W.ev i τ) *
        op (ηP W i (aa B - 1)) (fun v' => act W i (ηP W i (aa B)) (V0 W c i e₂) v' (W.ev i τ) *
          CutoffExpSeriesValue W c i e₂ (aa B) v' (W.ev i τ)) v) u‖ ≤ K9 * W.X i ^ (-M))
    (Kc Cc : ℝ) (hKc : 0 ≤ Kc)
    (hCr : ∀ x : ℕ, x ≤ 3 * aa B + 5 → ∀ Φ ∈ [V0 W c i e₂, V0i W c i e₂, BiasedQuadraticExpSeries W c i e₂],
      ExpSum (σ W) (A₁ B * lX W i) (Kc * W.X i ^ Cc) fun u => act W i (ηP W i x) Φ u (W.ev i τ))
    (hCr2 : ∀ ζ ∈ [ηlo W i, ηhi W i], ExpSum (σ W) (A₁ B * lX W i) (Kc * W.X i ^ Cc)
      fun u => CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ ζ u (W.ev i τ))
    (Ksh Csh : ℝ) (hKsh : 0 ≤ Ksh)
    (hSh : ∀ x : ℕ, x ≤ A₁ B → ∀ u : ℂ, u.re = σ W → ∀ z z' : W.Pt i,
      ‖act W i (ηP W i x) (powerSeriesExp (lin fun p _ => β W c i e₂ p z - β W c i e₂ p z')) u z‖ ≤ Ksh * W.T i ^ Csh)
    (L : ℕ) (Cκ : ℝ) (hCκ0 : 0 ≤ Cκ)
    (hCκ : ∀ (n : ℕ), 1 ≤ n → ∀ a₁ c₁ a₂ c₂ : ℝ, 1 ≤ a₁ → a₁ ≤ 4 → 1 ≤ a₂ → a₂ ≤ 4 →
      -c₁ / a₁ ≤ c₂ / a₂ → Summable (fun m => ‖kap (complexSmoothBump a₁ c₁ a₂ c₂) n m‖ * PolynomialGrowthWeight n L m) ∧
        ∑' m, ‖kap (complexSmoothBump a₁ c₁ a₂ c₂) n m‖ * PolynomialGrowthWeight n L m ≤ Cκ * (c₂ / a₂ + c₁ / a₁) * n)
    (hn : 1 ≤ ng W i) (hl : 1 ≤ lX W i)
    (hfreq : 3 * ((A₁ B : ℝ) * lX W i) + 10 * (aa B : ℝ) * lX W i + 10 < π * ng W i)
    (hT : 1 ≤ W.T i) (hε0 : 0 < ε₁ B) (hε : ε₁ B ≤ 1 / 60)
    (hw : 2 ≤ W.T i ^ (ε₁ B / 10))
    (hSw : max 1 (Cκ * (2 + (3 * aa B + 4) * lX W i) * ng W i) ≤ W.T i ^ (ε₁ B / 10))
    (h1 : W.T i ^ (1 - C'') * (Ksh * W.T i ^ Csh) * (W.T i ^ (ε₁ B / 10)) ^ 200 ≤ 1)
    (h2 : W.T i * (W.T i ^ (1 - C'') * (Ksh * W.T i ^ Csh)) * (W.T i ^ (ε₁ B / 10)) ^ 200 ≤ 1)
    (h3 : W.T i ^ 2 / W.X i * (W.T i ^ (ε₁ B / 10)) ^ 200 ≤ 1)
    (h4 : W.T i * (W.T i ^ 2 / W.X i) * (W.T i ^ (ε₁ B / 10)) ^ 200 ≤ 1)
    (h5 : Real.sqrt (DyadicIntegerInterval W i).card * (2 * (1 + Real.exp (A₁ B * lX W i * |σ W|) * (Kc * W.X i ^ Cc)) ^ 3) *
      (W.T i ^ (3 * ε₁ B) + 1) / (1 + (ng W i * W.T i ^ ε₁ B) / ng W i) ^ L * (W.T i ^ (ε₁ B / 10)) ^ 200 ≤ 1)
    (h6 : W.T i * (Real.sqrt (DyadicIntegerInterval W i).card * (2 * (1 + Real.exp (A₁ B * lX W i * |σ W|) * (Kc * W.X i ^ Cc)) ^ 3) *
      (W.T i ^ (3 * ε₁ B) + 1) / (1 + (ng W i * W.T i ^ ε₁ B) / ng W i) ^ L) * (W.T i ^ (ε₁ B / 10)) ^ 200 ≤ 1)
    (h7 : Real.sqrt (DyadicIntegerInterval W i).card * (K9 * W.X i ^ (-M)) * (W.T i ^ (ε₁ B / 10)) ^ 200 ≤ 1) :
    ‖ss W.S vdm h ψ η j‖ * (W.T i ^ (ε₁ B / 10)) ^ 10 ≤ 180 := by
  set z := W.ev i τ with hz
  set T := W.T i with hTdef
  set ε := ε₁ B with hεdef
  set w := T ^ (ε / 10) with hwdef
  obtain ⟨hl01, ⟨t₀, ht₀, hl0⟩, hHS, hK⟩ := hN
  have hT0 : 0 < T := by linarith
  have hTε : T ^ ε ≤ T := by
    calc T ^ ε ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      _ = T := Real.rpow_one T
  have hwp : ∀ k : ℕ, w ^ k = T ^ (ε / 10 * k) := by
    intro k; rw [hwdef, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
  have hw10 : w ^ 10 = T ^ ε := by rw [hwp]; congr 1; push_cast; ring
  have hw30 : w ^ 30 = T ^ (3 * ε) := by rw [hwp]; congr 1; push_cast; ring
  have hw60 : w ^ 60 = T ^ (6 * ε) := by rw [hwp]; congr 1; push_cast; ring
  have hp3 : Real.sqrt (HS (DyadicIntegerInterval W i) P) ≤ T ^ (3 * ε) := by
    have e : T ^ (3 * ε) = Real.sqrt (T ^ (6 * ε)) := by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← Real.rpow_add hT0]; ring_nf
    rw [e]; exact Real.sqrt_le_sqrt hHS
  set β₀ := Real.exp (A₁ B * lX W i * |σ W|) * (Kc * W.X i ^ Cc) with hβ₀
  have hX0 : 0 < W.X i := by unfold TowerWithFamilies.X; positivity
  have hβ0 : 0 ≤ β₀ := by positivity
  have hv : ∀ x : ℕ, x ≤ 3 * aa B + 5 → ∀ Φ ∈ [V0 W c i e₂, V0i W c i e₂, BiasedQuadraticExpSeries W c i e₂], ∀ t k : ℤ,
      ‖act W i (ηP W i x) Φ (gp W i t k) z‖ ≤ β₀ :=
    fun x hx Φ hΦ t k => norm_le_exp_mul_of_expSum _ _ _ _ (hCr x hx Φ hΦ) _ (gp_re_eq_sigma W i t k)
  have hq : ∀ ζ ∈ [ηlo W i, ηhi W i], ∀ t k : ℤ, ‖CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ ζ (gp W i t k) z‖ ≤ β₀ :=
    fun ζ hζ t k => norm_le_exp_mul_of_expSum _ _ _ _ (hCr2 ζ hζ) _ (gp_re_eq_sigma W i t k)
  have h2a : (2 : ℝ) ≤ aa B := by exact_mod_cast two_le_aa
  have hinn : ∀ t k : ℤ, ‖innerOperatorValue W i c e₂ z (gp W i t k)‖ ≤ β₀ ^ 2 := by
    intro t k
    have ha : (0 : ℝ) ≤ (aa B - 1) * lX W i := by nlinarith
    have := op_prod_val _ (ηP_hint W i _ ha) (fourier_inversion_cutoff W i _ ha) (ηP_abs W i _) _ _ _ _ _
      (hCr (aa B) (by omega) (V0 W c i e₂) (by simp)) (hCr (aa B) (by omega) (BiasedQuadraticExpSeries W c i e₂) (by simp)) _ (gp_re_eq_sigma W i t k)
    refine this.trans (le_of_eq ?_)
    rw [hβ₀, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  set bp := 2 * (1 + β₀) ^ 3 with hbp
  obtain ⟨hb1, hb2, hb3, hb4⟩ := le_two_mul_one_add_pow_three β₀ hβ0
  have c3 : (3 * aa B + 3 : ℝ) = ((3 * aa B + 3 : ℕ) : ℝ) := by push_cast; ring
  have c4 : (3 * aa B + 4 : ℝ) = ((3 * aa B + 4 : ℕ) : ℝ) := by push_cast; ring
  have c3' : ((3 * aa B + 3 : ℕ) : ℝ) + 1 = ((3 * aa B + 4 : ℕ) : ℝ) := by push_cast; ring
  have c4' : ((3 * aa B + 4 : ℕ) : ℝ) + 1 = ((3 * aa B + 5 : ℕ) : ℝ) := by push_cast; ring
  have vW : ∀ x : ℕ, x ≤ 3 * aa B + 5 → ∀ t k : ℤ, ‖CutoffExpSeriesValue W c i e₂ x (gp W i t k) z‖ ≤ β₀ :=
    fun x hx t k => hv x hx _ (by simp) t k
  have F_big : ∀ t ∈ DyadicIntegerInterval W i, ∀ k : ℤ, ‖gridValuesAtA W i c e₂ z t k‖ ≤ bp ∧ ‖gridValuesAtThreeAAddThree W i c e₂ z t k‖ ≤ bp ∧
      ‖gridValuesAtThreeAAddFour W i c e₂ z t k‖ ≤ bp ∧ ‖SeriesCutoffValue W i c e₂ z (gp W i t k) * gridValuesAtA W i c e₂ z t k‖ ≤ bp ∧
      ‖InverseSeriesCutoffValue W i c e₂ z (3 * aa B + 3) (gp W i t k) * innerOperatorValue W i c e₂ z (gp W i t k)‖ ≤ bp ∧
      ‖InverseSeriesCutoffValue W i c e₂ z (3 * aa B + 4) (gp W i t k) * innerOperatorValue W i c e₂ z (gp W i t k)‖ ≤ bp ∧
      ‖(lowPartGrid W i c e₂ e₄ vdm ψ η j z t k + highPartGrid W i c e₂ e₄ vdm ψ η j z t k) * gridValuesAtThreeAAddThree W i c e₂ z t k‖ ≤ bp := by
    intro t _ k
    have a0 : ‖gridValuesAtA W i c e₂ z t k‖ ≤ β₀ := vW (aa B) (by omega) t k
    have a3 : ‖gridValuesAtThreeAAddThree W i c e₂ z t k‖ ≤ β₀ := by
      have := vW (3 * aa B + 3) (by omega) t k; simp only [gridValuesAtThreeAAddThree]; rw [c3]; exact this
    have a4 : ‖gridValuesAtThreeAAddFour W i c e₂ z t k‖ ≤ β₀ := by
      have := vW (3 * aa B + 4) (by omega) t k; simp only [gridValuesAtThreeAAddFour]; rw [c4]; exact this
    have aB : ‖SeriesCutoffValue W i c e₂ z (gp W i t k)‖ ≤ β₀ := hv (aa B) (by omega) _ (by simp) t k
    have aA3 : ‖InverseSeriesCutoffValue W i c e₂ z (3 * aa B + 3) (gp W i t k)‖ ≤ β₀ := by
      simp only [InverseSeriesCutoffValue]; rw [c3']; exact hv _ (by omega) _ (by simp) t k
    have aA4 : ‖InverseSeriesCutoffValue W i c e₂ z (3 * aa B + 4) (gp W i t k)‖ ≤ β₀ := by
      simp only [InverseSeriesCutoffValue]; rw [c4']; exact hv _ (by omega) _ (by simp) t k
    have aI := hinn t k
    have aq1 : ‖lowPartGrid W i c e₂ e₄ vdm ψ η j z t k‖ ≤ β₀ := hq _ (by simp) t k
    have aq2 : ‖highPartGrid W i c e₂ e₄ vdm ψ η j z t k‖ ≤ β₀ := hq _ (by simp) t k
    refine ⟨a0.trans hb1, a3.trans hb1, a4.trans hb1, ?_, ?_, ?_, ?_⟩
    · rw [norm_mul]; exact (mul_le_mul aB a0 (norm_nonneg _) hβ0).trans hb2
    · rw [norm_mul]; exact (mul_le_mul aA3 aI (norm_nonneg _) hβ0).trans hb3
    · rw [norm_mul]; exact (mul_le_mul aA4 aI (norm_nonneg _) hβ0).trans hb3
    · rw [norm_mul]
      exact (mul_le_mul ((norm_add_le _ _).trans (add_le_add aq1 aq2)) a3 (norm_nonneg _) (by positivity)).trans hb4
  have F_in : ∀ k : ℤ, |(k : ℝ)| ≤ ng W i * T ^ ε →
      (∀ t ∈ DyadicIntegerInterval W i, ‖lowPartGrid W i c e₂ e₄ vdm ψ η j z t k‖ ≤ T ∧ ‖highPartGrid W i c e₂ e₄ vdm ψ η j z t k‖ ≤ T ^ (-9 * ε) ∧
        ‖InverseSeriesCutoffValue W i c e₂ z (3 * aa B + 3) (gp W i t k)‖ ≤ T ^ ε ∧ ‖InverseSeriesCutoffValue W i c e₂ z (3 * aa B + 4) (gp W i t k)‖ ≤ T ^ ε ∧
        ‖SeriesCutoffValue W i c e₂ z (gp W i t k)‖ ≤ T ^ ε) ∧
      Real.sqrt (HS (DyadicIntegerInterval W i) (diagonalSandwichProduct (DyadicIntegerInterval W i) P (fun s => lowPartGrid W i c e₂ e₄ vdm ψ η j z s k))) ≤ T ^ (-1 / 10 : ℝ) := by
    intro k hk
    obtain ⟨hk1, hk3, -⟩ := hK k hk
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨hx, hhi, hlo⟩ := hk1 t ht
      refine ⟨hlo, hhi, ?_, ?_, (hx (aa B) (by omega)).1⟩
      · simp only [InverseSeriesCutoffValue]; rw [c3']; exact (hx _ (by omega)).2
      · simp only [InverseSeriesCutoffValue]; rw [c4']; exact (hx _ (by omega)).2
    · have e : T ^ (-1 / 10 : ℝ) = Real.sqrt (T ^ (-1 / 5 : ℝ)) := by
        rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← Real.rpow_add hT0]; norm_num
      rw [e]; exact Real.sqrt_le_sqrt hk3
  have F_δ : ∀ k : ℤ, |(k : ℝ)| ≤ ng W i * T ^ ε →
      nv (DyadicIntegerInterval W i) (fun t => Pap (DyadicIntegerInterval W i) P (fun t => (l t : ℂ) * gridValuesAtThreeAAddThree W i c e₂ z t k) t - (l t : ℂ) * gridValuesAtThreeAAddThree W i c e₂ z t k) ≤
        T ^ (1 - C'') * (⨆ w', nv (DyadicIntegerInterval W i) (fun t => (l t : ℂ) * pointGridValuesAtThreeAAddThree W i c e₂ w' t k)) + T ^ 2 / W.X i := by
    intro k hk
    have := (hK k hk).2.2
    simpa only [nv, Pap, gridValuesAtThreeAAddThree, pointGridValuesAtThreeAAddThree, mul_assoc] using this
  have hR : (0 : ℝ) ≤ ng W i * T ^ ε := by positivity
  have F_h91 : ∀ t ∈ DyadicIntegerInterval W i, ∀ k : ℤ, |(k : ℝ)| ≤ ng W i * T ^ ε →
      HasSum (fun m => kap (ηP W i (aa B)) (ng W i) m *
        ((lowPartGrid W i c e₂ e₄ vdm ψ η j z t (k + m) + highPartGrid W i c e₂ e₄ vdm ψ η j z t (k + m)) * gridValuesAtThreeAAddThree W i c e₂ z t (k + m)))
        (cutoffSumGrid W i c e₂ e₄ vdm ψ η j z t k) ∧
      ‖ss W.S vdm h ψ η j * gridValuesAtA W i c e₂ z t k + cutoffSumGrid W i c e₂ e₄ vdm ψ η j z t k‖ ≤ K9 * W.X i ^ (-M) := by
    intro t ht k hk
    refine ⟨conv_91 W i c e₂ e₄ vdm ψ η j z hM hA hG hn hl hfreq Kc Cc hCr hCr2 t k, ?_⟩
    exact hE91 _ (gp_re_eq_sigma W i t k) (abs_gp_im_le W i t k ht hk hn hTε hT0.le)
  have F_hO : ∀ x : ℕ, x ≤ 3 * aa B + 4 → ∀ t ∈ DyadicIntegerInterval W i, ∀ k : ℤ,
      HasSum (fun m => kap (ηP W i x) (ng W i) m *
        (InverseSeriesCutoffValue W i c e₂ z x (gp W i t (k + m)) * innerOperatorValue W i c e₂ z (gp W i t (k + m)))) (CutoffProductGrid W i c e₂ z x t k) ∧
      (|(k : ℝ)| ≤ ng W i * T ^ ε → ‖CutoffExpSeriesValue W c i e₂ x (gp W i t k) z - CutoffProductGrid W i c e₂ z x t k‖ ≤ K9 * W.X i ^ (-M)) := by
    intro x hx t ht k
    exact ⟨conv_O W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr x hx t k,
      fun hk => hE92 x hx _ (gp_re_eq_sigma W i t k) (abs_gp_im_le W i t k ht hk hn hTε hT0.le)⟩
  set S := max 1 (Cκ * (2 + (3 * aa B + 4) * lX W i) * ng W i) with hS
  have hκP : ∀ x : ℝ, 0 ≤ x → x ≤ 3 * aa B + 4 →
      Summable (fun m => ‖kap (ηP W i x) (ng W i) m‖ * PolynomialGrowthWeight (ng W i) L m) ∧
        ∑' m, ‖kap (ηP W i x) (ng W i) m‖ * PolynomialGrowthWeight (ng W i) L m ≤ S := by
    intro x hx0 hx
    rw [ηP_eq]
    have hl0 : (0 : ℝ) ≤ x * lX W i := by positivity
    obtain ⟨h1', h2'⟩ := hCκ (ng W i) hn 1 1 1 (1 + x * lX W i) le_rfl (by norm_num) le_rfl (by norm_num)
      (by norm_num; linarith)
    refine ⟨h1', h2'.trans (le_max_of_le_right ?_)⟩
    have : (1 + x * lX W i) / 1 + 1 / 1 ≤ 2 + (3 * aa B + 4) * lX W i := by
      have := mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ lX W i); norm_num; linarith
    have hn0 : (0 : ℝ) ≤ ng W i := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hCκ0) hn0
  have hκχ : Summable (fun m => ‖kap χ (ng W i) m‖ * PolynomialGrowthWeight (ng W i) L m) ∧
      ∑' m, ‖kap χ (ng W i) m‖ * PolynomialGrowthWeight (ng W i) L m ≤ S := by
    obtain ⟨h1', h2'⟩ := hCκ (ng W i) hn 4 1 4 1 (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
    refine ⟨h1', h2'.trans (le_max_of_le_right ?_)⟩
    have : (1 : ℝ) / 4 + 1 / 4 ≤ 2 + (3 * aa B + 4) * lX W i := by
      have : (0 : ℝ) ≤ (3 * aa B + 4) * lX W i := by positivity
      linarith
    have hn0 : (0 : ℝ) ≤ ng W i := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hCκ0) hn0
  set TAU := Real.sqrt (DyadicIntegerInterval W i).card * bp * (T ^ (3 * ε) + 1) / (1 + (ng W i * T ^ ε) / ng W i) ^ L with hTAU
  have htauNonneg : 0 ≤ TAU := by positivity
  have F_τ : Real.sqrt (DyadicIntegerInterval W i).card * bp * (T ^ (3 * ε) + 1) ≤ (1 + (ng W i * T ^ ε) / ng W i) ^ L * TAU := by
    rw [hTAU, mul_div_cancel₀ _ (by positivity)]
  have hm := Core.main
    { II := DyadicIntegerInterval W i, n := ng W i, L := L, R := ng W i * T ^ ε, hR := hR,
      l := l, hl := hl01, t₀ := t₀, ht₀ := ht₀, hl0 := hl0,
      P := P, p3 := T ^ (3 * ε), hp3 := hp3, S := S,
      κa := kap (ηP W i (aa B)) (ng W i),
      κ3 := kap (ηP W i (3 * aa B + 3)) (ng W i),
      κ4 := kap (ηP W i ((3 * aa B + 4 : ℕ) : ℝ)) (ng W i),
      κ' := kap (ηP W i (aa B - 1)) (ng W i),
      κχ := kap χ (ng W i),
      hκ := by
        intro κ hκ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
        rcases hκ with rfl | rfl | rfl | rfl | rfl
        · exact hκP _ (by positivity) (by linarith)
        · exact hκP _ (by positivity) (by linarith)
        · exact hκP _ (by positivity) (by push_cast; linarith)
        · exact hκP _ (by linarith) (by linarith)
        · exact hκχ,
      xa := gridValuesAtA W i c e₂ z, x3 := gridValuesAtThreeAAddThree W i c e₂ z, x4 := gridValuesAtThreeAAddFour W i c e₂ z,
      lowKernel := lowPartGrid W i c e₂ e₄ vdm ψ η j z, highKernel := highPartGrid W i c e₂ e₄ vdm ψ η j z,
      A3 := fun t k => InverseSeriesCutoffValue W i c e₂ z (3 * aa B + 3) (gp W i t k),
      A4 := fun t k => InverseSeriesCutoffValue W i c e₂ z (3 * aa B + 4) (gp W i t k),
      Bv := fun t k => SeriesCutoffValue W i c e₂ z (gp W i t k),
      Iv := fun t k => innerOperatorValue W i c e₂ z (gp W i t k),
      O3 := CutoffProductGrid W i c e₂ z (3 * aa B + 3), O4 := CutoffProductGrid W i c e₂ z (3 * aa B + 4),
      y91 := cutoffSumGrid W i c e₂ e₄ vdm ψ η j z,
      ss := ss W.S vdm h ψ η j,
      e := K9 * W.X i ^ (-M), bp := bp, τ := TAU, qb := T, qh := T ^ (-9 * ε), sb := T ^ (-1 / 10 : ℝ), bε := T ^ ε,
      he := by positivity, hτ0 := htauNonneg, hqb := hT0.le, hqh := by positivity, hsb := by positivity,
      hbε := by positivity, hτ := F_τ, norms_le_uniformBound := F_big, hin := F_in,
      h2 := fun t _ k => conv_xa W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr t k,
      h91 := F_h91,
      hI := fun t _ k => conv_I W i c e₂ z hM hA hG hn hl hfreq Kc Cc hCr t k,
      hO3 := by
        intro t ht k
        have := F_hO (3 * aa B + 3) (by omega) t ht k
        rw [← c3] at this
        exact this,
      hO4 := fun t ht k => F_hO (3 * aa B + 4) (by omega) t ht k |>.imp id (fun g hk => by
        have := g hk; rw [← c4] at this; exact this),
      hχ := conv_one W i c e₂ z hM hA hG hn hl Kc Cc hCr hfreq t₀,
      Zt := W.Pt i, hZt := ⟨z⟩, x3' := pointGridValuesAtThreeAAddThree W i c e₂, E' := ExponentialFactorGrid W i c e₂ z, cE := Ksh * T ^ Csh,
      ρ := T ^ (1 - C''), d := T ^ 2 / W.X i, hcE := by positivity, hρ := by positivity, hd := by positivity,
      hE' := fun w' t k _ => norm_EF_le_mul_pow W i c e₂ z hM hX hA Ksh Csh hSh w' t k,
      hx3' := fun w' t _ k => conv_pt W i c e₂ z hM hX hA hG hn hl hfreq Kc Cc hCr w' t k,
      hδ := F_δ }
  obtain ⟨Z, hZ0, hZ1, hZ2⟩ := hm
  simp only [Core.Γ, Core.Δ, Core.Mx, Core.a3, Core.e'] at hZ2
  have hsq : (T ^ (-1 / 10 : ℝ) + T ^ (3 * ε) * T ^ (-9 * ε)) * w ^ 60 ≤ 2 := by
    rw [hw60, add_mul, ← Real.rpow_add hT0, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
    have a1 : T ^ (-1 / 10 + 6 * ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (by linarith)
    have a2 : T ^ (3 * ε + -9 * ε + 6 * ε) = 1 := by ring_nf; simp
    linarith
  exact final_numerical_estimate S (T ^ ε) (T ^ (3 * ε)) (T ^ (-9 * ε)) (T ^ (-1 / 10 : ℝ)) T (T ^ (1 - C'')) (Ksh * T ^ Csh)
    (T ^ 2 / W.X i) TAU (Real.sqrt (DyadicIntegerInterval W i).card * (K9 * W.X i ^ (-M))) Z ‖ss W.S vdm h ψ η j‖ w hw
    (le_max_left _ _) hSw (by positivity) (le_of_eq hw10.symm) (by positivity) (le_of_eq hw30.symm)
    (by positivity) (by positivity) hsq hT0.le (by positivity) (by positivity) (by positivity) htauNonneg (by positivity)
    h1 h2 h3 h4 h5 h6 h7 hZ0 (norm_nonneg _) hZ1 hZ2

end ArtinGaloisProofs.CutoffOperatorEstimate
