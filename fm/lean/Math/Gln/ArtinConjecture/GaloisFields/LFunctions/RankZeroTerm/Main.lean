import Gln.ArtinConjecture.GaloisFields.LFunctions.RankZeroTerm.ShiftedTerm
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankZeroBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGaloisProofs.EmptyConfigurationTerm


lemma bd_strip (K₁ Tc XS Xb P : ℝ) (hT : 0 ≤ Tc) (hX : XS ≤ Xb) (hXS : 0 ≤ XS) (hP : 0 ≤ P) :
    K₁ * Tc * XS * P ≤ |K₁| * Tc * Xb * P := by
  have h1 : K₁ * (Tc * XS * P) ≤ |K₁| * (Tc * XS * P) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have h2 : |K₁| * (Tc * XS * P) ≤ |K₁| * (Tc * Xb * P) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hT) hP) (abs_nonneg _)
  calc K₁ * Tc * XS * P = K₁ * (Tc * XS * P) := by ring
    _ ≤ |K₁| * (Tc * Xb * P) := h1.trans h2
    _ = _ := by ring

theorem rankZero_of_meanTest_continuation (hMT : MeanTest) (hCP : ContPsi2) : TestPolynomialRankZeroTerm := by
  unfold TestPolynomialRankZeroTerm
  intro A R r hrR hP8
  have hF := hMT A R r hrR hP8
  unfold Fr at hF ⊢
  intro k _ _ k' L K _ _ hS T gc hB η hη C
  obtain ⟨n₁, hn₁⟩ := hF k k' L K hS T gc hB η hη C
  obtain ⟨C₂, C₃, n₂, hn₂⟩ := hCP A k k' L K hS T gc hB R
  have hθR := th_pos' R
  have hθR1 := th_le' R
  have hδ : 0 < ((r : ℝ) + 1) * (th R / 20) / 2 := by positivity
  refine ⟨max n₁ (max n₂ ⌈|C₃| / (((r : ℝ) + 1) * (th R / 20) / 2)⌉₊), fun n hn O => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hn₁ n (le_of_max_le_left hn) O
  refine ⟨M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨g₀, hg₀⟩ := hM₁ M₀ hM₀
  refine ⟨g₀, fun Tw hN hgap hfam G hTruncatedSeriesSplitting hL74 => ?_⟩
  obtain ⟨O₁, hO₁⟩ := hg₀ Tw hN hgap hfam G hTruncatedSeriesSplitting hL74
  intro M Ω _ _ _ c x
  set δ : ℝ := ((r : ℝ) + 1) * (th R / 20) / 2 with hδd
  set θ : ℝ := th R / 100 with hθd
  set κ : ℝ := 1 + θ + 1 with hκd
  set B : ℝ := max κ (5 * (1 + ((r : ℝ) + 6 / 5) * (1 + |O₁|))) with hBd
  have hnN : |C₃| ≤ δ * ((2 * n + 1 : ℕ) : ℝ) := by
    have h1 : |C₃| / δ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right (le_of_max_le_right hn))
    rw [div_le_iff₀ hδ] at h1
    have : (n : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * n + 1)
    nlinarith
  obtain ⟨K₀, hK₀⟩ := hO₁ c x 1 κ B (by norm_num) (by rw [hκd]; linarith) (le_max_left _ _)
  have hrank : ∑ a, (base T).rank (c.2.1 a) ≤ R := by rw [c.2.2]; omega
  obtain ⟨K₁, hK₁⟩ := hn₂ n (le_trans (le_max_left _ _) (le_of_max_le_right hn)) Tw hN c.1 c.2.1 x 1 θ
    (-(th R / 20)) κ hrank (by positivity) le_rfl (by rw [hθd]; linarith) le_rfl (by rw [hθd]; linarith)
    (by rw [hθd]; linarith) le_rfl
  let π' : Fin 0 → Form k := fun j => j.elim0
  let t' : Fin 0 → ℝ := fun j => j.elim0
  set Iw : ℝ := ∫ t : Fin c.1 → ℝ, wP t with hIw
  have hIw0 : 0 ≤ Iw := integral_nonneg fun t => productWeight_nonneg t
  have hsum : ∑ a, ((base T).rank (c.2.1 a) : ℝ) = ((r + 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, c.2.2]
  have key : ∀ i : Fam Tw, ‖∫ g, testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i) g ∂(W0 T Tw n gc).μK‖ ≤
      |K₀| * (W0 T Tw n gc).X i ^ (-1 : ℝ) + |K₁| * 2 ^ (c.1 : ℕ) * Iw * (W0 T Tw n gc).X i ^ (-δ) := by
    intro i
    have hX1 := X_one T Tw n gc i
    have hT1 := T_one T Tw n gc i
    have hX0 : 0 < (W0 T Tw n gc).X i := by linarith
    have hY1 : 1 ≤ Ytr T Tw n gc r i := Real.one_le_rpow hX1 (by positivity)
    have h1 := hK₀ i (Ytr T Tw n gc r i) hY1 0 π' (by simp) t'
    have hmc : ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)) π' (line 1 t') =
        ∫ g, testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i) g ∂(W0 T Tw n gc).μK := continuedMean_empty_eq_integral _ _ _ _ _ _
    obtain ⟨hU, heq, hbd⟩ := hK₁ i 0 π' (by simp) (line 1 t') (fun j => j.elim0)
    have hPole : ∀ u, MatchedPoleProduct c.2.1 π' (line 1 t') u = 1 := fun u => by simp [MatchedPoleProduct]
    have hint : (∫ t, wt T Tw n gc i c.2.1 x (line κ t) * D (bd T Tw n gc c.2.1 (line κ t)) (ShiftedDualDifferenceSum T Tw n gc π' (line 1 t')) *
        ContinuedDifferenceMean T Tw n gc R i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) c.2.1) (line 1 t', Fin.append (-line 1 t') (line κ t))) =
        ∫ t, PsiE T Tw n gc R i c.2.1 x π' (line 1 t') (line κ t) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      rw [heq t, hPole, mul_one]
      rfl
    have hT0 : 0 ≤ (W0 T Tw n gc).T i ^ C₃ := Real.rpow_nonneg (by linarith) _
    have hsh := shift_strip (PsiE T Tw n gc R i c.2.1 x π' (line 1 t')) (-(th R / 20)) κ
      (|K₁| * (W0 T Tw n gc).T i ^ C₃ * (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * κ)) (by rw [hκd]; linarith) hU
      (fun u hu => by
        refine (hbd u hu).trans ?_
        simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.one_rpow, mul_one]
        have hP : 0 ≤ ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := Finset.prod_nonneg fun a _ => by positivity
        have hE : ∑ a, ((base T).rank (c.2.1 a) : ℝ) * (u a).re ≤ ((r + 1 : ℕ) : ℝ) * κ := by
          calc _ ≤ ∑ a, ((base T).rank (c.2.1 a) : ℝ) * κ :=
                Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hu a).2 (by positivity)
            _ = _ := by rw [← Finset.sum_mul, hsum]
        exact bd_strip _ _ _ _ _ hT0 (Real.rpow_le_rpow_of_exponent_le hX1 hE) (by positivity) hP)
    have hline : ∀ t : Fin c.1 → ℝ, ‖PsiE T Tw n gc R i c.2.1 x π' (line 1 t') (line (-(th R / 20)) t)‖ ≤
        |K₁| * 2 ^ (c.1 : ℕ) * ((W0 T Tw n gc).T i ^ C₃ * (W0 T Tw n gc).X i ^ (-(2 * δ))) * wP t := by
      intro t
      have hu : ∀ a, -(th R / 20) ≤ (line (-(th R / 20)) t a).re ∧ (line (-(th R / 20)) t a).re ≤ κ := by
        intro a; simp only [line, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
        exact ⟨le_rfl, by rw [hκd]; linarith⟩
      refine (hbd _ hu).trans ?_
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.one_rpow, mul_one]
      have hre : ∀ a, (line (-(th R / 20)) t a).re = -(th R / 20) := fun a => by simp [line]
      have him : ∀ a, (line (-(th R / 20)) t a).im = t a := fun a => by simp [line]
      have hS : ∑ a, ((base T).rank (c.2.1 a) : ℝ) * (line (-(th R / 20)) t a).re = -(2 * δ) := by
        simp only [hre]
        rw [← Finset.sum_mul, hsum, hδd]; push_cast; ring
      rw [hS]
      simp only [him]
      have hP := prod_one_add_abs_rpow_neg_two_le_weight t
      simp only [Fintype.card_fin] at hP
      have hP0 : 0 ≤ ∏ a, (1 + |t a|) ^ (-2 : ℝ) := Finset.prod_nonneg fun a _ => by positivity
      calc K₁ * (W0 T Tw n gc).T i ^ C₃ * (W0 T Tw n gc).X i ^ (-(2 * δ)) * ∏ a, (1 + |t a|) ^ (-2 : ℝ)
          ≤ |K₁| * (W0 T Tw n gc).T i ^ C₃ * (W0 T Tw n gc).X i ^ (-(2 * δ)) * (2 ^ (c.1 : ℕ) * wP t) :=
            (bd_strip _ _ _ _ _ hT0 le_rfl (by positivity) hP0).trans
              (mul_le_mul_of_nonneg_left hP (by positivity))
        _ = _ := by ring
    have hI2 : ‖∫ t, PsiE T Tw n gc R i c.2.1 x π' (line 1 t') (line (-(th R / 20)) t)‖ ≤
        |K₁| * 2 ^ (c.1 : ℕ) * ((W0 T Tw n gc).T i ^ C₃ * (W0 T Tw n gc).X i ^ (-(2 * δ))) * Iw := by
      refine (norm_integral_le_of_norm_le (integrable_productWeight.const_mul _) (Eventually.of_forall hline)).trans (le_of_eq ?_)
      rw [integral_const_mul]
    have hTX := pow_shift ((W0 T Tw n gc).T i) (2 * n + 1) (by omega) hT1 C₃ δ hnN
    rw [← X_eq] at hTX
    have hcut := pow_cut ((W0 T Tw n gc).X i) r B O₁ hX1 (by positivity) (le_max_right _ _)
    have hcast : (((r + 1 : ℕ) : ℝ)) = (r : ℝ) + 1 := by push_cast; ring
    have h1' : ‖∫ g, testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i) g ∂(W0 T Tw n gc).μK -
        ((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹ * ∫ t, PsiE T Tw n gc R i c.2.1 x π' (line 1 t') (line (-(th R / 20)) t)‖ ≤
        |K₀| * (W0 T Tw n gc).X i ^ (-1 : ℝ) := by
      rw [← hsh, ← hint, ← hmc]
      refine h1.trans ?_
      rw [hcast]
      have hZ0 : 0 ≤ (W0 T Tw n gc).X i ^ (((r : ℝ) + 1) * B) * Ytr T Tw n gc r i ^ (1 + O₁ - B) := by positivity
      calc K₀ * (W0 T Tw n gc).X i ^ (((r : ℝ) + 1) * B) * Ytr T Tw n gc r i ^ (1 + O₁ - B)
          = K₀ * ((W0 T Tw n gc).X i ^ (((r : ℝ) + 1) * B) * Ytr T Tw n gc r i ^ (1 + O₁ - B)) := by ring
        _ ≤ |K₀| * ((W0 T Tw n gc).X i ^ (((r : ℝ) + 1) * B) * Ytr T Tw n gc r i ^ (1 + O₁ - B)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hZ0
        _ ≤ |K₀| * (W0 T Tw n gc).X i ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hcut (abs_nonneg _)
    have hc1 := norm_two_pi_inv (c.1 : ℕ)
    set I2 := ∫ t, PsiE T Tw n gc R i c.2.1 x π' (line 1 t') (line (-(th R / 20)) t) with hI2d
    set F0 := ∫ g, testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i) g ∂(W0 T Tw n gc).μK with hF0
    have htri : ‖F0‖ ≤ ‖F0 - ((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹ * I2‖ + ‖((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹ * I2‖ := by
      have := norm_sub_norm_le F0 (((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹ * I2); linarith
    rw [norm_mul] at htri
    have hm2 : ‖((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹‖ * ‖I2‖ ≤ ‖I2‖ := by
      have := norm_nonneg I2; nlinarith
    have hfin : |K₁| * 2 ^ (c.1 : ℕ) * ((W0 T Tw n gc).T i ^ C₃ * (W0 T Tw n gc).X i ^ (-(2 * δ))) * Iw ≤
        |K₁| * 2 ^ (c.1 : ℕ) * Iw * (W0 T Tw n gc).X i ^ (-δ) := by
      have : 0 ≤ |K₁| * 2 ^ (c.1 : ℕ) * Iw := by positivity
      calc _ = (|K₁| * 2 ^ (c.1 : ℕ) * Iw) * ((W0 T Tw n gc).T i ^ C₃ * (W0 T Tw n gc).X i ^ (-(2 * δ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hTX this
    linarith
  have hXt := X_tendsto T Tw n gc
  have ha : Tendsto (fun i : Fam Tw => |K₀| * (W0 T Tw n gc).X i ^ (-1 : ℝ) +
      |K₁| * 2 ^ (c.1 : ℕ) * Iw * (W0 T Tw n gc).X i ^ (-δ)) (GrowingLevelFilter Tw) (𝓝 0) := by
    have e1 := ((tendsto_rpow_neg_atTop one_pos).comp hXt).const_mul |K₀|
    have e2 := ((tendsto_rpow_neg_atTop hδ).comp hXt).const_mul (|K₁| * 2 ^ (c.1 : ℕ) * Iw)
    simpa using e1.add e2
  exact squeeze_zero_norm' (Eventually.of_forall key) ha

end ArtinGaloisProofs.RankZeroBound
