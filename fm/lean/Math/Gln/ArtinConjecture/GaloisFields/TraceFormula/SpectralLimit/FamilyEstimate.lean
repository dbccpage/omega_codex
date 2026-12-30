import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.RightHandSide
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem wt_bound (hB : (places k).HasBoundedNormMultiplicity) {m : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (Bv : ℝ) (hBv : 2 ≤ Bv)
    (Kd : ℝ) (hKd : 0 ≤ Kd) (hd : ∀ a p, ‖(W0 T Tw n gc).dat (π a) p‖ ≤ Kd) :
    ∃ Kw, 0 ≤ Kw ∧ ∀ (i : Fam Tw) (Ke : Fin m → ℝ), (∀ a, 0 ≤ Ke a) →
      (∀ a (z : ℂ), z.re = Bv → ‖(eps Tw i (π a) z)⁻¹‖ ≤ Ke a) →
      ∀ t, ‖ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t)‖ ≤ Kw * (∏ a, Ke a) * ∏ a, Real.exp (-(t a) ^ 2 / 2) := by
  obtain ⟨Kg, hKg0, hKg⟩ := g0_bound x Bv (by linarith) 0
  obtain ⟨⟨Ca, hCa⟩, -, -⟩ := asaiProduct_bounded_continuous_differentiableOn hB (fun a => (W0 T Tw n gc).dat (π a)) Kd hKd hd 1 (3 / 2) (by norm_num)
  refine ⟨Kg * max Ca 0, by positivity, fun i Ke hKe0 hKe t => ?_⟩
  set u := line Bv t
  have hre : ∀ a, |(u a).re| ≤ Bv := fun a => by rw [line_re, abs_of_nonneg (by linarith)]
  have hg := hKg (fun a b => if a ≠ b ∧ π a = π b then u a - u b else 1) u (dif_fac π u) hre
  simp only [pow_zero, Finset.prod_const_one, mul_one] at hg
  have him : ∀ a, (u a).im = t a := fun a => line_im Bv t a
  simp only [him] at hg
  have hA := (hCa u fun a => by simp [u, line_re]; linarith).trans (le_max_left Ca 0)
  have hE : ‖∏ a, (eps Tw i (π a) (u a))⁻¹‖ ≤ ∏ a, Ke a := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => hKe a (u a) (line_re Bv t a)
  rw [wt_eq, norm_mul, norm_mul, norm_mul]
  unfold dif
  calc ‖g0 x u‖ * ‖∏ a, ∏ b, (if a ≠ b ∧ π a = π b then u a - u b else 1 : ℂ)‖ *
        ‖∏ a, (eps Tw i (π a) (u a))⁻¹‖ * ‖Apm 1 (scaledShiftDatum (fun a => (W0 T Tw n gc).dat (π a)) 1 u)‖
      ≤ (Kg * ∏ a, Real.exp (-(t a) ^ 2 / 2)) * (∏ a, Ke a) * max Ca 0 := by
        have : 0 ≤ ∏ a, Ke a := Finset.prod_nonneg fun a _ => hKe0 a
        gcongr
    _ = _ := by ring


theorem family_spectral_side_sub_integral_estimate (hB : (places k).HasBoundedNormMultiplicity) {m : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (Bv : ℝ) (hBv : 2 ≤ Bv)
    (Kd : ℝ) (hKd : 0 ≤ Kd) (hd : ∀ a p, ‖(W0 T Tw n gc).dat (π a) p‖ ≤ Kd)
    (hd' : ∀ a p, ‖(W0 T Tw n gc).dat (conjugateDualForm (π a)) p‖ ≤ Kd)
    (Nx : ℝ) (hNx : 0 ≤ Nx) (w : ℝ) (hw : 0 ≤ w) (hBw : 3 / 2 + w < Bv)
    (θ : ℝ) (hθ : 0 < θ) (hgd : ∀ a, DifferentiableOn ℂ (gam Tw (π a)) {u : ℂ | u.re < θ})
    (Cg : ℝ) (Ng : ℕ) (hgb : ∀ a (z : ℂ), -Bv ≤ z.re → z.re ≤ -2 → ‖gam Tw (π a) z‖ ≤ Cg * (1 + |z.im|) ^ Ng) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ (i : (W0 T Tw n gc).Fam) (mw : (W0 T Tw n gc).Mem i → ℂ) (A : ℝ) (Ke : Fin m → ℝ) (Y : ℝ), 0 ≤ A →
      (∀ a, 0 ≤ Ke a) →
      0 < Y → IsProbabilityMeasure (W0 T Tw n gc).μK →
      (∀ μ : (base T).P →₀ ℕ, (∀ p ∈ μ.support, pl p ∉ (W0 T Tw n gc).S) →
        cfn (W0 T Tw n gc) i μ ∈ (W0 T Tw n gc).LenK i (len μ)) →
      (∀ l, ∀ f ∈ (W0 T Tw n gc).LenK i l, Measurable f ∧ ∃ M, ∀ g, ‖f g‖ ≤ M) →
      Monotone ((W0 T Tw n gc).LenK i) →
      (∀ p g, ‖(W0 T Tw n gc).x i p g‖ ≤ Nx) →
      (∀ l, 1 ≤ l → ∀ f ∈ (W0 T Tw n gc).LenK i l, ∀ b, (∀ g, ‖f g‖ ≤ b) →
        ‖(∑ τ, mw τ * f ((W0 T Tw n gc).ev i τ).2) - ∫ g, f g ∂(W0 T Tw n gc).μK‖ ≤ A * l ^ w * b) →
      (∀ a, Differentiable ℂ (eps Tw i (π a))) → (∀ a z, eps Tw i (π a) z ≠ 0) →
      (∀ a (z : ℂ), |z.re| ≤ Bv → ‖(eps Tw i (π a) z)⁻¹‖ ≤ Ke a) →
      (∀ τ : Mem Tw i, ∃ G G' : Fin m → ℂ → ℂ, (∀ a, Differentiable ℂ (G a)) ∧ (∀ a, ArtinGalois.AutomorphicAnalyticInputs.FinOrd (G a)) ∧
        (∀ a u, 1 / 2 < u.re → G a u = PartialRankinSelbergEulerProduct T Tw n gc i τ (π a) u) ∧
        (∀ a u, 1 / 2 < u.re → G' a u = PartialRankinSelbergEulerProduct T Tw n gc i τ (conjugateDualForm (π a)) u) ∧
        (∀ a u, u.re ≤ 0 → G a u = eps Tw i (π a) u * gam Tw (π a) u * G' a (-u))) →
      (∀ z : Fin m → ℂ, (∀ a, 1 ≤ (z a).re) →
        (W0 T Tw n gc).placewiseMean i 1 (∑ a, sh ((W0 T Tw n gc).dat (conjugateDualForm (π a))) (z a)) = 1) →
      ‖(∑ τ, mw τ * ArtinGalois.AutomorphicHeckeAnalysis.testPolynomial T Tw n gc i π x Y ((W0 T Tw n gc).ev i τ).2) - ArtinGalois.AutomorphicHeckeAnalysis.Rhs T Tw n gc π x‖ ≤
        c₁ * A + c₂ * (∏ a, Ke a) * (A * Y ^ (-(Bv - 1 - 1 / 2 - w)) + Y ^ (-(Bv - 1 - 1 / 2))) := by
  set W := W0 T Tw n gc
  set cm : ℂ := ((2 * Real.pi : ℂ) ^ m)⁻¹
  set M : ℝ := max ((m : ℝ) * Kd) Nx
  obtain ⟨K, hK0, hK⟩ := spectral_side_dyadic_estimate W hB M Bv (1 / 2) w (by norm_num) hBv (by linarith) hw
  obtain ⟨Kw, hKw0, hKw⟩ := wt_bound T Tw n gc hB π x Bv hBv Kd hKd hd
  obtain ⟨hyp282, hyp283, K3, hK3⟩ := step_S3 T Tw n gc hB π x Bv hBv Kd hKd hd' θ hθ hgd Cg Ng hgb
  set Gm : ℝ := ∫ t : Fin m → ℝ, ∏ a, Real.exp (-(t a) ^ 2 / 2)
  have hGm : 0 ≤ Gm := integral_nonneg fun t => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  set κ' : ℝ := Bv - 1 - 1 / 2 - w
  refine ⟨‖cm‖ * max K3 0 * (K * (1 / 2 : ℝ) ^ (-κ')) * Gm, ‖cm‖ * Kw * K * Gm, by positivity, by positivity, ?_⟩
  intro i mw A Ke Y hA hKe0 hY hprob hLen hmeas hmono hx hΨ heps hne hKe hG hmo
  have hKs0 : 0 ≤ ∑ a, Ke a := Finset.sum_nonneg fun a _ => hKe0 a
  have hKs : ∀ a (z : ℂ), |z.re| ≤ Bv → ‖(eps Tw i (π a) z)⁻¹‖ ≤ ∑ a, Ke a := fun a z hz =>
    (hKe a z hz).trans (Finset.single_le_sum (f := Ke) (fun b _ => hKe0 b) (Finset.mem_univ a))
  set gτ : W.Mem i → W.K := fun τ => (W.ev i τ).2
  set d : Fin m → (base T).P → ℂ := fun a => W.dat (π a)
  set d' : Fin m → (base T).P → ℂ := fun a => W.dat (conjugateDualForm (π a))
  have hxM : ∀ p g, ‖W.x i p g‖ ≤ M := fun p g => (hx p g).trans (le_max_right _ _)
  have hoff : ∀ (e : Fin m → (base T).P → ℂ), (∀ a p, pl p ∈ W.S → e a p = 0) → ∀ c u p, pl p ∈ W.S →
      scaledShiftDatum e c u p = 0 := by
    intro e he c u p hp; unfold scaledShiftDatum; exact Finset.sum_eq_zero fun a _ => by rw [he a p hp, zero_mul]
  have hdS : ∀ a p, pl p ∈ W.S → d a p = 0 := fun a p hp => by simp [d, TowerWithFamilies.dat, off, hp]
  have hdS' : ∀ a p, pl p ∈ W.S → d' a p = 0 := fun a p hp => by simp [d', TowerWithFamilies.dat, off, hp]
  have hdec : ∀ (e : Fin m → (base T).P → ℂ), (∀ a p, ‖e a p‖ ≤ Kd) → ∀ (c : ℂ) (u : Fin m → ℂ),
      (∀ a, Bv ≤ (c * u a).re) → ∀ p, ‖scaledShiftDatum e c u p‖ ≤ M * (nm p : ℝ) ^ (-Bv) := by
    intro e he c u hu p
    exact (scaledShiftDatum_norm hB e Kd he c u Bv hu p).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hspec := hK i hprob hLen hmeas hmono mw A hA hΨ hxM
  have he : ∀ t : Fin m → ℝ, ‖(∑ τ, mw τ * W.NormalizedExponentialFunction i (∑ a, sh (d' a) (-line (-Bv) t a)) (gτ τ)) - 1‖ ≤
      A * K * (1 / 2 : ℝ) ^ (-κ') := by
    intro t
    rw [sum_sh_neg_eq]
    set ap := scaledShiftDatum d' (-1) (line (-Bv) t)
    have hre : ∀ a, Bv ≤ ((-1 : ℂ) * line (-Bv) t a).re := fun a => by simp [line_re]
    have hap := hdec d' hd' (-1) (line (-Bv) t) hre
    obtain ⟨-, h2, -⟩ := hspec ap hap (hoff d' hdS' (-1) _) (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) (1 / 2)
      (by norm_num) (fun μ hμ => by
        have h1 : (1 : ℝ) ≤ len μ := (by exact_mod_cast len_pos hB μ)
        exfalso; linarith)
    have hw1 : ∀ g, weightedMonomialSum W i ap (fun _ => 1) g = W.NormalizedExponentialFunction i ap g := fun g => wsum_one_eq_Vf W hB i g M Bv hBv (hxM · g) ap hap
    simp only [hw1] at h2
    have hmean : ∫ g, W.NormalizedExponentialFunction i ap g ∂W.μK = 1 := by
      rw [← compactMean_one_eq_integral W hB i M Bv hBv hxM ap hap]
      · have := hmo (fun a => -line (-Bv) t a) (fun a => by simp [line_re]; linarith)
        rw [sum_sh_neg_eq] at this; exact this
      · intro p hp
        have hpS : pl p ∉ W.S := fun h => hp (hoff d' hdS' (-1) _ p h)
        exact (hmeas _ _ (coordinate_mem_lengthFiltration_primeNorm i p hpS)).1
    rwa [hmean] at h2
  set Tt : (Fin m → ℝ) → W.K → ℂ := fun t g => weightedMonomialSum W i (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t)) (fun μ => 1 - cutoffWeight Y μ) g
  have hbdB : ∀ t : Fin m → ℝ, ∀ p, ‖ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t) p‖ ≤ M * (nm p : ℝ) ^ (-Bv) := by
    intro t p; unfold ArtinGalois.AutomorphicHeckeAnalysis.bd; rw [sum_sh_eq]
    exact hdec d hd 1 (line Bv t) (fun a => by simp [line_re]) p
  have hbdS : ∀ t : Fin m → ℝ, ∀ p, pl p ∈ W.S → ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t) p = 0 := by
    intro t p hp; unfold ArtinGalois.AutomorphicHeckeAnalysis.bd; rw [sum_sh_eq]; exact hoff d hdS 1 _ p hp
  have hom : ∀ μ : (base T).P →₀ ℕ, 0 ≤ 1 - cutoffWeight Y μ ∧ 1 - cutoffWeight Y μ ≤ 1 :=
    fun μ => ⟨by linarith [(cutoffWeight_nonneg_and_le_one Y μ).2], by linarith [(cutoffWeight_nonneg_and_le_one Y μ).1]⟩
  have hT : ∀ t : Fin m → ℝ, ‖∑ τ, mw τ * Tt t (gτ τ)‖ ≤ A * K * Y ^ (-κ') + K * Y ^ (-(Bv - 1 - 1 / 2)) := by
    intro t
    obtain ⟨-, h2, h3⟩ := hspec _ (hbdB t) (hbdS t) (fun μ => 1 - cutoffWeight Y μ) hom Y hY
      (fun μ hμ => by rw [cutoffWeight_eq_one Y hY μ hμ (by exact_mod_cast len_pos hB μ)]; ring)
    have hI : ‖∫ g, Tt t g ∂W.μK‖ ≤ K * Y ^ (-(Bv - 1 - 1 / 2)) := by
      have := norm_integral_le_of_norm_le_const (μ := W.μK) (Filter.Eventually.of_forall h3)
      simpa using this
    calc ‖∑ τ, mw τ * Tt t (gτ τ)‖ = ‖((∑ τ, mw τ * Tt t (gτ τ)) - ∫ g, Tt t g ∂W.μK) + ∫ g, Tt t g ∂W.μK‖ := by
          ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h2 hI)
  have hS1 : ∀ τ : W.Mem i, ArtinGalois.AutomorphicHeckeAnalysis.testPolynomial T Tw n gc i π x Y (gτ τ) = cm * ∫ t, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) *
        weightedMonomialSum W i (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t)) (cutoffWeight Y) (gτ τ) ∧
      Integrable (fun t => ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) *
        weightedMonomialSum W i (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t)) (cutoffWeight Y) (gτ τ)) :=
    fun τ => step_S1 T Tw n gc hB i π x Y hY Bv hBv Kd hKd hd Nx hx heps hne _ hKs (gτ τ)
  have hS2 : ∀ τ : W.Mem i,
      (∫ t, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) * W.NormalizedExponentialFunction i (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t)) (gτ τ)) =
        (∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * W.NormalizedExponentialFunction i (∑ a, sh (d' a) (-line (-Bv) t a)) (gτ τ)) ∧
      Integrable (fun t => ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) *
        W.NormalizedExponentialFunction i (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t)) (gτ τ)) ∧
      Integrable (fun t => GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * W.NormalizedExponentialFunction i (∑ a, sh (d' a) (-line (-Bv) t a)) (gτ τ)) := by
    intro τ
    obtain ⟨G, G', h1, h2, h3, h4, h5⟩ := hG τ
    exact step_S2 T Tw n gc hB i π x τ Bv hBv Kd hKd hd hd' Nx hx heps hne _ hKs0 hKs G G' h1 h2 h3 h4 h5
  have hsplit : ∀ (t : Fin m → ℝ) g, weightedMonomialSum W i (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t)) (cutoffWeight Y) g =
      W.NormalizedExponentialFunction i (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t)) g - Tt t g := by
    intro t g; rw [eq_weightedMonomialSum_add_one_sub W hB i g M Bv hBv (hxM · g) _ (hbdB t) (cutoffWeight Y) (cutoffWeight_nonneg_and_le_one Y)]; ring
  set V : W.Mem i → (Fin m → ℝ) → ℂ := fun τ t => W.NormalizedExponentialFunction i (∑ a, sh (d' a) (-line (-Bv) t a)) (gτ τ)
  have hi3 : ∀ τ : W.Mem i, Integrable (fun t => ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) * Tt t (gτ τ)) := by
    intro τ
    refine ((hS2 τ).2.1.sub (hS1 τ).2).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply, hsplit]; ring
  have hval : ∀ τ : W.Mem i, ArtinGalois.AutomorphicHeckeAnalysis.testPolynomial T Tw n gc i π x Y (gτ τ) =
      cm * (∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * V τ t) -
        cm * ∫ t, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) * Tt t (gτ τ) := by
    intro τ
    rw [(hS1 τ).1, ← mul_sub, ← (hS2 τ).1, ← integral_sub (hS2 τ).2.1 (hi3 τ)]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [hsplit]; ring
  have hΛV : ∑ τ, mw τ * ∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * V τ t =
      ∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * ∑ τ, mw τ * V τ t := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun τ _ => ((hS2 τ).2.2).const_mul (mw τ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
  have hΛT : ∑ τ, mw τ * ∫ t, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) * Tt t (gτ τ) =
      ∫ t, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) * ∑ τ, mw τ * Tt t (gτ τ) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun τ _ => (hi3 τ).const_mul (mw τ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
  have hintV : Integrable (fun t => GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * ∑ τ, mw τ * V τ t) := by
    have : Integrable (fun t => ∑ τ, mw τ * (GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * V τ t)) :=
      integrable_finset_sum _ fun τ _ => ((hS2 τ).2.2).const_mul (mw τ)
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
  have hdiff : (∑ τ, mw τ * ArtinGalois.AutomorphicHeckeAnalysis.testPolynomial T Tw n gc i π x Y (gτ τ)) - ArtinGalois.AutomorphicHeckeAnalysis.Rhs T Tw n gc π x =
      cm * (∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * ((∑ τ, mw τ * V τ t) - 1)) -
        cm * ∫ t, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) * ∑ τ, mw τ * Tt t (gτ τ) := by
    have hR : ArtinGalois.AutomorphicHeckeAnalysis.Rhs T Tw n gc π x = cm * ∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) := by
      rw [rhs_eq, ← hyp282]
    have e1 : ∀ (c : ℂ) (f : W.Mem i → ℂ), ∑ τ, mw τ * (c * f τ) = c * ∑ τ, mw τ * f τ := by
      intro c f; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    have e2 : ∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * ((∑ τ, mw τ * V τ t) - 1) =
        (∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * ∑ τ, mw τ * V τ t) - ∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) := by
      rw [← integral_sub hintV hyp283]; congr 1; funext t; ring
    have e3 : ∑ τ, mw τ * ArtinGalois.AutomorphicHeckeAnalysis.testPolynomial T Tw n gc i π x Y (gτ τ) =
        cm * (∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * ∑ τ, mw τ * V τ t) -
          cm * ∫ t, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) * ∑ τ, mw τ * Tt t (gτ τ) := by
      simp only [hval, mul_sub, Finset.sum_sub_distrib]
      rw [e1, e1, hΛV, hΛT]
    rw [hR, e3, e2]; ring
  rw [hdiff]
  have hprod0 : ∀ t : Fin m → ℝ, 0 ≤ ∏ a, Real.exp (-(t a) ^ 2 / 2) :=
    fun t => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hb1 : ‖∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * ((∑ τ, mw τ * V τ t) - 1)‖ ≤
      max K3 0 * (A * K * (1 / 2 : ℝ) ^ (-κ')) * Gm := by
    refine (norm_integral_le_of_norm_le (integrable_prod_exp_neg_sq_div_two.const_mul (max K3 0 * (A * K * (1 / 2 : ℝ) ^ (-κ'))))
      (Filter.Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
    · rw [norm_mul]
      calc ‖GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t)‖ * ‖(∑ τ, mw τ * V τ t) - 1‖
          ≤ (max K3 0 * ∏ a, Real.exp (-(t a) ^ 2 / 2)) * (A * K * (1 / 2 : ℝ) ^ (-κ')) :=
            mul_le_mul ((hK3 t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hprod0 t))) (he t)
              (norm_nonneg _) (mul_nonneg (le_max_right _ _) (hprod0 t))
        _ = max K3 0 * (A * K * (1 / 2 : ℝ) ^ (-κ')) * ∏ a, Real.exp (-(t a) ^ 2 / 2) := by ring
    · rw [integral_const_mul]
  have hKeB : ∀ a (z : ℂ), z.re = Bv → ‖(eps Tw i (π a) z)⁻¹‖ ≤ Ke a :=
    fun a z hz => hKe a z (by rw [hz, abs_of_nonneg (by linarith)])
  have hb2 : ‖∫ t, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) * ∑ τ, mw τ * Tt t (gτ τ)‖ ≤
      Kw * (∏ a, Ke a) * (A * K * Y ^ (-κ') + K * Y ^ (-(Bv - 1 - 1 / 2))) * Gm := by
    refine (norm_integral_le_of_norm_le
      (integrable_prod_exp_neg_sq_div_two.const_mul (Kw * (∏ a, Ke a) * (A * K * Y ^ (-κ') + K * Y ^ (-(Bv - 1 - 1 / 2)))))
      (Filter.Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
    · rw [norm_mul]
      calc ‖ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t)‖ * ‖∑ τ, mw τ * Tt t (gτ τ)‖
          ≤ (Kw * (∏ a, Ke a) * ∏ a, Real.exp (-(t a) ^ 2 / 2)) * (A * K * Y ^ (-κ') + K * Y ^ (-(Bv - 1 - 1 / 2))) :=
            mul_le_mul (hKw i Ke hKe0 hKeB t) (hT t) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hKw0 (Finset.prod_nonneg fun a _ => hKe0 a)) (hprod0 t))
        _ = Kw * (∏ a, Ke a) * (A * K * Y ^ (-κ') + K * Y ^ (-(Bv - 1 - 1 / 2))) * ∏ a, Real.exp (-(t a) ^ 2 / 2) := by
            ring
    · rw [integral_const_mul]
  calc ‖cm * (∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * ((∑ τ, mw τ * V τ t) - 1)) -
        cm * ∫ t, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) * ∑ τ, mw τ * Tt t (gτ τ)‖
      ≤ ‖cm‖ * (max K3 0 * (A * K * (1 / 2 : ℝ) ^ (-κ')) * Gm) +
          ‖cm‖ * (Kw * (∏ a, Ke a) * (A * K * Y ^ (-κ') + K * Y ^ (-(Bv - 1 - 1 / 2))) * Gm) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hb1 (norm_nonneg _)) (mul_le_mul_of_nonneg_left hb2 (norm_nonneg _))
    _ = _ := by ring

end ArtinGaloisProofs.SpectralSideMean
