import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.ExponentialProduct
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

def GaussianGammaAsaiIntegrand {m : ℕ} (π : Fin m → Form k) (x u : Fin m → ℂ) : ℂ :=
  g0 x u * dif π u * (∏ a, gam Tw (π a) (u a)) * Apm 1 (∑ a, sh ((W0 T Tw n gc).dat (conjugateDualForm (π a))) (-u a))

theorem rhs_eq {m : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.Rhs T Tw n gc π x = ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-2) t) := by
  rfl

theorem wt_eq (i : Fam Tw) {m : ℕ} (π : Fin m → Form k) (x u : Fin m → ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x u = g0 x u * dif π u * (∏ a, (eps Tw i (π a) (u a))⁻¹) *
      Apm 1 (scaledShiftDatum (fun a => (W0 T Tw n gc).dat (π a)) 1 u) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.wt ArtinGalois.AutomorphicHeckeAnalysis.bd dif
  rw [sum_sh_eq, Finset.prod_inv_distrib]

theorem step_S1 (hB : (places k).HasBoundedNormMultiplicity) (i : Fam Tw) {m : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (Y : ℝ) (hY : 0 < Y)
    (Bv : ℝ) (hBv : 2 ≤ Bv) (Kd : ℝ) (hKd : 0 ≤ Kd) (hd : ∀ a p, ‖(W0 T Tw n gc).dat (π a) p‖ ≤ Kd)
    (Nx : ℝ) (hx : ∀ p g, ‖(W0 T Tw n gc).x i p g‖ ≤ Nx)
    (heps : ∀ a, Differentiable ℂ (eps Tw i (π a))) (hne : ∀ a z, eps Tw i (π a) z ≠ 0)
    (Ke : ℝ) (hKe : ∀ a z, |z.re| ≤ Bv → ‖(eps Tw i (π a) z)⁻¹‖ ≤ Ke) (g : (W0 T Tw n gc).K) :
    ArtinGalois.AutomorphicHeckeAnalysis.testPolynomial T Tw n gc i π x Y g = ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) *
      weightedMonomialSum (W0 T Tw n gc) i (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t)) (cutoffWeight Y) g ∧
    Integrable (fun t => ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) *
      weightedMonomialSum (W0 T Tw n gc) i (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t)) (cutoffWeight Y) g) := by
  set d : Fin m → (base T).P → ℂ := fun a => (W0 T Tw n gc).dat (π a)
  set E : (Fin m → ℂ) → ℂ := fun u => Apm 1 (scaledShiftDatum d 1 u) * weightedMonomialSum (W0 T Tw n gc) i (scaledShiftDatum d 1 u) (cutoffWeight Y) g
  have hform : ∀ u, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x u * weightedMonomialSum (W0 T Tw n gc) i (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π u) (cutoffWeight Y) g =
      g0 x u * dif π u * (∏ a, (fun z => (eps Tw i (π a) z)⁻¹) (u a)) * E u := by
    intro u; rw [wt_eq]; unfold ArtinGalois.AutomorphicHeckeAnalysis.bd; rw [sum_sh_eq]; simp only [E]; ring
  obtain ⟨⟨CE, hCE⟩, hEc, hEd⟩ := asaiProduct_mul_truncation_differentiableOn (W0 T Tw n gc) hB i d Kd hKd hd Nx hx Y hY g
  have hhd : ∀ a, DifferentiableOn ℂ (fun z => (eps Tw i (π a) z)⁻¹) {z : ℂ | 2 - 1 / 2 < z.re ∧ z.re < Bv + 1 / 2} :=
    fun a => ((heps a).differentiableOn).inv fun z _ => hne a z
  have hhb : ∀ a (z : ℂ), 2 ≤ z.re → z.re ≤ Bv → ‖(fun z => (eps Tw i (π a) z)⁻¹) z‖ ≤ Ke * (1 + |z.im|) ^ 0 := by
    intro a z h1 h2; simp only [pow_zero, mul_one]; exact hKe a z (abs_le.mpr ⟨by linarith, h2⟩)
  have hEc' : ContinuousOn E {u | ∀ a, 2 ≤ (u a).re ∧ (u a).re ≤ Bv} := hEc.mono fun u hu a => (hu a).1
  have hEd' : ∀ u : Fin m → ℂ, (∀ a, 2 ≤ (u a).re ∧ (u a).re ≤ Bv) → ∀ k,
      DifferentiableOn ℂ (fun z => E (Function.update u k z)) {z : ℂ | 2 - 1 / 2 < z.re ∧ z.re < Bv + 1 / 2} :=
    fun u hu k => (hEd u k fun a => (hu a).1).mono fun z hz => by simp only [Set.mem_ofPred_eq]; linarith [hz.1]
  have hEb' : ∀ u : Fin m → ℂ, (∀ a, 2 ≤ (u a).re ∧ (u a).re ≤ Bv) → ‖E u‖ ≤ CE := fun u hu => hCE u fun a => (hu a).1
  have hsh := gen_shift x π (fun a z => (eps Tw i (π a) z)⁻¹) E 2 Bv (1 / 2) (by norm_num) hBv hhd Ke 0 hhb hEc' hEd'
    CE hEb' 2 Bv ⟨le_rfl, hBv⟩ ⟨hBv, le_rfl⟩
  have hint := (gen_props x π (fun a z => (eps Tw i (π a) z)⁻¹) E 2 Bv (1 / 2) (by norm_num) hBv hhd Ke 0 hhb hEc'
    CE hEb' Bv ⟨hBv, le_rfl⟩).2
  refine ⟨?_, ?_⟩
  · unfold ArtinGalois.AutomorphicHeckeAnalysis.testPolynomial
    congr 1
    have e1 : ∀ t, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line 2 t) *
        cut (QuadraticExpSeries fun p h => (W0 T Tw n gc).x i p h) (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line 2 t)) Y g =
        g0 x (line 2 t) * dif π (line 2 t) * (∏ a, (fun z => (eps Tw i (π a) z)⁻¹) (line 2 t a)) * E (line 2 t) := by
      intro t; rw [cut_eval (W0 T Tw n gc) hB i _ Y hY g, hform]
    simp only [e1, hform]
    exact hsh
  · simp only [hform]; exact hint


theorem step_S2 (hB : (places k).HasBoundedNormMultiplicity) (i : Fam Tw) {m : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ)
    (τ : Mem Tw i) (Bv : ℝ) (hBv : 2 ≤ Bv) (Kd : ℝ) (hKd : 0 ≤ Kd)
    (hd : ∀ a p, ‖(W0 T Tw n gc).dat (π a) p‖ ≤ Kd) (hd' : ∀ a p, ‖(W0 T Tw n gc).dat (conjugateDualForm (π a)) p‖ ≤ Kd)
    (Nx : ℝ) (hx : ∀ p g, ‖(W0 T Tw n gc).x i p g‖ ≤ Nx)
    (heps : ∀ a, Differentiable ℂ (eps Tw i (π a))) (hne : ∀ a z, eps Tw i (π a) z ≠ 0)
    (Ke : ℝ) (hKe0 : 0 ≤ Ke) (hKe : ∀ a z, |z.re| ≤ Bv → ‖(eps Tw i (π a) z)⁻¹‖ ≤ Ke)
    (G G' : Fin m → ℂ → ℂ) (hG : ∀ a, Differentiable ℂ (G a)) (hGo : ∀ a, ArtinGalois.AutomorphicAnalyticInputs.FinOrd (G a))
    (hGl : ∀ a u, 1 / 2 < u.re → G a u = PartialRankinSelbergEulerProduct T Tw n gc i τ (π a) u)
    (hG'l : ∀ a u, 1 / 2 < u.re → G' a u = PartialRankinSelbergEulerProduct T Tw n gc i τ (conjugateDualForm (π a)) u)
    (hfe : ∀ a u, u.re ≤ 0 → G a u = eps Tw i (π a) u * gam Tw (π a) u * G' a (-u)) :
    (∫ t, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) *
        (W0 T Tw n gc).NormalizedExponentialFunction i (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t)) ((W0 T Tw n gc).ev i τ).2) =
      (∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) *
        (W0 T Tw n gc).NormalizedExponentialFunction i (∑ a, sh ((W0 T Tw n gc).dat (conjugateDualForm (π a))) (-line (-Bv) t a)) ((W0 T Tw n gc).ev i τ).2) ∧
    Integrable (fun t => ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) *
        (W0 T Tw n gc).NormalizedExponentialFunction i (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t)) ((W0 T Tw n gc).ev i τ).2) ∧
    Integrable (fun t => GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) *
        (W0 T Tw n gc).NormalizedExponentialFunction i (∑ a, sh ((W0 T Tw n gc).dat (conjugateDualForm (π a))) (-line (-Bv) t a)) ((W0 T Tw n gc).ev i τ).2) := by
  set W := W0 T Tw n gc
  set gτ := (W.ev i τ).2
  set d : Fin m → (base T).P → ℂ := fun a => W.dat (π a)
  set d' : Fin m → (base T).P → ℂ := fun a => W.dat (conjugateDualForm (π a))
  set h : Fin m → ℂ → ℂ := fun a z => (eps Tw i (π a) z)⁻¹ * G a z
  have hxτ : ∀ p, ‖W.x i p gτ‖ ≤ Nx := fun p => hx p gτ
  have eqB : ∀ t : Fin m → ℝ, ArtinGalois.AutomorphicHeckeAnalysis.wt T Tw n gc i π x (line Bv t) * W.NormalizedExponentialFunction i (ArtinGalois.AutomorphicHeckeAnalysis.bd T Tw n gc π (line Bv t)) gτ =
      g0 x (line Bv t) * dif π (line Bv t) * (∏ a, h a (line Bv t a)) * (fun _ => (1 : ℂ)) (line Bv t) := by
    intro t
    set u := line Bv t
    have hre : ∀ a, Bv ≤ ((1 : ℂ) * u a).re := fun a => by simp [u, line_re]
    have hp := prod_exp_tsum W hB i gτ d 1 u Kd hd Bv (by linarith) hre Nx hxτ
    simp only [one_mul] at hp
    have hG1 : ∀ a, G a (u a) = PartialRankinSelbergEulerProduct T Tw n gc i τ (π a) (u a) := fun a => hGl a _ (by simp [u, line_re]; linarith)
    have hLS : ∏ a, G a (u a) = Apm 1 (scaledShiftDatum d 1 u) * W.NormalizedExponentialFunction i (scaledShiftDatum d 1 u) gτ := by
      rw [← hp]; exact Finset.prod_congr rfl fun a _ => by rw [hG1]; rfl
    rw [wt_eq]; unfold ArtinGalois.AutomorphicHeckeAnalysis.bd; rw [sum_sh_eq]
    simp only [h, Finset.prod_mul_distrib, hLS]; ring
  have eqmB : ∀ t : Fin m → ℝ, g0 x (line (-Bv) t) * dif π (line (-Bv) t) * (∏ a, h a (line (-Bv) t a)) *
      (fun _ => (1 : ℂ)) (line (-Bv) t) =
      GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) * W.NormalizedExponentialFunction i (∑ a, sh (W.dat (conjugateDualForm (π a))) (-line (-Bv) t a)) gτ := by
    intro t
    set u := line (-Bv) t
    have hre : ∀ a, Bv ≤ ((-1 : ℂ) * u a).re := fun a => by simp [u, line_re]
    have hp := prod_exp_tsum W hB i gτ d' (-1) u Kd hd' Bv (by linarith) hre Nx hxτ
    simp only [neg_one_mul] at hp
    have hh : ∀ a, h a (u a) = gam Tw (π a) (u a) * PartialRankinSelbergEulerProduct T Tw n gc i τ (conjugateDualForm (π a)) (-u a) := by
      intro a
      have hr : (u a).re = -Bv := by simp [u, line_re]
      simp only [h]
      rw [hfe a (u a) (by rw [hr]; linarith), hG'l a (-u a) (by rw [Complex.neg_re, hr]; linarith)]
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hne a _), one_mul]
    have hLS : ∏ a, PartialRankinSelbergEulerProduct T Tw n gc i τ (conjugateDualForm (π a)) (-u a) = Apm 1 (scaledShiftDatum d' (-1) u) * W.NormalizedExponentialFunction i (scaledShiftDatum d' (-1) u) gτ := by
      rw [← hp]; rfl
    unfold GaussianGammaAsaiIntegrand
    rw [sum_sh_neg_eq]
    simp only [hh, Finset.prod_mul_distrib, hLS]; ring
  have hfo : ∀ a, ∃ C : ℝ, ∃ N : ℕ, ∀ s : ℂ, -Bv ≤ s.re → s.re ≤ Bv → ‖G a s‖ ≤ C * (1 + |s.im|) ^ N :=
    fun a => hGo a (-Bv) Bv
  choose Ca Na hCN using hfo
  set N : ℕ := Finset.univ.sup Na
  set Ch : ℝ := Ke * ∑ a, |Ca a|
  have hhd : ∀ a, DifferentiableOn ℂ (h a) {z : ℂ | -Bv - 1 < z.re ∧ z.re < Bv + 1} :=
    fun a => (((heps a).differentiableOn).inv fun z _ => hne a z).mul (hG a).differentiableOn
  have hhb : ∀ a (z : ℂ), -Bv ≤ z.re → z.re ≤ Bv → ‖h a z‖ ≤ Ch * (1 + |z.im|) ^ N := by
    intro a z h1 h2
    simp only [h, norm_mul]
    have e1 := hKe a z (abs_le.mpr ⟨h1, h2⟩)
    have e2 := hCN a z h1 h2
    have e3 : Ca a ≤ ∑ a, |Ca a| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |Ca a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
    have e4 : (1 + |z.im|) ^ Na a ≤ (1 + |z.im|) ^ N :=
      pow_le_pow_right₀ (by linarith [abs_nonneg z.im]) (Finset.le_sup (f := Na) (Finset.mem_univ a))
    have hS0 : 0 ≤ ∑ a, |Ca a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc ‖(eps Tw i (π a) z)⁻¹‖ * ‖G a z‖ ≤ Ke * (Ca a * (1 + |z.im|) ^ Na a) :=
          mul_le_mul e1 e2 (norm_nonneg _) hKe0
      _ ≤ Ke * ((∑ a, |Ca a|) * (1 + |z.im|) ^ N) :=
          mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right e3 (by positivity))
            (mul_le_mul_of_nonneg_left e4 hS0)) hKe0
      _ = Ch * (1 + |z.im|) ^ N := by ring
  have hEc : ContinuousOn (fun _ : Fin m → ℂ => (1 : ℂ)) {u | ∀ a, -Bv ≤ (u a).re ∧ (u a).re ≤ Bv} :=
    continuousOn_const
  have hEd : ∀ u : Fin m → ℂ, (∀ a, -Bv ≤ (u a).re ∧ (u a).re ≤ Bv) → ∀ k,
      DifferentiableOn ℂ (fun z => (fun _ : Fin m → ℂ => (1 : ℂ)) (Function.update u k z))
        {z : ℂ | -Bv - 1 < z.re ∧ z.re < Bv + 1} := fun _ _ _ => differentiableOn_const _
  have hEb : ∀ u : Fin m → ℂ, (∀ a, -Bv ≤ (u a).re ∧ (u a).re ≤ Bv) → ‖(fun _ : Fin m → ℂ => (1 : ℂ)) u‖ ≤ 1 :=
    fun _ _ => by simp
  have hsh := gen_shift x π h (fun _ => 1) (-Bv) Bv 1 one_pos (by linarith) hhd Ch N hhb hEc hEd 1 hEb Bv (-Bv)
    ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  have hi1 := (gen_props x π h (fun _ => 1) (-Bv) Bv 1 one_pos (by linarith) hhd Ch N hhb hEc 1 hEb Bv
    ⟨by linarith, le_rfl⟩).2
  have hi2 := (gen_props x π h (fun _ => 1) (-Bv) Bv 1 one_pos (by linarith) hhd Ch N hhb hEc 1 hEb (-Bv)
    ⟨le_rfl, by linarith⟩).2
  refine ⟨(integral_congr_ae (Filter.Eventually.of_forall eqB)).trans
    (hsh.trans (integral_congr_ae (Filter.Eventually.of_forall eqmB))),
    hi1.congr (Filter.Eventually.of_forall fun t => (eqB t).symm),
    hi2.congr (Filter.Eventually.of_forall fun t => eqmB t)⟩

theorem gaussianGammaAsaiIntegrand_eq_scaledShiftDatum {m : ℕ} (π : Fin m → Form k) (x u : Fin m → ℂ) :
    GaussianGammaAsaiIntegrand T Tw n gc π x u = g0 x u * dif π u * (∏ a, gam Tw (π a) (u a)) *
      Apm 1 (scaledShiftDatum (fun a => (W0 T Tw n gc).dat (conjugateDualForm (π a))) (-1) u) := by
  unfold GaussianGammaAsaiIntegrand; rw [sum_sh_neg_eq]

theorem step_S3 (hB : (places k).HasBoundedNormMultiplicity) {m : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (Bv : ℝ) (hBv : 2 ≤ Bv)
    (Kd : ℝ) (hKd : 0 ≤ Kd) (hd' : ∀ a p, ‖(W0 T Tw n gc).dat (conjugateDualForm (π a)) p‖ ≤ Kd)
    (θ : ℝ) (hθ : 0 < θ) (hgd : ∀ a, DifferentiableOn ℂ (gam Tw (π a)) {u : ℂ | u.re < θ})
    (Cg : ℝ) (Ng : ℕ) (hgb : ∀ a (z : ℂ), -Bv ≤ z.re → z.re ≤ -2 → ‖gam Tw (π a) z‖ ≤ Cg * (1 + |z.im|) ^ Ng) :
    (∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t) = ∫ t, GaussianGammaAsaiIntegrand T Tw n gc π x (line (-2) t)) ∧
    Integrable (fun t => GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t)) ∧
    ∃ K3, ∀ t, ‖GaussianGammaAsaiIntegrand T Tw n gc π x (line (-Bv) t)‖ ≤ K3 * ∏ a, Real.exp (-(t a) ^ 2 / 2) := by
  set d' : Fin m → (base T).P → ℂ := fun a => (W0 T Tw n gc).dat (conjugateDualForm (π a))
  obtain ⟨⟨Ca, hCa⟩, hAc, hAd⟩ := asaiProduct_bounded_continuous_differentiableOn hB d' Kd hKd hd' (-1) (3 / 2) (by norm_num)
  have hbox : ∀ u : Fin m → ℂ, (∀ a, -Bv ≤ (u a).re ∧ (u a).re ≤ -2) → ∀ a, (3 / 2 : ℝ) ≤ ((-1 : ℂ) * u a).re := by
    intro u hu a; simp only [neg_one_mul, Complex.neg_re]; linarith [(hu a).2]
  have hhd : ∀ a, DifferentiableOn ℂ (gam Tw (π a)) {z : ℂ | -Bv - 1 / 2 < z.re ∧ z.re < -2 + 1 / 2} :=
    fun a => (hgd a).mono fun z hz => by simp only [Set.mem_ofPred_eq] at hz ⊢; linarith [hz.2]
  have hEc : ContinuousOn (fun u => Apm 1 (scaledShiftDatum d' (-1) u)) {u | ∀ a, -Bv ≤ (u a).re ∧ (u a).re ≤ -2} :=
    hAc.mono fun u hu => hbox u hu
  have hEd : ∀ u : Fin m → ℂ, (∀ a, -Bv ≤ (u a).re ∧ (u a).re ≤ -2) → ∀ k,
      DifferentiableOn ℂ (fun z => Apm 1 (scaledShiftDatum d' (-1) (Function.update u k z)))
        {z : ℂ | -Bv - 1 / 2 < z.re ∧ z.re < -2 + 1 / 2} := by
    intro u hu k
    refine (hAd u k fun a _ => hbox u hu a).mono fun z hz => ?_
    simp only [Set.mem_ofPred_eq, neg_one_mul, Complex.neg_re] at hz ⊢; linarith [hz.2]
  have hEb : ∀ u : Fin m → ℂ, (∀ a, -Bv ≤ (u a).re ∧ (u a).re ≤ -2) → ‖Apm 1 (scaledShiftDatum d' (-1) u)‖ ≤ Ca :=
    fun u hu => hCa u (hbox u hu)
  have hsh := gen_shift x π (fun a => gam Tw (π a)) (fun u => Apm 1 (scaledShiftDatum d' (-1) u)) (-Bv) (-2) (1 / 2)
    (by norm_num) (by linarith) hhd Cg Ng hgb hEc hEd Ca hEb (-Bv) (-2) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  obtain ⟨⟨K3, hK3⟩, hint⟩ := gen_props x π (fun a => gam Tw (π a)) (fun u => Apm 1 (scaledShiftDatum d' (-1) u)) (-Bv) (-2)
    (1 / 2) (by norm_num) (by linarith) hhd Cg Ng hgb hEc Ca hEb (-Bv) ⟨le_rfl, by linarith⟩
  have e : ∀ u, GaussianGammaAsaiIntegrand T Tw n gc π x u = g0 x u * dif π u * (∏ a, (fun a => gam Tw (π a)) a (u a)) *
      (fun u => Apm 1 (scaledShiftDatum d' (-1) u)) u := fun u => gaussianGammaAsaiIntegrand_eq_scaledShiftDatum T Tw n gc π x u
  refine ⟨?_, ?_, K3, fun t => by rw [e]; exact hK3 t⟩
  · simp only [e]; exact hsh
  · simp only [e]; exact hint

end ArtinGaloisProofs.SpectralSideMean
