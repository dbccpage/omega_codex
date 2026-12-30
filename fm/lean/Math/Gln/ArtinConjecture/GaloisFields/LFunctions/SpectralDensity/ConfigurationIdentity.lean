import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.AutomorphicFactors
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set NumberField
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem mul_density_eq_weight_mul_continuedMean (A : Ana) (hk : BaseField k) (R : ℕ) (Tw : Tower2 k) (n : ℕ) (hNR : R < Tw.N) (M₀ : ℝ)
    (hM₀ : th R ≤ 2 * M₀) {m : ℕ} (π : Fin m → (base T).Form) (hrR : ∀ a, (base T).rank (π a) ≤ R)
    (i : Fam Tw) (f : (W0 T Tw n gc).K → ℂ)
    (hex : ∃ G, IsMean (W0 T Tw n gc) (th R) i f π (fun a => (base T).star (π a)) G)
    (g : Fin m → ℂ → ℂ) (hgC : ∀ a, IsCompletedContinuation T Tw n gc (π a) (2 * M₀) (g a))
    (hAsS : ∀ a, IsAs (W0 T Tw n gc) 1 ((base T).star (π a)) (AsC (W0 T Tw n gc) 1 ((base T).star (π a))))
    (hDE1 : ∀ a b, IsEntireRankinSelbergExtension (W0 T Tw n gc) ((base T).star (π a)) (π b) (DEz (W0 T Tw n gc) ((base T).star (π a)) (π b)))
    (hDE2 : ∀ a b, IsEntireRankinSelbergExtension (W0 T Tw n gc) (π a) ((base T).star (π b)) (DEz (W0 T Tw n gc) (π a) ((base T).star (π b))))
    (hDE3 : ∀ a b, IsEntireRankinSelbergExtension (W0 T Tw n gc) (π a) (π b) (DEz (W0 T Tw n gc) (π a) (π b)))
    (hr1 : ∀ ρ : (base T).Form, 1 ≤ (base T).rank ρ)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ th R / 10) (t : Fin m → ℝ) :
    Phi (W0 T Tw n gc) π (fun a => eps Tw i (π a)) (th R) i f (dg σ t) * rhoP (W0 T Tw n gc) π g (dg σ t) =
      ((∏ a, om T Tw n gc i (π a) (line σ t a)) *
        ∏ a, ∏ b, if a < b then (W0 T Tw n gc).pf 0 (π a, line σ t a) (π b, line σ t b) else 1) *
      (W0 T Tw n gc).placewiseMean i f ((W0 T Tw n gc).J (List.ofFn fun a => (π a, line σ t a))) := by
  have hθ := th_pos R
  obtain ⟨-, hb41b⟩ := A.b41 k k' L K hS T gc hk
  have hrS : ∀ ρ : (base T).Form, (base T).rank ((base T).star ρ) = (base T).rank ρ := fun ρ => (hb41b ρ).2.1
  obtain ⟨-, Aγ, Kγ, Jγ, hγ⟩ := A.epsG k k' L K hS T gc hk R Tw hNR 2
  have hs : ∀ a, dg (σ : ℂ) t a = line σ t a := fun a => rfl
  have hre : ∀ a, (line σ t a).re = σ := fun a => by simp [line]
  have hreg : Reg (th R) 0 (dg (σ : ℂ) t, -dg (σ : ℂ) t) := by
    refine ⟨fun a => ?_, fun a => ?_⟩
    · simp [dg]; rw [abs_of_pos hσ0]; linarith
    · simp [dg]; linarith
  have hmean := continuedMean_eq_compactMean_of_region (W0 T Tw n gc) (th R) i f π hex (dg σ t) hreg
  have hg : ∀ a, g a (line σ t a) / line σ t a = gam Tw (π a) (line σ t a) *
      (AsC (W0 T Tw n gc) 1 ((base T).star (π a)) (-line σ t a) / (-line σ t a)) := by
    intro a
    refine g_gam (W0 T Tw n gc) (π a) (gam Tw (π a)) (th R) (2 * M₀) hθ hM₀ ?_ (g a) (hgC a).1 ?_
      (hγ (π a) (hrR a)).1 (hAsS a) _ (by rw [hre]; exact hσ0) (by rw [hre]; linarith)
    · rw [hrS]
      have h1 : ((base T).rank (π a) : ℝ) ≤ R := by exact_mod_cast hrR a
      show 1 / ((R : ℝ) ^ 2 + 1) ≤ 1 / (((base T).rank (π a) : ℝ) ^ 2 + 1)
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) ((base T).rank (π a))])
    · intro u h1 h2; exact (hgC a).2 u h1 h2
  have hpf : ∀ a b, pfE (W0 T Tw n gc) (π a, line σ t a) (π b, line σ t b) =
      (W0 T Tw n gc).pf 0 (π a, line σ t a) (π b, line σ t b) := by
    intro a b
    have hx : ∀ (p q : ℕ), p ≤ R → q ≤ R → -2 / ((max (p : ℝ) q) ^ 2 + 1) < -(2 * σ) :=
      fun p q hp hq => x0_lt R p q hp hq σ hσ1
    refine continuedPairFactor_eq_pairFactor _ rfl (π a) (π b) (hr1 _) (hr1 _) (hr1 _) (hDE1 a b) (hDE2 a b) (hDE3 a b) (hDE3 b a) _ _ ?_ ?_ ?_ ?_
    · have := hx ((base T).rank ((base T).star (π a))) ((base T).rank (π b)) (by rw [hrS]; exact hrR a) (hrR b)
      simp only [Complex.sub_re, Complex.neg_re, hre]; linarith
    · have := hx ((base T).rank (π a)) ((base T).rank ((base T).star (π b))) (hrR a) (by rw [hrS]; exact hrR b)
      simp only [Complex.add_re, hre]; linarith
    · have := hx _ _ (hrR a) (hrR b)
      simp only [Complex.sub_re, hre]; linarith
    · have := hx _ _ (hrR b) (hrR a)
      simp only [Complex.sub_re, hre]; linarith
  have hom : ∀ a, om T Tw n gc i (π a) (line σ t a) = eps Tw i (π a) (line σ t a) *
      (gam Tw (π a) (line σ t a) * (AsC (W0 T Tw n gc) 1 ((base T).star (π a)) (-line σ t a) / (-line σ t a)) *
        (AsC (W0 T Tw n gc) (-1) (π a) (line σ t a) / line σ t a) / ((W0 T Tw n gc).Res (π a) : ℂ)) := by
    intro a; unfold om
    rw [show (conjugateDualForm (π a) : (base T).Form) = (base T).star (π a) from rfl]
    ring
  unfold Phi rhoP
  simp only [hs] at hmean ⊢
  rw [hmean]
  simp_rw [hom, hpf]
  have e1 : ∀ a, g a (line σ t a) / line σ t a * (AsC (W0 T Tw n gc) (-1) (π a) (line σ t a) / line σ t a) /
      ((W0 T Tw n gc).Res (π a) : ℂ) = gam Tw (π a) (line σ t a) *
        (AsC (W0 T Tw n gc) 1 ((base T).star (π a)) (-line σ t a) / (-line σ t a)) *
        (AsC (W0 T Tw n gc) (-1) (π a) (line σ t a) / line σ t a) / ((W0 T Tw n gc).Res (π a) : ℂ) := by
    intro a; rw [hg a]
  simp_rw [e1]
  rw [Finset.prod_mul_distrib]
  ring

set_option maxHeartbeats 800000 in
theorem line_shift_single_configuration (A : Ana) (hk : BaseField k) (R r : ℕ) (hr : r < R) (Tw : Tower2 k) (n : ℕ) (hN : Tw.N = 2 * n + 1)
    (hNR : R < Tw.N) (M₀ M : ℝ) (hM1 : 1 ≤ M) (hM : M < 2 * M₀) (Ω : ConfigurationMeasure k) (c : Cf (base T) (r + 1)) (i : Fam Tw)
    (l : ℝ) (f : (W0 T Tw n gc).K → ℂ) (hf : f ∈ (W0 T Tw n gc).LenK i (max l 1)) (O : ℝ)
    (hL6 : ∃ K₁ : ℝ, ∀ (i : Fam Tw) (l : ℝ), 1 ≤ l → ∀ f ∈ (W0 T Tw n gc).LenK i l,
      ∀ (m m' : ℕ) (π : Fin m → (base T).Form) (ρ : Fin m' → (base T).Form),
      ∑ a, (base T).rank (π a) ≤ R → ∑ j, (base T).rank (ρ j) ≤ 2 * R →
      ∃ g, IsMean (W0 T Tw n gc) (th R) i f π ρ g ∧ ∀ σ z, 0 ≤ σ → σ ≤ M → Reg (th R) σ z →
        ‖g z‖ ≤ K₁ * l ^ (σ + O) * (W0 T Tw n gc).integralLpNorm 2 f)
    (g : Fin c.1 → ℂ → ℂ) (hgC : ∀ a, IsCompletedContinuation T Tw n gc (c.2.1 a) (2 * M₀) (g a))
    (hgB : ∀ a, ∃ A A' : ℝ, ∀ u : ℂ, -1 ≤ u.re → u.re ≤ M → ‖g a u‖ ≤ A * (1 + ‖u‖) ^ A')
    (hPb : ∀ F : (Fin c.1 → ℝ) → ℂ, Continuous F → HasCompactSupport F →
      ∫ t, F t * Ω.d c.2.1 t ∂Ω.ν c.2.1 = ((2 * Real.pi : ℂ) ^ c.1.val)⁻¹ * ∫ t, F t *
        (∏ a, g a (line M t a) / line M t a * Apm (-1) (sh ((W0 T Tw n gc).dat (c.2.1 a)) (line M t a)) /
          ((W0 T Tw n gc).Res (c.2.1 a) : ℂ)) *
        ∏ a, ∏ b, if a < b then pfE (W0 T Tw n gc) (c.2.1 a, line M t a) (c.2.1 b, line M t b) else 1)
    (hint : Integrable (fun t => (∏ a, eps Tw i (c.2.1 a) (line M t a)) *
      ContinuedMean (W0 T Tw n gc) (th R) i f c.2.1 (line M t)) (Ω.ν c.2.1))
    (σ : ℝ) (hσ : σ = th R / 20 ∨ σ = th R / 10)
    (hPcB : ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ (0 : ℝ) * ‖(∏ a, om T Tw n gc i (c.2.1 a) (line σ t a)) *
      ∏ a, ∏ b, if a < b then (W0 T Tw n gc).pf 0 (c.2.1 a, line σ t a) (c.2.1 b, line σ t b) else 1‖) ≠ ⊤) :
    ∫ t, (∏ a, eps Tw i (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i f c.2.1 (line M t) *
      Ω.d c.2.1 t ∂Ω.ν c.2.1 = ((2 * Real.pi : ℂ) ^ c.1.val)⁻¹ * ∫ t,
      ((∏ a, om T Tw n gc i (c.2.1 a) (line σ t a)) *
        ∏ a, ∏ b, if a < b then (W0 T Tw n gc).pf 0 (c.2.1 a, line σ t a) (c.2.1 b, line σ t b) else 1) *
      (W0 T Tw n gc).placewiseMean i f ((W0 T Tw n gc).J (List.ofFn fun a => (c.2.1 a, line σ t a))) := by
  have hθ := th_pos R
  have hθ1 := th_le_one R
  have hσ0 : 0 < σ := by rcases hσ with h | h <;> rw [h] <;> positivity
  have hσ1 : σ ≤ th R / 10 := by rcases hσ with h | h <;> rw [h] <;> linarith
  obtain ⟨A₀, hA₀⟩ := A.a4 k k' L K hS T hk
  obtain ⟨C4, hC4, h4all⟩ := hA₀ (max A₀ R) (le_max_left _ _)
  have h4 : (W0 T Tw n gc).A4 ⟨max A₀ R, 0, C4⟩ := h4all 0 Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩
  have hr1 : ∀ ρ : (base T).Form, 1 ≤ (base T).rank ρ := fun ρ => (h4.rank ρ).1
  have hrk : ∀ a, (base T).rank (c.2.1 a) ≤ r + 1 := fun a =>
    calc (base T).rank (c.2.1 a) ≤ ∑ b, (base T).rank (c.2.1 b) :=
          Finset.single_le_sum (f := fun b => (base T).rank (c.2.1 b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      _ = r + 1 := c.2.2
  have hrR : ∀ a, (base T).rank (c.2.1 a) ≤ R := fun a => by have := hrk a; omega
  obtain ⟨-, hb41b⟩ := A.b41 k k' L K hS T gc hk
  obtain ⟨hDE1, hDE2, hDE3, hnz, ⟨C1, N1, hN1, hD1⟩, ⟨C2, N2, hN2, hD2⟩, ⟨C3, N3, hN3, hD3⟩⟩ :=
    pairFactor_bounds_on_strip T gc A hk R Tw n M σ hM1 hσ0 hσ1 c.2.1 hrR
  obtain ⟨he, Ke, hKe⟩ := epsilonFactor_differentiable_and_bounded T A gc hk R Tw n hN hNR M c.2.1 hrR i
  obtain ⟨hAs, hAsS, CA, hAb⟩ := continuedAsai_norm_le_exp_rpow T gc A hk Tw n c.2.1
  obtain ⟨K6, hK6⟩ := hL6
  have hsum2 : ∑ a, (base T).rank ((base T).star (c.2.1 a)) ≤ 2 * R := by
    have e : ∑ a, (base T).rank ((base T).star (c.2.1 a)) = ∑ a, (base T).rank (c.2.1 a) :=
      Finset.sum_congr rfl fun a _ => (hb41b (c.2.1 a)).2.1
    rw [e, c.2.2]; omega
  obtain ⟨gm, hgm, hgmb⟩ := hK6 i (max l 1) (le_max_right _ _) f hf c.1 c.1 c.2.1 (fun a => (base T).star (c.2.1 a))
    (by rw [c.2.2]; omega) hsum2
  have hex : ∃ G, IsMean (W0 T Tw n gc) (th R) i f c.2.1 (fun a => (base T).star (c.2.1 a)) G := ⟨gm, hgm⟩
  set Km : ℝ := |K6| * (max l 1) ^ (M + |O|) * |(W0 T Tw n gc).integralLpNorm 2 f|
  have hKm : ∀ (t : Fin c.1 → ℝ) (w : ℂ), 0 ≤ w.re → w.re ≤ M →
      ‖ContinuedMean (W0 T Tw n gc) (th R) i f c.2.1 (dg w t)‖ ≤ Km := by
    intro t w h0 h1
    rw [continuedMean_diagonalPoint_eq (W0 T Tw n gc) (th R) hθ i f c.2.1 hgm t (by linarith)]
    have hreg : Reg (th R) w.re (dg w t, -dg w t) := by
      refine ⟨fun a => ?_, fun a => ?_⟩
      · simp [dg]; positivity
      · simp [dg]; positivity
    refine le_trans (hgmb w.re _ h0 h1 hreg) (le_trans (le_abs_self _) ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) (by linarith [le_abs_self O])
  obtain ⟨Cg, Ng, hNg, hgb⟩ := unif_bound {u : ℂ | -1 ≤ u.re ∧ u.re ≤ M} norm (fun u => norm_nonneg u)
    (fun a u => ‖g a u‖) fun a => by
      obtain ⟨A1, A2, hA⟩ := hgB a
      exact ⟨A1, A2, fun u hu => hA u hu.1 hu.2⟩
  have hid := mul_density_eq_weight_mul_continuedMean T gc A hk R Tw n hNR M₀ (by linarith) c.2.1 hrR i f hex g hgC hAsS hDE1 hDE2 hDE3 hr1 σ hσ0 hσ1
  have hintσ : Integrable (fun t => Phi (W0 T Tw n gc) c.2.1 (fun a => eps Tw i (c.2.1 a)) (th R) i f (dg σ t) *
      rhoP (W0 T Tw n gc) c.2.1 g (dg σ t)) := by
    have hc := H_cont (W := W0 T Tw n gc) (π := c.2.1) (fun a => eps Tw i (c.2.1 a)) he (th R) hθ i f hex g (2 * M₀)
      (fun a => (hgC a).1) hAs hDE1 hDE2 hDE3 hnz 0 σ hσ0 (by linarith)
    have hc' : Continuous fun t => Phi (W0 T Tw n gc) c.2.1 (fun a => eps Tw i (c.2.1 a)) (th R) i f (dg σ t) *
        rhoP (W0 T Tw n gc) c.2.1 g (dg σ t) := by
      convert hc using 2 with t
      simp
    refine ⟨hc'.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hb : ∀ t : Fin c.1 → ℝ, ‖Phi (W0 T Tw n gc) c.2.1 (fun a => eps Tw i (c.2.1 a)) (th R) i f (dg σ t) *
        rhoP (W0 T Tw n gc) c.2.1 g (dg σ t)‖ₑ ≤ ENNReal.ofReal Km * ENNReal.ofReal (Cc c.2.1 t ^ (0 : ℝ) *
          ‖(∏ a, om T Tw n gc i (c.2.1 a) (line σ t a)) *
          ∏ a, ∏ b, if a < b then (W0 T Tw n gc).pf 0 (c.2.1 a, line σ t a) (c.2.1 b, line σ t b) else 1‖) := by
      intro t
      rw [hid t, Real.rpow_zero, one_mul, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm_eq_enorm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hreg : Reg (th R) 0 (dg (σ : ℂ) t, -dg (σ : ℂ) t) := by
        refine ⟨fun a => ?_, fun a => ?_⟩
        · simp [dg]; rw [abs_of_pos hσ0]; linarith
        · simp [dg]; linarith
      have hm := continuedMean_eq_compactMean_of_region (W0 T Tw n gc) (th R) i f c.2.1 hex (dg σ t) hreg
      have e : ‖(W0 T Tw n gc).placewiseMean i f ((W0 T Tw n gc).J (List.ofFn fun a => (c.2.1 a, line σ t a)))‖ =
          ‖ContinuedMean (W0 T Tw n gc) (th R) i f c.2.1 (dg σ t)‖ := by rw [hm]; rfl
      rw [e]
      exact hKm t σ (by simpa using hσ0.le) (by simp; linarith)
    calc ∫⁻ t, ‖Phi (W0 T Tw n gc) c.2.1 (fun a => eps Tw i (c.2.1 a)) (th R) i f (dg σ t) *
          rhoP (W0 T Tw n gc) c.2.1 g (dg σ t)‖ₑ ≤ ∫⁻ t, ENNReal.ofReal Km * ENNReal.ofReal (Cc c.2.1 t ^ (0 : ℝ) *
          ‖(∏ a, om T Tw n gc i (c.2.1 a) (line σ t a)) *
          ∏ a, ∏ b, if a < b then (W0 T Tw n gc).pf 0 (c.2.1 a, line σ t a) (c.2.1 b, line σ t b) else 1‖) :=
          lintegral_mono hb
      _ = ENNReal.ofReal Km * ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ (0 : ℝ) *
          ‖(∏ a, om T Tw n gc i (c.2.1 a) (line σ t a)) *
          ∏ a, ∏ b, if a < b then (W0 T Tw n gc).pf 0 (c.2.1 a, line σ t a) (c.2.1 b, line σ t b) else 1‖) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hPcB)
  have hfin := Ω.fin c.1 c.2.1
  have := hfin.1
  have key := regulated_line_shift (W := W0 T Tw n gc) (π := c.2.1) (fun a => eps Tw i (c.2.1 a)) he (th R) hθ i f hex g (2 * M₀)
    (fun a => (hgC a).1) hAs hDE1 hDE2 hDE3 hnz σ M hσ0 (by linarith) hM hM1 Ke hKe Km hKm Cg Ng hNg
    (fun a u h1 h2 => hgb a u ⟨h1, h2⟩) CA hAb C1 N1 hN1 hD1 C2 N2 hN2 hD2 C3 N3 hN3 hD3 (Ω.ν c.2.1) (Ω.d c.2.1)
    hfin.2.1 hfin.2.2 _ hPb hint hintσ
  rw [show (∫ t, (∏ a, eps Tw i (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i f c.2.1 (line M t) *
      Ω.d c.2.1 t ∂Ω.ν c.2.1) = ∫ t, Phi (W0 T Tw n gc) c.2.1 (fun a => eps Tw i (c.2.1 a)) (th R) i f (dg M t) *
      Ω.d c.2.1 t ∂Ω.ν c.2.1 from rfl, key]
  congr 1
  exact integral_congr_ae (Eventually.of_forall hid)

end ArtinGaloisProofs.a12_s4
