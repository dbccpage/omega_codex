import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.BoundedMeasurableNorms
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.Masses
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SpectralMassNewtonSums
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places

theorem choose_zero (x₀ : ℝ) (hx₁ : -1 ≤ x₀) (hx₀ : x₀ < 0) (c : ℂ → ℂ) (hc : ∀ z, c z = z / (z + 1))
    (F g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hF : ∀ z : ℂ, 0 < z.re → g z = z * F z) :
    (if h : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | x₀ < z.re} ∧ ∀ z : ℂ, 0 < z.re → G z = c z * F z
      then h.choose 0 else 0) = g 0 := by
  have hopen : IsOpen {z : ℂ | x₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hne : ∀ z : ℂ, x₀ < z.re → z + 1 ≠ 0 := fun z hz h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hG : AnalyticOnNhd ℂ (fun z => g z / (z + 1)) {z | x₀ < z.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    intro z hz
    exact ((hg z).div (differentiableAt_id.add_const 1) (hne z hz)).differentiableWithinAt
  have hGF : ∀ z : ℂ, 0 < z.re → (fun z => g z / (z + 1)) z = c z * F z := fun z hz => by
    simp only
    rw [hF z hz, hc]
    ring
  have hex : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | x₀ < z.re} ∧ ∀ z : ℂ, 0 < z.re → G z = c z * F z :=
    ⟨_, hG, hGF⟩
  rw [dif_pos hex]
  obtain ⟨hA, hE⟩ := hex.choose_spec
  have h1 : (1 : ℂ) ∈ {z : ℂ | x₀ < z.re} := by
    show x₀ < (1 : ℂ).re
    simp only [Complex.one_re]
    linarith
  have hev : hex.choose =ᶠ[𝓝 (1 : ℂ)] fun z => g z / (z + 1) := by
    have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)] with z hz
    rw [hE z hz]
    exact (hGF z hz).symm
  have heq := hA.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt (r := x₀)).isPreconnected h1 hev
  have h0 : (0 : ℂ) ∈ {z : ℂ | x₀ < z.re} := by
    show x₀ < (0 : ℂ).re
    simpa using hx₀
  rw [heq h0]
  simp

theorem place_conj₃ {B : Places} (p : B.P) : pl (bar p) = pl p := by
  by_cases h : B.split (pl p)
  · have e : bar p = ⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ := dif_pos h
    rw [e]
    rfl
  · have e : bar p = p := dif_neg h
    rw [e]

theorem deg_bar {B : Places} (p : B.P) : deg (bar p) = deg p := by
  by_cases h : B.split (pl p)
  · have e : bar p = ⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ := dif_pos h
    rw [e]
    rfl
  · have e : bar p = p := dif_neg h
    rw [e]

theorem norm_conj_primePower {B : Places} (p : B.P) : nm (bar p) = nm p := by
  unfold nm
  rw [place_conj₃, deg_bar]

theorem real_zero {B : Places} (a : B.P → ℂ) (g : ℂ → ℂ) (hg : Continuous g)
    (hF : ∀ z : ℂ, 0 < z.re → g z = z * D (sh a z) (st a)) : ((‖g 0‖ : ℝ) : ℂ) = g 0 := by
  have hpos : ∀ t : ℝ, 0 < t →
      g t = ((t * Real.exp (∑' p, ‖a p‖ ^ 2 * (nm p : ℝ) ^ (-t)) : ℝ) : ℂ) := by
    intro t ht
    rw [hF t (by simpa using ht)]
    unfold D pr
    have e : ∀ p : B.P, sh a t p * st a (bar p) = ((‖a p‖ ^ 2 * (nm p : ℝ) ^ (-t) : ℝ) : ℂ) := by
      intro p
      simp only [sh, st, ArtinGaloisProofs.a12_l1d.bar_bar]
      rw [mul_right_comm, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _)]
      push_cast
      ring
    simp only [e]
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_exp, Complex.ofReal_mul]
  have hS : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)
  have ht : Tendsto (fun t : ℝ => g t) (𝓝[>] 0) (𝓝 (g 0)) := by
    have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [Complex.ofReal_zero] at h1
    exact (hg.tendsto 0).comp h1
  have hmem : g 0 ∈ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
    refine hS.mem_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t htp
    rw [hpos t htp]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    exact mul_nonneg (le_of_lt htp) (Real.exp_pos _).le
  obtain ⟨him, hre⟩ := hmem
  generalize hx : g 0 = x at him hre
  have e : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [e, Complex.norm_real, Real.norm_of_nonneg hre]

theorem asai_plus_mul_asai_minus {B : Base} (b : B.P → ℂ) : Apm 1 b * Apm (-1) b = Complex.exp (pr b b) := by
  unfold Apm
  rw [← Complex.exp_add]
  congr 1
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
  ring

theorem pr_sh_half_sh_half {B : Places} (a : B.P → ℂ) (ha : ∀ p, a (bar p) = conj (a p)) (z : ℂ) (hz : z ≠ 0) :
    pr (sh a (z / 2)) (sh a (z / 2)) = pr (sh a z) (st a) := by
  unfold pr
  congr 1
  funext p
  simp only [sh, st, ArtinGaloisProofs.a12_l1d.bar_bar, ha, norm_conj_primePower]
  have hc : (nm p : ℂ) ^ (-(z / 2)) * (nm p : ℂ) ^ (-(z / 2)) = (nm p : ℂ) ^ (-z) := by
    by_cases h0 : (nm p : ℂ) = 0
    · have hz2 : -(z / 2) ≠ 0 := by
        intro h; apply hz; linear_combination -2 * h
      rw [h0, Complex.zero_cpow hz2, Complex.zero_cpow (neg_ne_zero.2 hz)]
      ring
    · rw [← Complex.cpow_add _ _ h0]
      ring_nf
  linear_combination (a p * conj (a p)) * hc

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem localTrace_conj {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) (g : W.K) :
    W.tracePowerAtPrime i (bar p) g = conj (W.tracePowerAtPrime i p g) := by
  by_cases h : B.split (pl p)
  · obtain ⟨e1, e2, e3⟩ := ArtinGaloisProofs.A6Poly.bar_split p h
    simp only [TowerWithFamilies.tracePowerAtPrime, e2]
    rw [e3]
    generalize hv : pl (bar p) = v
    rw [e1] at hv
    subst hv
    cases p.1.2.1 <;> simp [h]
  · rw [ArtinGaloisProofs.A6Poly.bar_inert p h]
    simp only [TowerWithFamilies.tracePowerAtPrime, h, if_false]
    have := ArtinGaloisProofs.A6Poly.trace_real h ((g (pl p)) ^ deg p)
    simp only [SubmonoidClass.coe_pow] at this
    exact this.symm

theorem dat_bar (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Tw : Tower2 k) (n : ℕ) (i : Fam Tw)
    (τ : Mem Tw i) (π : Form k) (hm : ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses.Match T gc Tw n i τ π) (p : (base T).P) :
    (W0 T Tw n gc).dat π (bar p) = conj ((W0 T Tw n gc).dat π p) := by
  by_cases hp : pl p ∈ (W0 T Tw n gc).S
  · have hp' : pl (bar p) ∈ (W0 T Tw n gc).S := by rw [place_conj₃]; exact hp
    simp only [TowerWithFamilies.dat, off, if_pos hp, if_pos hp', map_zero]
  · have hp' : pl (bar p) ∉ (W0 T Tw n gc).S := by rw [place_conj₃]; exact hp
    have ht := localTrace_conj (W0 T Tw n gc) i p ((W0 T Tw n gc).ev i τ).2
    rw [hm.2 (bar p) hp', hm.2 p hp, ht, deg_bar, norm_conj_primePower, map_div₀, Complex.conj_ofReal]

theorem continuedPairSeries_zero_eq (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (π : Form k)
    (hr : 1 ≤ (base T).rank π) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hF : ∀ z : ℂ, 0 < z.re → g z = z * D (sh ((W0 T Tw n gc).dat π) z) (st ((W0 T Tw n gc).dat π))) :
    (W0 T Tw n gc).DD π π 0 = g 0 := by
  have hr' : (1 : ℝ) ≤ (base T).rank π := by exact_mod_cast hr
  have hx : -1 ≤ -2 / ((max ((base T).rank π : ℝ) ((base T).rank π : ℝ)) ^ 2 + 1) := by
    rw [max_self, neg_div, neg_le_neg_iff, div_le_one (by positivity)]
    nlinarith
  have hx0 : -2 / ((max ((base T).rank π : ℝ) ((base T).rank π : ℝ)) ^ 2 + 1) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by positivity)
  show DDc (base T) (PlacesOfRealSubfield Tw) π π 0 = g 0
  unfold DDc
  exact choose_zero _ hx hx0 _ (fun z => if_pos rfl) _ g hg hF
end
end ArtinGaloisProofs.SpectralMassNewtonSums
