import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.Approximation
import Gln.ArtinConjecture.GaloisFields.LFunctions.LandauLemma.LogarithmContinuation
set_option autoImplicit false
open Filter Topology Complex Metric NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.e_landau
open ArtinGalois.Pair
variable {F : Type} [Field F] [NumberField F]

theorem q_gt (v : RamanujanSelberg.Pl F) : (1 : ℝ) < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

def lg (p : RamanujanSelberg.Pl F × ℕ) : ℝ := (p.2 + 1 : ℝ) * Real.log (RamanujanSelberg.q p.1)

def cf (a a' : Dat F) (p : RamanujanSelberg.Pl F × ℕ) : ℂ :=
  a p.1 (p.2 + 1) * star (a' p.1 (p.2 + 1)) / (((p.2 + 1 : ℝ) * Real.exp (lg p) : ℝ) : ℂ)

def cfr (a : Dat F) (p : RamanujanSelberg.Pl F × ℕ) : ℝ := ‖a p.1 (p.2 + 1)‖ ^ 2 / ((p.2 + 1 : ℝ) * Real.exp (lg p))

theorem logPrimePower_nonneg (p : RamanujanSelberg.Pl F × ℕ) : 0 ≤ lg p := mul_nonneg (by positivity) (Real.log_nonneg (q_gt p.1).le)

theorem term_eq (a a' : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) : term a a' z p = cf a a' p * cexp (-(lg p : ℂ) * z) := by
  have hq : (0 : ℝ) < RamanujanSelberg.q p.1 := lt_trans one_pos (q_gt p.1)
  rw [term, cf, Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), ← Complex.ofReal_log hq.le, neg_mul,
    Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_exp, lg]
  push_cast
  rw [show ((Real.log (RamanujanSelberg.q p.1) : ℂ) * (((p.2 : ℂ) + 1) * (1 + z)))
    = ((p.2 : ℂ) + 1) * (Real.log (RamanujanSelberg.q p.1) : ℂ) + ((p.2 : ℂ) + 1) * (Real.log (RamanujanSelberg.q p.1) : ℂ) * z by ring, Complex.exp_add]
  field_simp

theorem Z_eq (a a' : Dat F) : Z a a' = ser (cf a a') lg := by
  funext z; exact tsum_congr (term_eq a a' z)

theorem zero_le_cfr (a : Dat F) (p : RamanujanSelberg.Pl F × ℕ) : 0 ≤ cfr a p := by unfold cfr; positivity

theorem cf_self_eq_ofReal_cfr (a : Dat F) : cf a a = fun p => (cfr a p : ℂ) := by
  funext p
  rw [cf, cfr, Complex.ofReal_div, Complex.star_def, Complex.mul_conj']
  simp

theorem norm_term (a a' : Dat F) (x : ℝ) (p : RamanujanSelberg.Pl F × ℕ) : ‖term a a' (x : ℂ) p‖ = ‖cf a a' p‖ * Real.exp (-(lg p) * x) := by
  rw [term_eq, norm_ser_term, Complex.ofReal_re]

theorem cv (a a' : Dat F) (ha : Conv a) (ha' : Conv a') : Cv (cf a a') lg := by
  intro x hx
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) ((ha x hx).add (ha' x hx))
  rw [norm_term, norm_term, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  simp only [cf, norm_div, norm_mul, norm_star, ← add_div]
  gcongr
  nlinarith [sq_nonneg (‖a p.1 (p.2 + 1)‖ - ‖a' p.1 (p.2 + 1)‖), norm_nonneg (a p.1 (p.2 + 1)),
    norm_nonneg (a' p.1 (p.2 + 1))]

theorem data (a a' : Dat F) (G : ℂ → ℂ) (ha : Conv a) (ha' : Conv a') (hG : Cont a a' G) :
    ∃ n : ℤ, meromorphicOrderAt G 0 = n ∧ ∃ r : ℝ, 0 < r ∧ ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, 0 < z.re → Z a a' z = n * Complex.log z + f z := by
  obtain ⟨⟨U, -, hU, hm⟩, he⟩ := hG
  refine log_cont ?_ (hm 0 (hU (by simp))) he
  rw [Z_eq]
  exact diff_ser logPrimePower_nonneg (cv a a' ha ha')

end ArtinGaloisProofs.e_landau

namespace ArtinGalois.InducedDatumApproximation
open ArtinGalois.Pair ArtinGaloisProofs.e_landau

theorem landau_holds : ArtinGalois.InducedDatumApproximation.Landau := by
  intro F _ _ a G ha hG h0
  obtain ⟨n, hn, r, hr, f, hf, he⟩ := data a a G ha ha hG
  obtain rfl : n = 0 := by rw [h0] at hn; exact_mod_cast hn.symm
  have hs := cv a a ha ha
  rw [cf_self_eq_ofReal_cfr] at hs
  have key := landau_ser (zero_le_cfr a) logPrimePower_nonneg hs hr hf fun z hz hre => by
    have := he z hz hre
    rw [Z_eq, cf_self_eq_ofReal_cfr] at this
    simpa using this.symm
  refine ⟨r / 32, by positivity, key.congr fun p => ?_⟩
  rw [show (-((8 * (r / 32) : ℝ) : ℂ)) = ((-(r / 4) : ℝ) : ℂ) by push_cast; ring, norm_term, cf_self_eq_ofReal_cfr,
    Complex.norm_real, Real.norm_of_nonneg (zero_le_cfr a p)]
  ring_nf

theorem orders_holds : ArtinGalois.InducedDatumApproximation.Orders := by
  intro F _ _ a a' G ha ha' hG
  obtain ⟨n, hn, r, hr, f, hf, he⟩ := data a a' G ha ha' hG
  refine ⟨-n, by rw [hn, neg_neg], ha, ha', ?_⟩
  have hlog : Tendsto (fun x : ℝ => (Real.log (1 / x))) (𝓝[>] 0) atTop := by
    simp only [one_div, Real.log_inv]
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hf0 : Tendsto (fun x : ℝ => f x) (𝓝[>] 0) (𝓝 (f 0)) := by
    refine ((hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt.tendsto.comp
      (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero)).mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun x : ℝ => ((Real.log (1 / x))⁻¹ : ℝ) ) (𝓝[>] 0) (𝓝 0) := hlog.inv_tendsto_atTop
  have hlim : Tendsto (fun x : ℝ => ((-n : ℤ) : ℂ) + f x * (((Real.log (1 / x))⁻¹ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 ((-n : ℤ) : ℂ)) := by
    simpa using tendsto_const_nhds.add (hf0.mul ((Complex.continuous_ofReal.tendsto 0).comp hinv))
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr one_pos)] with x hx
  obtain ⟨h1, h2⟩ := hx
  have hlx : Real.log x < 0 := Real.log_neg h1 (lt_of_lt_of_le h2 (min_le_right _ _))
  have hxb : (x : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h1.le]
    exact lt_of_lt_of_le h2 (min_le_left _ _)
  rw [he _ hxb (by simpa using h1), ← Complex.ofReal_log h1.le, one_div, Real.log_inv]
  have : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast hlx.ne
  push_cast
  field_simp
  ring

end ArtinGalois.InducedDatumApproximation
