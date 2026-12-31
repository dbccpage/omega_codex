import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TateIntegrals.CriticalLineIntegrability

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateKernelFunctionalEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : ModulusCharacterKernelRules → UnitsIntegralIsHaar → GammaFactorsEntireGaussianDecay → FactorKernelDecayContourShift → St_f1 → St_z1 → St_t1 → St_tw := by
  intro hch _ heb hkd hf1 hz1 ht1 𝕜 _ _ _ μ hSD i a Φ
  have hμ : μ.IsAddHaarMeasure := hSD.1
  obtain ⟨-, hmp, -, hchx, hadd, -, -, -⟩ := hch 𝕜
  obtain ⟨Φ', hΦ', -⟩ := hf1 𝕜 μ hSD Φ
  have hΦ'e : (Φ' : 𝕜 → ℂ) = F1 μ Φ := funext hΦ'
  obtain ⟨hELd, hERd, hb⟩ := heb 𝕜 {(i, 0)}
  obtain ⟨C, hC⟩ := hb (by simp) (1 / 2) (1 / 2)
  obtain ⟨-, -, hk⟩ := hkd 𝕜 i
  have hmul : ∀ (x : CharacterEntry) (t u : 𝕜ˣ), ch x (t * u) = ch x t * ch x u := fun x t u => ((hchx x).2.2 t u).1
  have hinv : ∀ (x : CharacterEntry) (t : 𝕜ˣ), ch x t⁻¹ = (ch x t)⁻¹ := fun x t => ((hchx x).2.2 t 1).2.2.1
  have hneg : ∀ (x : CharacterEntry) (t : 𝕜ˣ), ch (-x) t = (ch x t)⁻¹ := fun x t => ((hchx x).2.2 t 1).2.2.2.1
  have hn : ∀ (x : CharacterEntry) (t : 𝕜ˣ), ‖ch x t‖ = md t.val ^ x.2.re := fun x t => ((hchx x).2.2 t 1).2.2.2.2.1
  have hsp : ∀ (j : ℤ) (s : ℂ) (t : 𝕜ˣ), ch (j, s) t = ch (j, 0) t * exp (s * Real.log (md t.val)) :=
    fun j s t => ((hchx (j, s)).2.2 t 1).2.2.2.2.2
  have hmd : ∀ t : 𝕜ˣ, ch (0, 1) t = md t.val := by
    intro t
    show (cc t.val / ‖t.val‖) ^ (0 : ℤ) * exp ((1 : ℂ) * Real.log (md t.val)) = _
    rw [zpow_zero, one_mul, one_mul, ← Complex.ofReal_exp, Real.exp_log (hmp _ t.ne_zero)]
  let sl : ℝ → ℂ := fun y => ((1 / 2 : ℝ) : ℂ) + y * I
  have hre : ∀ y, (sl y).re = 1 / 2 := fun y => by simp [sl]
  have him : ∀ y, (sl y).im = y := fun y => by simp [sl]
  have hslm : Measurable sl := (by fun_prop : Continuous sl).measurable
  let gl : ℝ → ℂ := fun y => GaussianGammaProductLeft 𝕜 {(i, 0)} (sl y) * ch (i, sl y) a
  let gr : ℝ → ℂ := fun y => GaussianGammaProductRight 𝕜 {(i, 0)} (sl y) * ch (i, sl y) a
  have hGL : Integrable gl := by
    have := integrable_critical_line_of_gaussian_bound (GaussianGammaProductLeft 𝕜 {(i, 0)}) hELd.continuous C
      (fun y => by have := (hC (sl y) (hre y).ge (hre y).le).1; rwa [him] at this)
      (ch (i, 0) a) (Real.log (md a.val))
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    show _ = GaussianGammaProductLeft 𝕜 {(i, 0)} (sl y) * ch (i, sl y) a
    rw [hsp i (sl y) a]
  have hGR : Integrable gr := by
    have := integrable_critical_line_of_gaussian_bound (GaussianGammaProductRight 𝕜 {(i, 0)}) hERd.continuous C
      (fun y => by have := (hC (sl y) (hre y).ge (hre y).le).2; rwa [him] at this)
      (ch (i, 0) a) (Real.log (md a.val))
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    show _ = GaussianGammaProductRight 𝕜 {(i, 0)} (sl y) * ch (i, sl y) a
    rw [hsp i (sl y) a]
  have hL : ∀ t : 𝕜ˣ, leftFactorKernel i (a * t) = ∫ y, gl y * ch (i, sl y) t := by
    intro t
    rw [(hk (1 / 2) (a * t)).1, ← integral_const_mul]
    congr 1
    funext y
    show ch (i, 0) (a * t) * (GaussianGammaProductLeft 𝕜 {(i, 0)} (sl y) * exp (sl y * Real.log (md (a * t).val)))
      = GaussianGammaProductLeft 𝕜 {(i, 0)} (sl y) * ch (i, sl y) a * ch (i, sl y) t
    rw [mul_assoc, ← hmul, hsp i (sl y) (a * t)]
    ring
  have hR : ∀ t : 𝕜ˣ, rightFactorKernel i (a / t) * md t.val = ∫ y, gr y * ch (-i, 1 - sl y) t := by
    intro t
    rw [(hk (1 / 2) (a / t)).2, ← integral_const_mul, ← integral_mul_const]
    congr 1
    funext y
    show ch (i, 0) (a / t) * (GaussianGammaProductRight 𝕜 {(i, 0)} (sl y) * exp (sl y * Real.log (md (a / t).val))) * (md t.val : ℂ)
      = GaussianGammaProductRight 𝕜 {(i, 0)} (sl y) * ch (i, sl y) a * ch (-i, 1 - sl y) t
    have h2 : ch (-i, 1 - sl y) t = (ch (i, sl y) t)⁻¹ * md t.val := by
      have : ((-i, 1 - sl y) : CharacterEntry) = -(i, sl y) + (0, 1) := by
        ext <;> simp [sub_eq_neg_add]
      rw [this, hadd, hneg, hmd]
    have h1 := hsp i (sl y) (a / t)
    have h3 : ch (i, sl y) (a / t) = ch (i, sl y) a * (ch (i, sl y) t)⁻¹ := by
      rw [div_eq_mul_inv, hmul, hinv]
    rw [h2]
    linear_combination (GaussianGammaProductRight 𝕜 {(i, 0)} (sl y) * (md t.val : ℂ)) * (h3 - h1)
  have hIL : IUc μ fun t => Φ t.val * ch (i, ((1 / 2 : ℝ) : ℂ)) t :=
    (hz1 𝕜 μ hμ Φ).1 (i, ((1 / 2 : ℝ) : ℂ)) (by simp)
  have hIR : IUc μ fun t => Φ' t.val * ch (-i, ((1 / 2 : ℝ) : ℂ)) t :=
    (hz1 𝕜 μ hμ Φ').1 (-i, ((1 / 2 : ℝ) : ℂ)) (by simp)
  calc UnitsIntegral μ (fun t => Φ t.val * leftFactorKernel i (a * t))
      = UnitsIntegral μ (fun t => Φ t.val * ∫ y, gl y * ch (i, sl y) t) := by simp only [hL]
    _ = ∫ y, gl y * Z1 μ Φ (i, sl y) :=
        fubini_tate_integral_character_integral_swap μ Φ Φ.continuous.measurable gl hGL i sl hslm (1 / 2) hre hn hIL
    _ = ∫ y, gr y * Z1 μ Φ' (-i, 1 - sl y) := by
        congr 1
        funext y
        have h := ht1 𝕜 μ hSD Φ (i, sl y) (by simp [hre]) (by simp [hre]; norm_num)
        have e1 : GaussianGammaProductLeft 𝕜 {(i, 0)} (sl y) = exp (sl y ^ 2) * iL 𝕜 (i, sl y) := by simp [GaussianGammaProductLeft]
        have e2 : GaussianGammaProductRight 𝕜 {(i, 0)} (sl y) = exp (sl y ^ 2) * iR 𝕜 (i, sl y) := by simp [GaussianGammaProductRight]
        show GaussianGammaProductLeft 𝕜 {(i, 0)} (sl y) * ch (i, sl y) a * _ = GaussianGammaProductRight 𝕜 {(i, 0)} (sl y) * ch (i, sl y) a * _
        rw [e1, e2, hΦ'e]
        linear_combination (exp (sl y ^ 2) * ch (i, sl y) a) * h
    _ = UnitsIntegral μ (fun t => Φ' t.val * ∫ y, gr y * ch (-i, 1 - sl y) t) :=
        (fubini_tate_integral_character_integral_swap μ Φ' Φ'.continuous.measurable gr hGR (-i) (fun y => 1 - sl y) (measurable_const.sub hslm)
          (1 / 2) (fun y => by simp [hre]; norm_num) hn hIR).symm
    _ = UnitsIntegral μ fun t => F1 μ Φ t.val * rightFactorKernel i (a / t) * md t.val := by
        congr 1
        funext t
        rw [← hR, hΦ']
        ring

end GeneralLinearForms.Proofs₂.TateKernelFunctionalEquation
