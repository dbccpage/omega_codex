import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Convolution.Integrability

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformEntirety
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

lemma nrm (g : ℂ) (s : ℂ) (l : ℝ) : ‖g * cexp (-s * l)‖ = ‖g‖ * Real.exp (-s.re * l) := by
  rw [norm_mul, Complex.norm_exp]
  simp

lemma two (a b x l : ℝ) (h1 : a ≤ x) (h2 : x ≤ b) : Real.exp (-x * l) ≤ Real.exp (-a * l) + Real.exp (-b * l) := by
  have p1 := Real.exp_pos (-a * l)
  have p2 := Real.exp_pos (-b * l)
  rcases le_total 0 l with h | h
  · have : Real.exp (-x * l) ≤ Real.exp (-a * l) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  · have : Real.exp (-x * l) ≤ Real.exp (-b * l) := Real.exp_le_exp.2 (by nlinarith)
    linarith

lemma der (p x l : ℝ) (h : |x - p| ≤ 1) :
    |l| * Real.exp (-x * l) ≤ Real.exp ((2 - p) * l) + Real.exp ((-2 - p) * l) := by
  have h1 : |l| ≤ Real.exp |l| := by have := Real.add_one_le_exp |l|; linarith
  have h2 : -x * l ≤ -p * l + |l| := by
    have : -(x - p) * l ≤ |-(x - p) * l| := le_abs_self _
    rw [abs_mul, abs_neg] at this
    have h3 : |x - p| * |l| ≤ 1 * |l| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
    nlinarith
  have h4 : |l| * Real.exp (-x * l) ≤ Real.exp (-p * l + 2 * |l|) := by
    calc |l| * Real.exp (-x * l) ≤ Real.exp |l| * Real.exp (-p * l + |l|) :=
          mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  refine h4.trans ?_
  have p1 := Real.exp_pos ((2 - p) * l)
  have p2 := Real.exp_pos ((-2 - p) * l)
  rcases le_total 0 l with h | h
  · rw [abs_of_nonneg h]
    have : -p * l + 2 * l = (2 - p) * l := by ring
    rw [this]; linarith
  · rw [abs_of_nonpos h]
    have : -p * l + 2 * -l = (-2 - p) * l := by ring
    rw [this]; linarith

lemma ent {X : Type} [MeasurableSpace X] (ν : Measure X) (g : X → ℂ) (L : X → ℝ) (hgm : Measurable g) (hL : Measurable L)
    (hg : ∀ p : ℝ, Integrable (fun t => ‖g t‖ * Real.exp (p * L t)) ν) :
    IsEntireBoundedInStrips fun s => ∫ t, g t * cexp (-s * L t) ∂ν := by
  have hm : ∀ s : ℂ, AEStronglyMeasurable (fun t => g t * cexp (-s * L t)) ν := fun s =>
    (hgm.mul (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp hL)))).aestronglyMeasurable
  have hi : ∀ s : ℂ, Integrable (fun t => g t * cexp (-s * L t)) ν := fun s => by
    refine (hg (-s.re)).mono' (hm s) (Eventually.of_forall fun t => ?_)
    rw [nrm]
  constructor
  · intro s₀
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := fun (s : ℂ) t => g t * cexp (-s * L t))
      (F' := fun (s : ℂ) t => g t * (cexp (-s * L t) * (-1 * L t))) (x₀ := s₀) (s := Metric.ball s₀ 1)
      (bound := fun t => ‖g t‖ * Real.exp ((2 - s₀.re) * L t) + ‖g t‖ * Real.exp ((-2 - s₀.re) * L t))
      (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall hm) (hi s₀) ?_ ?_ ((hg _).add (hg _)) ?_
    · exact key.2.differentiableAt
    · exact (hgm.mul ((Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp hL))).mul
        (measurable_const.mul (Complex.measurable_ofReal.comp hL)))).aestronglyMeasurable
    · refine Eventually.of_forall fun t s hs => ?_
      have e : ‖g t * (cexp (-s * L t) * (-1 * L t))‖ = ‖g t‖ * (|L t| * Real.exp (-s.re * L t)) := by
        rw [← mul_assoc, norm_mul, nrm]
        simp
        ring
      rw [e, ← mul_add]
      refine mul_le_mul_of_nonneg_left (der _ _ _ ?_) (norm_nonneg _)
      have h1 : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
      have h2 := Complex.abs_re_le_norm (s - s₀)
      rw [sub_re] at h2
      linarith
    · refine Eventually.of_forall fun t s _ => ?_
      exact (((hasDerivAt_id s).neg.mul_const (L t : ℂ)).cexp).const_mul (g t)
  · intro a b
    refine ⟨∫ t, (‖g t‖ * Real.exp (-a * L t) + ‖g t‖ * Real.exp (-b * L t)) ∂ν, fun s h1 h2 => ?_⟩
    refine norm_integral_le_of_norm_le ((hg _).add (hg _)) (Eventually.of_forall fun t => ?_)
    rw [nrm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (two a b _ _ h1 h2) (norm_nonneg _)

theorem main : ModulusCharacterKernelRules → UnitsIntegralIsHaar → MellinEntireBoundedInStrips := by
  intro hch hhu 𝕜 _ _ _ μ hμ k hk i
  haveI := hμ
  obtain ⟨hbor, ν, hν, hI⟩ := hhu 𝕜 μ hμ
  haveI := hbor
  obtain ⟨-, hpos, hmc, hc, -, -, -, hkd⟩ := hch 𝕜
  have kg : IsRapidDecayAtZeroAndInfinity fun t : 𝕜ˣ => k t / ch (i, 0) t := (hkd k hk).2.1 (i, 0)
  have hLc : Continuous fun t : 𝕜ˣ => Real.log (md t.val) :=
    (hmc.comp Units.continuous_val).log fun t => (hpos t.val t.ne_zero).ne'
  have h := ent ν (fun t : 𝕜ˣ => k t / ch (i, 0) t) (fun t => Real.log (md t.val)) kg.1.measurable hLc.measurable ?_
  · convert h using 2 with s
    unfold UnitsMellinTransform
    rw [(hI _).2]
    congr 1
    funext t
    have := ((hc (i, s)).2.2 t t).2.2.2.2.2
    rw [this, neg_mul, Complex.exp_neg]
    simp only
    rw [div_mul_eq_div_div, div_eq_mul_inv (k t / ch (i, 0) t)]
  · intro p
    have k2 : IsRapidDecayAtZeroAndInfinity fun t : 𝕜ˣ => k t / ch (i, 0) t * ch (0, (p : ℂ)) t := (hkd _ kg).1 (0, (p : ℂ))
    have i2 := ((hI _).1.1 (GeneralLinearForms.Proofs₂.UnitsConvolutionProperties.integrable_units_of_kernel_decay μ k2)).norm
    convert i2 using 2 with t
    rw [norm_mul, ((hc (0, (p : ℂ))).2.2 t t).2.2.2.2.1]
    simp only [ofReal_re]
    rw [Real.rpow_def_of_pos (hpos t.val t.ne_zero), mul_comm p]

end GeneralLinearForms.Proofs₂.MellinTransformEntirety
