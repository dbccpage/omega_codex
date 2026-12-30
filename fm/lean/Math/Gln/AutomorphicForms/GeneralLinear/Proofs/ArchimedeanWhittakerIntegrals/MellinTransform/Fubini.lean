import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.ParameterContinuity

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformFubini
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.CharacterPolarCoordinates

lemma integrable_prod_mul_kernel {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [BorelSpace 𝕜ˣ]
    {X : Type} [MeasurableSpace X] {α : Measure X} [SFinite α] {l : X → 𝕜ˣ} (ν : Measure 𝕜ˣ) [ν.IsHaarMeasure]
    (hl : Measurable l) {v : X → ℂ} {K : 𝕜ˣ → ℂ} (hv : Integrable v α) (hKc : Continuous K) (hK : Integrable K ν) :
    Integrable (fun p : X × 𝕜ˣ => v p.1 * K (l p.1 * p.2)) (α.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : X × 𝕜ˣ => v p.1 * K (l p.1 * p.2)) (α.prod ν) :=
    hv.1.comp_fst.mul (hKc.measurable.comp ((hl.comp measurable_fst).mul measurable_snd)).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨ae_of_all _ fun x => (hK.comp_mul_left (l x)).const_mul (v x), ?_⟩
  have : (fun x => ∫ a, ‖v x * K (l x * a)‖ ∂ν) = fun x => ‖v x‖ * ∫ a, ‖K a‖ ∂ν := by
    funext x
    simp_rw [norm_mul]
    rw [integral_const_mul, integral_mul_left_eq_self (fun a => ‖K a‖)]
  rw [this]
  exact hv.norm.mul_const _

theorem main : ModulusCharacterKernelRules → UnitsIntegralIsHaar → St_Mc := by
  intro hch hhu 𝕜 _ _ _ μ hμ X _ α _ l u k hl hkd σ hi
  have := hμ
  obtain ⟨hB, ν, hν, hk⟩ := hhu 𝕜 μ hμ
  have := hB
  have := hν
  obtain ⟨_, _, _, hx, _, _, _, hKD⟩ := hch 𝕜
  obtain ⟨C, hC⟩ := hkd.2 σ
  refine ⟨part1 hl hkd.1 hi hC, part2 hi hC, fun z hz => ?_⟩
  have hK := (hKD k hkd).2.1 z
  have hKi := kdI μ ν hk _ hK
  have hv : Integrable (fun x => u x * ch z (l x)) α := by
    refine hi.mono ((u_meas hl hi).mul ((hx z).1.measurable.comp hl).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_mul, ((hx z).2.2 (l x) (l x)).2.2.2.2.1, hz, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (md_pos _) σ)]
  have hf := integrable_prod_mul_kernel ν hl hv hK.1 hKi
  have he : (fun a : 𝕜ˣ => (∫ x, u x * k (a * l x) ∂α) / ch z a)
      = fun a : 𝕜ˣ => ∫ x, u x * ch z (l x) * (k (l x * a) / ch z (l x * a)) ∂α := by
    funext a
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h1 := ((hx z).2.2 (l x) a).1
    have h2 := ((hx z).2.2 (l x) a).2.1
    have h3 := ((hx z).2.2 a a).2.1
    simp only
    rw [h1, mul_comm a (l x)]
    field_simp
  constructor
  · rw [(hk _).1, he]
    exact hf.integral_prod_right
  · unfold UnitsMellinTransform
    rw [(hk _).2, (hk _).2, he,
      ← integral_integral_swap (f := fun x a => u x * ch z (l x) * (k (l x * a) / ch z (l x * a))) hf, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [integral_const_mul, integral_mul_left_eq_self (fun a => k a / ch z a)]

end GeneralLinearForms.Proofs₂.MellinTransformFubini
