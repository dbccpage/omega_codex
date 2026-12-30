import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.WeakFunctionalEquation.UnitaryMajorant

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaIntegralWithKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n r : ℕ}

theorem measurable_archZetaIntegrand₃ (h : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (hW : Continuous W) (hW' : Continuous W') (s : ℂ) :
    Measurable (archZetaIntegrand h W W' s) := by
  unfold archZetaIntegrand
  exact ((hW.comp (GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini.cont_up 𝕜 h)).measurable.mul hW'.measurable).mul (mp_meas _)

theorem measurable_dualZetaUnipotentIntegrand (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (hW : Continuous W) (hW' : Continuous W') (s : ℂ) :
    Measurable fun x : GL (Fin r) 𝕜 × (Fin r → Fin (n - r - 1) → 𝕜) => dualZetaUnipotentIntegrand W W' s x.2 x.1 := by
  unfold dualZetaUnipotentIntegrand
  exact (((hW.comp (continuous_const_mul _)).measurable.comp GeneralLinearForms.Proofs₂.RightTriangularIntegral.hY_meas).mul (hW'.measurable.comp measurable_fst)).mul
    ((mp_meas _).comp measurable_fst)

theorem inI_zdI_eq_integral (μ : Measure 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) (p : GL (Fin r) 𝕜 × (Fin r → 𝕜)) :
    inI (archDualZetaIntegrand μ W W' s) p.1 p.2 = ∫ Y, inI (dualZetaUnipotentIntegrand W W' s Y) p.1 p.2 ∂muM μ r (n - r - 1) := by
  simp only [iwasawaIntegrand_eq_ite]
  split_ifs
  · unfold archDualZetaIntegrand dualZetaUnipotentIntegrand; simp only [integral_mul_const]
  · simp

theorem INi_zdI_of_dominated (μ : Measure 𝕜) [SigmaFinite μ] {ν : Measure (GL (Fin r) 𝕜)} [SFinite ν] (hν : NuK ν) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ)
    (hW : Continuous W) (hW' : Continuous W') (s : ℂ) (G : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) → ℝ)
    (hG : Integrable G ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))))
    (hb : ∀ p, IsUnitaryGL p.1.1 → ‖inI (dualZetaUnipotentIntegrand W W' s p.2) p.1.1 p.1.2‖ ≤ G p) : INi μ ν (archDualZetaIntegrand μ W W' s) := by
  have := GeneralLinearForms.Proofs₂.RightTriangularIntegral.sfM μ r (n - r - 1)
  have H : Integrable (fun q : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) => inI (dualZetaUnipotentIntegrand W W' s q.2) q.1.1 q.1.2)
      ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))) :=
    hG.mono' (measurable_inI_param (fun x => dualZetaUnipotentIntegrand W W' s x.2 x.1) (measurable_dualZetaUnipotentIntegrand W W' hW hW' s)).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_fst.ae (ae_prod_unitary_fst hν _)).mono fun p hp => hb p hp)
  have h2 := H.integral_prod_left
  unfold INi
  exact h2.congr (ae_of_all _ fun p => (inI_zdI_eq_integral μ W W' s p).symm)

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem modulus_mul₈ (x y : 𝕜) : md (x * y) = md x * md y := by simp [md, mul_pow]

theorem integrable_mul_kernel_comp {X : Type} [MeasurableSpace X] (α : Measure X) (l : X → 𝕜ˣ) (hl : Measurable l) (u : X → ℂ) (k : 𝕜ˣ → ℂ) (hk : IsRapidDecayAtZeroAndInfinity k) (σ : ℝ)
    (hi : Integrable (fun x => u x * (md (l x).val ^ σ : ℝ)) α) (a : 𝕜ˣ) : Integrable (fun x => u x * k (a * l x)) α := by
  have := GeneralLinearForms.Proofs₂.UnitsHaarMeasure.borel₂ (𝕜 := 𝕜)
  obtain ⟨C, hC⟩ := hk.2 σ
  have hmd : Measurable fun x => md (l x).val := by
    unfold md; exact (measurable_norm.comp (GeneralLinearForms.Proofs₂.UnitsHaarMeasure.me.measurable.comp hl)).pow_const _
  have hm : Measurable fun x => k (a * l x) / ((md (l x).val ^ σ : ℝ) : ℂ) :=
    (hk.1.measurable.comp (hl.const_mul a)).div (Complex.measurable_ofReal.comp (hmd.pow_const σ))
  have hp : ∀ x, 0 < md (l x).val ^ σ := fun x => Real.rpow_pos_of_pos (md_pos _) _
  have e : (fun x => u x * k (a * l x)) = fun x => (u x * (md (l x).val ^ σ : ℝ)) * (k (a * l x) / ((md (l x).val ^ σ : ℝ) : ℂ)) := by
    funext x
    have : ((md (l x).val ^ σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hp x).ne'
    field_simp
  rw [e]
  refine Integrable.mono' (hi.norm.mul_const (C * md a.val ^ σ)) (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hp x).le, div_le_iff₀ (hp x)]
  calc ‖k (a * l x)‖ ≤ C * md (a * l x).val ^ σ := hC _
    _ = C * md a.val ^ σ * md (l x).val ^ σ := by
      rw [Units.val_mul, modulus_mul₈, Real.mul_rpow (md_pos _).le (md_pos _).le]; ring

theorem IN_eq (μ : Measure 𝕜) [SigmaFinite μ] (ν : Measure (GL (Fin r) 𝕜)) [SFinite ν] (F : GL (Fin r) 𝕜 → ℂ) (h : INi μ ν F) :
    UnipotentQuotientIntegral₄ μ ν F = ∫ p, inI F p.1 p.2 ∂ν.prod (Measure.pi fun _ => μ) := (integral_prod _ h).symm

theorem IN_mul (μ : Measure 𝕜) [SigmaFinite μ] (ν : Measure (GL (Fin r) 𝕜)) [SFinite ν] (F : GL (Fin r) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ)
    (h : Integrable (fun p => inI F p.1 p.2 * k (dt (D p))) (ν.prod (Measure.pi fun _ => μ))) :
    UnipotentQuotientIntegral₄ μ ν (fun x => F x * k (dt x)) = ∫ p, inI F p.1 p.2 * k (dt (D p)) ∂ν.prod (Measure.pi fun _ => μ) := by
  have e : (fun p : GL (Fin r) 𝕜 × (Fin r → 𝕜) => inI (fun x => F x * k (dt x)) p.1 p.2) = fun p => inI F p.1 p.2 * k (dt (D p)) :=
    funext fun p => inI_mul₂ F (fun x => k (dt x)) p
  rw [IN_eq μ ν _ (by unfold INi; rw [e]; exact h), e]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem quasiChar_sign_pow_mul (s : ℂ) (t : 𝕜ˣ) : ch (0, s) (eps 𝕜 n ^ r * t) = ch (0, s) t := by
  rw [ch0, ch0]; unfold mp; rw [Units.val_mul, modulus_mul₈]
  have : md ((eps 𝕜 n ^ r : 𝕜ˣ) : 𝕜) = 1 := by simp [md, eps]
  rw [this, one_mul]

end GeneralLinearForms.Proofs₂.IwasawaIntegralWithKernel
