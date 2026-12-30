import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanKernel.Positivity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanKernelExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def NormalisedKernelSet (ν : Measure (GL (Fin (m + 1)) (EE k))) (r : ℕ) (ε : ℝ) : Set (Lp ℂ 1 (mu ν r)) :=
  {f | ∫ x, (1 : ℂ) * f x ∂ν = 1 ∧ ∀ u : GL (Fin (m + 1)) (EE k) → ℂ, Measurable u → (∀ x, ‖u x‖ ≤ pp ε x) →
    (∫ x, u x * f x ∂ν).re ≤ 1}

variable {ν : Measure (GL (Fin (m + 1)) (EE k))} {r : ℕ} {ε : ℝ}

lemma b_one (x : GL (Fin (m + 1)) (EE k)) : ‖(1 : ℂ)‖ ≤ 1 * nm x ^ r := by
  have := one_le_archimedeanNorm_pow r x; simpa using this

lemma b_u {u : GL (Fin (m + 1)) (EE k) → ℂ} (hu : ∀ x, ‖u x‖ ≤ pp ε x) (x : GL (Fin (m + 1)) (EE k)) :
    ‖u x‖ ≤ 2 * nm x ^ r := by
  have := one_le_archimedeanNorm_pow r x; have := hu x; have := cutoffProfile_le_two ε x; linarith

lemma isClosed_kernelSupportSet : IsClosed (NormalisedKernelSet ν r ε) := by
  obtain ⟨Λ, hΛ⟩ := exLam (ν := ν) (r := r) (W := fun _ => (1 : ℂ)) measurable_const b_one
  have e : NormalisedKernelSet ν r ε = {f | Λ f = 1} ∩ ⋂ (u : GL (Fin (m + 1)) (EE k) → ℂ) (_ : Measurable u) (_ : ∀ x, ‖u x‖ ≤ pp ε x),
      {f | (∫ x, u x * f x ∂ν).re ≤ 1} := by
    ext f; simp only [NormalisedKernelSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, hΛ]
  rw [e]
  refine (isClosed_eq Λ.continuous continuous_const).inter
    (isClosed_iInter fun u => isClosed_iInter fun hu => isClosed_iInter fun hb => ?_)
  obtain ⟨L, hL⟩ := exLam (ν := ν) (r := r) hu (b_u hb)
  simp only [← hL]
  exact isClosed_le (Complex.continuous_re.comp L.continuous) continuous_const

lemma convex_SS : Convex ℝ (NormalisedKernelSet ν r ε) := by
  obtain ⟨Λ, hΛ⟩ := exLam (ν := ν) (r := r) (W := fun _ => (1 : ℂ)) measurable_const b_one
  intro f hf g hg a b ha hb hab
  refine ⟨?_, fun u hu hbu => ?_⟩
  · have h1 := hf.1; have h2 := hg.1
    rw [← hΛ] at h1 h2 ⊢
    rw [map_add, ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, h1, h2]
    simp only [Complex.real_smul, mul_one]
    exact_mod_cast hab
  · obtain ⟨L, hL⟩ := exLam (ν := ν) (r := r) hu (b_u hbu)
    have h1 := hf.2 u hu hbu; have h2 := hg.2 u hu hbu
    rw [← hL] at h1 h2 ⊢
    rw [map_add, ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower]
    simp only [Complex.real_smul, Complex.add_re, Complex.re_ofReal_mul]
    nlinarith

lemma mem_SS_of_nonneg_of_integral_eq_one (f : Lp ℂ 1 (mu ν r)) (φ : GL (Fin (m + 1)) (EE k) → ℝ) (hf : ∀ᵐ x ∂ν, f x = (φ x : ℂ))
    (h0 : ∀ x, 0 ≤ φ x) (hs : ∀ x, φ x ≠ 0 → ‖x.val - 1‖ ≤ ε) (h1 : ∫ x, φ x ∂ν = 1) : f ∈ NormalisedKernelSet ν r ε := by
  have iφ : Integrable φ ν := by
    by_contra h; rw [integral_undef h] at h1; exact zero_ne_one h1
  refine ⟨?_, fun u hu hbu => ?_⟩
  · rw [integral_congr_ae (g := fun x => (φ x : ℂ)) (by filter_upwards [hf] with x hx; rw [one_mul, hx]),
      integral_complex_ofReal, h1]; simp
  · refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    rw [← h1]
    refine integral_mono_ae (int_W f hu (b_u hbu)).norm iφ ?_
    filter_upwards [hf] with x hx
    simp only [norm_mul]
    rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    by_cases hz : φ x = 0
    · simp [hz]
    · have := hbu x
      unfold pp at this
      rw [if_pos (hs x hz)] at this
      exact mul_le_of_le_one_left (h0 x) this

lemma int_f (f : Lp ℂ 1 (mu ν r)) : Integrable (fun x => f x) ν := by
  have := int_W f (W := fun _ => (1 : ℂ)) measurable_const b_one
  simpa using this

lemma normalisedKernelSet_property (f : Lp ℂ 1 (mu ν r)) (hf : f ∈ NormalisedKernelSet ν r ε) :
    ∀ᵐ x ∂ν, f x = ((if ‖x.val - 1‖ ≤ ε then ‖f x‖ else 0 : ℝ) : ℂ) := by
  have mf : Measurable (fun x => f x) := (Lp.stronglyMeasurable f).measurable
  refine pos_ae (int_f f) (by simpa using hf.1) ?_
  have key := hf.2 (fun x => (pp ε x : ℂ) * ((starRingEnd ℂ) (f x) / (‖f x‖ : ℂ))) ?_ ?_
  · have e : ∀ x, (pp ε x : ℂ) * ((starRingEnd ℂ) (f x) / (‖f x‖ : ℂ)) * f x = ((pp ε x * ‖f x‖ : ℝ) : ℂ) := by
      intro x
      by_cases hz : f x = 0
      · simp [hz]
      · have hn : (‖f x‖ : ℂ) ≠ 0 := by simpa using hz
        rw [mul_assoc, div_mul_eq_mul_div, Complex.conj_mul']
        push_cast
        field_simp
    simp only [e] at key
    rw [integral_complex_ofReal] at key
    simpa using key
  · exact (Complex.measurable_ofReal.comp (measurable_pp ε)).mul
      ((Complex.continuous_conj.measurable.comp mf).div (Complex.measurable_ofReal.comp mf.norm))
  · intro x
    have := one_le_pp ε x
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, RCLike.norm_conj, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) (div_self_le_one _)

end GeneralLinearForms.Proofs₂.ArchimedeanKernelExistence
