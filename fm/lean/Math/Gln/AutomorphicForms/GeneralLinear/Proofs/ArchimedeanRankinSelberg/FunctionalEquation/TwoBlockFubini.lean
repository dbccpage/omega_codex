import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.ParameterContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.InversionInvariance

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwoBlockFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.MellinTransformFubini

lemma integrable_mul_kernel_prod {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (M : Measure α) (ν : Measure β) [SFinite M] [SFinite ν]
    (f : α → ℂ) (hf : Integrable f M) (k : α × β → ℂ) (hk : AEStronglyMeasurable k (M.prod ν))
    (h1 : ∀ p, Integrable (fun u => k (p, u)) ν) (C : ℝ) (h2 : ∀ p, ∫ u, ‖k (p, u)‖ ∂ν ≤ C) :
    Integrable (fun q : α × β => f q.1 * k q) (M.prod ν) := by
  have hm : AEStronglyMeasurable (fun q : α × β => f q.1 * k q) (M.prod ν) :=
    (hf.aestronglyMeasurable.comp_fst).mul hk
  rw [integrable_prod_iff hm]
  refine ⟨ae_of_all _ fun p => (h1 p).const_mul (f p), ?_⟩
  refine Integrable.mono' (hf.norm.mul_const C) hm.norm.integral_prod_right' (ae_of_all _ fun p => ?_)
  have : ∫ u, ‖f p * k (p, u)‖ ∂ν = ‖f p‖ * ∫ u, ‖k (p, u)‖ ∂ν := by
    rw [← integral_const_mul]; congr 1; funext u; exact norm_mul _ _
  simp only
  rw [this, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (h2 p) (norm_nonneg _)

variable {𝕜 : Type} [RCLike 𝕜]

def ez (k : 𝕜ˣ → ℂ) (t : 𝕜) : ℂ := if h : t = 0 then 0 else k (Units.mk0 t h)

lemma extendUnits_val (k : 𝕜ˣ → ℂ) (t : 𝕜ˣ) : ez k t.val = k t := by
  simp [ez, t.ne_zero]

lemma extendUnits_zero (k : 𝕜ˣ → ℂ) : ez k 0 = 0 := by simp [ez]

lemma measurable_extendUnits [MeasurableSpace 𝕜] [BorelSpace 𝕜] (k : 𝕜ˣ → ℂ) (hk : Continuous k) : Measurable (ez k) := by
  have hg : Measurable (fun x : (({0} : Set 𝕜)ᶜ : Set 𝕜) => k (Units.mk0 x.1 x.2)) := by
    refine Continuous.measurable (hk.comp ?_)
    exact Units.isEmbedding_val₀.continuous_iff.2 (by exact continuous_subtype_val)
  have := Measurable.dite (s := ({0} : Set 𝕜)) (f := fun _ => (0 : ℂ)) measurable_const hg (measurableSet_singleton 0)
  convert this using 1
  funext t; unfold ez; by_cases h : t = 0 <;> simp [h]

lemma kernelDecay_mul_fun {k k' : 𝕜ˣ → ℂ} (h : IsRapidDecayAtZeroAndInfinity k) (h' : IsRapidDecayAtZeroAndInfinity k') : IsRapidDecayAtZeroAndInfinity fun t => k t * k' t := by
  refine ⟨h.1.mul h'.1, fun σ => ?_⟩
  obtain ⟨C, hC⟩ := h.2 σ
  obtain ⟨C', hC'⟩ := h'.2 0
  refine ⟨C * C', fun t => ?_⟩
  have h2 := hC' t
  rw [Real.rpow_zero, mul_one] at h2
  rw [norm_mul]
  calc ‖k t‖ * ‖k' t‖ ≤ (C * md t.val ^ σ) * C' := mul_le_mul (hC t) h2 (norm_nonneg _) ((norm_nonneg _).trans (hC t))
    _ = C * C' * md t.val ^ σ := by ring

lemma kernelDecay_ofReal_norm {k : 𝕜ˣ → ℂ} (h : IsRapidDecayAtZeroAndInfinity k) : IsRapidDecayAtZeroAndInfinity fun t => ((‖k t‖ : ℝ) : ℂ) := by
  refine ⟨continuous_ofReal.comp h.1.norm, fun σ => ?_⟩
  obtain ⟨C, hC⟩ := h.2 σ
  exact ⟨C, fun t => by simpa using hC t⟩

lemma decay_of_schwartzMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : 𝓢(E, ℂ)) : IsContinuousRapidlyDecreasing₂ (X : E → ℂ) := by
  refine ⟨X.continuous, fun N => ⟨2 ^ N * ((Finset.Iic (N, 0)).sup fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) X, fun x => ?_⟩⟩
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (le_refl N) (le_refl 0) X x
  rw [norm_iteratedFDeriv_zero] at this
  rw [mul_comm]; exact this

def J {i l : ℕ} (F : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (p : Mx i 𝕜 × Mx l 𝕜) : ℂ :=
  ex0 (fun m₁ => ex0 (fun m₂ => F m₁ m₂) p.2) p.1 / ((md (of p.1).det ^ i * md (of p.2).det ^ l : ℝ) : ℂ)

lemma J_mul {i l : ℕ} (F F' : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (c : Mx i 𝕜 × Mx l 𝕜 → ℂ)
    (h : ∀ m₁ m₂, F m₁ m₂ = F' m₁ m₂ * c (m₁.val, m₂.val)) (p : Mx i 𝕜 × Mx l 𝕜) : J F p = J F' p * c p := by
  unfold J ex0
  by_cases h1 : IsUnit (of p.1)
  · by_cases h2 : IsUnit (of p.2)
    · simp only [h1, h2, dite_true]
      rw [h]
      have : ((h1.unit.val, h2.unit.val) : Mx i 𝕜 × Mx l 𝕜) = p := rfl
      rw [this]; ring
    · simp [h1, h2]
  · simp [h1]

lemma sfM [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (i l : ℕ) : SigmaFinite (muM μ i l) := by
  unfold muM
  have : SigmaFinite (Measure.pi fun _ : Fin l => μ) := inferInstance
  infer_instance

lemma iterated_group_integral_eq_integral_prod [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] {i l : ℕ} (F : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ)
    (h : Integrable (J F) ((muM μ i i).prod (muM μ l l))) :
    GeneralLinearIntegral μ (fun m₁ => GeneralLinearIntegral μ fun m₂ => F m₁ m₂) = ∫ p, J F p ∂(muM μ i i).prod (muM μ l l) := by
  have := sfM μ i i
  have := sfM μ l l
  rw [integral_prod _ h]
  unfold GeneralLinearIntegral
  congr 1; funext x
  by_cases h1 : IsUnit (of x)
  · simp only [J, ex0, h1, dite_true]
    rw [← integral_div]
    congr 1; funext y
    push_cast
    rw [div_div, mul_comm]
  · simp [J, ex0, h1]

end GeneralLinearForms.Proofs₂.TwoBlockFunctionalEquation
