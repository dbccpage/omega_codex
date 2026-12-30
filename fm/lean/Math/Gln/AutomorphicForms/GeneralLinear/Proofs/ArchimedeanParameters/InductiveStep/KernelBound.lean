import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InductiveStep.RowIntegrability

open Filter Complex Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.LastRowIntegrationFormula

variable {𝕜 : Type} [RCLike 𝕜] {m n r : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

abbrev Og (𝕜 : Type) [RCLike 𝕜] (r : ℕ) : Type := GL (Fin r) 𝕜 × (Fin r → 𝕜)

theorem openV {X : Type} [TopologicalSpace X] : IsOpen {z : X × Og 𝕜 r | ∀ i, z.2.2 i ≠ 0} := by
  have : {z : X × Og 𝕜 r | ∀ i, z.2.2 i ≠ 0} = ⋂ i, {z | z.2.2 i ≠ 0} := by ext z; simp
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd)) continuous_const

section
variable {S' : Type} [TopologicalSpace S'] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin r) 𝕜)) [IsProbabilityMeasure ν]
  (S : Set (Fin m → 𝕜)) (hS : IsCompact S) (par : (Fin m → 𝕜) → S') (hpar : ContinuousOn par S) (w : (Fin m → 𝕜) → ℂ) (hw : ContinuousOn w S)
  (Φ₀ : S' × GL (Fin r) 𝕜 → ℂ) (hΦ₀ : Continuous Φ₀) (Bc Cc : ℝ) (G : Og 𝕜 r → ℝ) (hG : Integrable G (ν.prod (Measure.pi fun _ => μ)))
  (hae : ∀ᵐ o ∂ν, IsUnitaryGL o) (hb : ∀ x ∈ S, ∀ p : Og 𝕜 r, IsUnitaryGL p.1 → ‖J0 Φ₀ (par x) p‖ ≤ Bc * G p) (hc : ∀ x ∈ S, ‖w x‖ ≤ Cc)

include hS hpar hw hΦ₀ in
theorem K_meas : AEStronglyMeasurable (fun z : (Fin m → 𝕜) × Og 𝕜 r => w z.1 * J0 Φ₀ (par z.1) z.2)
    (((Measure.pi fun _ : Fin m => μ).restrict S).prod (ν.prod (Measure.pi fun _ : Fin r => μ))) := by
  have hV : MeasurableSet {z : (Fin m → 𝕜) × Og 𝕜 r | ∀ i, z.2.2 i ≠ 0} := openV.measurableSet
  have hSm : MeasurableSet (S ×ˢ (Set.univ : Set (Og 𝕜 r))) := hS.measurableSet.prod MeasurableSet.univ
  have e1 : ((Measure.pi fun _ : Fin m => μ).restrict S).prod (ν.prod (Measure.pi fun _ : Fin r => μ)) =
      ((Measure.pi fun _ : Fin m => μ).prod (ν.prod (Measure.pi fun _ : Fin r => μ))).restrict (S ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hcon : ContinuousOn (fun z : (Fin m → 𝕜) × Og 𝕜 r => w z.1 * J0 Φ₀ (par z.1) z.2)
      ({z | ∀ i, z.2.2 i ≠ 0} ∩ S ×ˢ Set.univ) := by
    refine (hw.comp continuous_fst.continuousOn fun z hz => hz.2.1).mul ?_
    exact (contJ0 Φ₀ hΦ₀).comp (f := fun z : (Fin m → 𝕜) × Og 𝕜 r => (par z.1, z.2))
      ((hpar.comp continuous_fst.continuousOn fun z hz => hz.2.1).prodMk continuous_snd.continuousOn) fun z hz => hz.1
  have h1 := hcon.aestronglyMeasurable (μ := (Measure.pi fun _ : Fin m => μ).prod (ν.prod (Measure.pi fun _ : Fin r => μ))) (hV.inter hSm)
  rw [← Measure.restrict_restrict hV, ← e1] at h1
  have h2 := (aestronglyMeasurable_indicator_iff hV).2 h1
  have h3 : Set.indicator {z : (Fin m → 𝕜) × Og 𝕜 r | ∀ i, z.2.2 i ≠ 0} (fun z => w z.1 * J0 Φ₀ (par z.1) z.2) =
      fun z => w z.1 * J0 Φ₀ (par z.1) z.2 := by
    rw [Set.indicator_eq_self]
    intro z hz
    by_contra h
    have h' : ¬ ∀ i, z.2.2 i ≠ 0 := h
    exact hz (by simp only []; unfold J0 inI; rw [dif_neg h', mul_zero])
  rwa [h3] at h2

include hS hpar hw hΦ₀ hG hae hb hc in
theorem K_int : Integrable (fun z : (Fin m → 𝕜) × Og 𝕜 r => w z.1 * J0 Φ₀ (par z.1) z.2)
    (((Measure.pi fun _ : Fin m => μ).restrict S).prod (ν.prod (Measure.pi fun _ : Fin r => μ))) := by
  have hfin : IsFiniteMeasure ((Measure.pi fun _ : Fin m => μ).restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  have h1 : Integrable (fun z : (Fin m → 𝕜) × Og 𝕜 r => (Cc * Bc) * G z.2)
      (((Measure.pi fun _ : Fin m => μ).restrict S).prod (ν.prod (Measure.pi fun _ : Fin r => μ))) :=
    (integrable_const (Cc * Bc)).mul_prod hG
  refine h1.mono' (K_meas μ ν S hS par hpar w hw Φ₀ hΦ₀) ?_
  have a1 : ∀ᵐ z ∂(((Measure.pi fun _ : Fin m => μ).restrict S).prod (ν.prod (Measure.pi fun _ : Fin r => μ))), z.1 ∈ S :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hS.measurableSet)
  have a2 : ∀ᵐ z ∂(((Measure.pi fun _ : Fin m => μ).restrict S).prod (ν.prod (Measure.pi fun _ : Fin r => μ))), IsUnitaryGL z.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hae)
  filter_upwards [a1, a2] with z z1 z2
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (hc z.1 z1) (hb z.1 z1 z.2 z2) (norm_nonneg _) ((norm_nonneg _).trans (hc z.1 z1))

include hS hpar hw hΦ₀ hG hae hb hc in
theorem K_swap : ∫ p, ∫ x in S, w x * J0 Φ₀ (par x) p ∂(Measure.pi fun _ : Fin m => μ) ∂(ν.prod (Measure.pi fun _ : Fin r => μ)) =
    ∫ x in S, w x * ∫ p, J0 Φ₀ (par x) p ∂(ν.prod (Measure.pi fun _ : Fin r => μ)) ∂(Measure.pi fun _ : Fin m => μ) := by
  rw [integral_integral_swap (f := fun p x => w x * J0 Φ₀ (par x) p)
    (K_int μ ν S hS par hpar w hw Φ₀ hΦ₀ Bc Cc G hG hae hb hc).swap]
  simp_rw [integral_const_mul]

include hS hpar hw hΦ₀ hG hae hb hc in
theorem K_outer : Integrable (fun p => ∫ x in S, w x * J0 Φ₀ (par x) p ∂(Measure.pi fun _ : Fin m => μ)) (ν.prod (Measure.pi fun _ : Fin r => μ)) :=
  (K_int μ ν S hS par hpar w hw Φ₀ hΦ₀ Bc Cc G hG hae hb hc).integral_prod_right

include hS hb hc in
theorem K_bd (p : Og 𝕜 r) (hp : IsUnitaryGL p.1) : ‖∫ x in S, w x * J0 Φ₀ (par x) p ∂(Measure.pi fun _ : Fin m => μ)‖ ≤
    Cc * (Bc * G p) * ((Measure.pi fun _ : Fin m => μ).real S) := by
  refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun x hx => ?_
  rw [norm_mul]
  exact mul_le_mul (hc x hx) (hb x hx p hp) (norm_nonneg _) ((norm_nonneg _).trans (hc x hx))
end

end GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
