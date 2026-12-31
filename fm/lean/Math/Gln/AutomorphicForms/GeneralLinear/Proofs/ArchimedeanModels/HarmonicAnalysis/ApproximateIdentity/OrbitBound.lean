import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.KernelsOnClasses
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionOperators.IntegralFormula

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.PointwiseApproximateIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem isAddHaarMeasure_matrixMeasure (μ : Measure 𝕜) [μ.IsAddHaarMeasure] : (muM μ n n).IsAddHaarMeasure := by
  unfold muM
  have : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  infer_instance

theorem tsupport_kernel_subset_isUnit {β : Mx n 𝕜 → ℝ} (h : IsSymmetricBumpKernel β) : tsupport β ⊆ {x | IsUnit (of x)} := by rw [← tsupport_ofReal_comp]; exact h.1.2.2

theorem hasCompactSupport_of_kernel {β : Mx n 𝕜 → ℝ} (h : IsSymmetricBumpKernel β) : HasCompactSupport β := by
  have := h.1.2.1
  unfold HasCompactSupport at this ⊢
  rwa [tsupport_ofReal_comp] at this

theorem al_L_eq_prod_ga (A : UniformInfinitePlaces k 𝕜 ι) (β : ι → Mx n 𝕜 → ℝ) (y : ι → Mx n 𝕜) : al A β (L A y) = ∏ i, ga (β i) (y i) := by
  unfold al; rw [(L A).symm_apply_apply]

theorem form (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (A : UniformInfinitePlaces k 𝕜 ι) (β : ι → Mx n 𝕜 → ℝ) (hβ : ∀ i, IsSymmetricBumpKernel (β i)) (v : AdelicBoundedContinuous k n) (g : G k n) :
    Integrable (fun y => (al A β (L A y) : ℂ) * RankinSelbergDefinitions.orb v (L A y) g) (Measure.pi fun _ : ι => muM μ n n) ∧
    archKernelOperatorProd μ A β v g = ∫ y, (al A β (L A y) : ℂ) * RankinSelbergDefinitions.orb v (L A y) g ∂(Measure.pi fun _ : ι => muM μ n n) := by
  let _ : MeasurableSpace (Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) := borel _
  have : BorelSpace (Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) := ⟨rfl⟩
  have := hμ
  have : (muM μ n n).IsAddHaarMeasure := isAddHaarMeasure_matrixMeasure μ
  have : SigmaFinite (muM μ n n) := inferInstance
  have : (Measure.pi fun _ : ι => muM μ n n).IsAddHaarMeasure := inferInstance
  have hs : ∀ i, tsupport (β i) ⊆ {x | IsUnit (of x)} := fun i => tsupport_kernel_subset_isUnit (hβ i)
  have hc : ∀ i, HasCompactSupport (β i) := fun i => hasCompactSupport_of_kernel (hβ i)
  have hcd := contDiff_al A β (fun i => (hβ i).2.1) hs
  have hts : tsupport (al A β) ⊆ {m | IsUnit m} := (tsupport_al_subset_KK A β hc).trans (KK_subset_isUnit A β hs)
  have := ContinuousLinearEquiv.isAddHaarMeasure_map (L A) (Measure.pi fun _ : ι => muM μ n n)
  obtain ⟨N, e, he⟩ := ex_e ι
  have hFm : Integrable (fun m => (al A β m : ℂ) * RankinSelbergDefinitions.orb v m g) ((Measure.pi fun _ : ι => muM μ n n).map (L A)) :=
    (F_cont (al A β) hcd.continuous hts v g).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_productSupportImage A β hc) (fun m hm => by simp [productKernel_eq_zero_of_notMem A β m hm]))
  have emL : MeasurableEmbedding (L A : (ι → Mx n 𝕜) → Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) := (L (n := n) A).toHomeomorph.measurableEmbedding
  have hFy : Integrable (fun y => (al A β (L A y) : ℂ) * RankinSelbergDefinitions.orb v (L A y) g) (Measure.pi fun _ : ι => muM μ n n) := (emL.integrable_map_iff).1 hFm
  refine ⟨hFy, ?_⟩
  have mp := measurePreserving_piCongrLeft (fun _ : ι => muM μ n n) e
  have emP := (MeasurableEquiv.piCongrLeft (fun _ : ι => Mx n 𝕜) e).measurableEmbedding
  have hFx := (mp.integrable_comp_emb emP).2 hFy
  have hp : ∀ x : Fin N → Mx n 𝕜, (∏ j, (ga (β (e j)) (x j) : ℂ)) * v (g * (List.ofFn fun j => tt A (e j) (x j)).prod) =
      ((fun y => (al A β (L A y) : ℂ) * RankinSelbergDefinitions.orb v (L A y) g) ∘ (MeasurableEquiv.piCongrLeft (fun _ : ι => Mx n 𝕜) e)) x := by
    intro x
    have hx : ∀ j, MeasurableEquiv.piCongrLeft (fun _ : ι => Mx n 𝕜) e x (e j) = x j := fun j => by
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    have := pt A β hs v g (MeasurableEquiv.piCongrLeft (fun _ : ι => Mx n 𝕜) e x) e he
    simp only [hx] at this
    exact this
  rw [cJs_eq μ A β hs, ← he, fubini_list_prod (muM μ n n) v (fun i x => (ga (β i) x : ℂ)) (tt A) N e g (hFx.congr (Eventually.of_forall fun x => (hp x).symm))]
  simp only [hp]
  exact mp.integral_comp emP (fun y => (al A β (L A y) : ℂ) * RankinSelbergDefinitions.orb v (L A y) g)

def y0 : ι → Mx n 𝕜 := fun _ => (1 : Matrix (Fin n) (Fin n) 𝕜)

theorem L_one (A : UniformInfinitePlaces k 𝕜 ι) : L A (y0 : ι → Mx n 𝕜) = 1 := by
  refine Matrix.ext fun a b => ?_
  rw [ConvolutionIntegralFormula.L_apply]
  by_cases h : a = b
  · subst h
    have : (fun i : ι => (y0 i a a : 𝕜)) = 1 := by funext i; simp [y0]
    rw [this, map_one]; simp
  · have : (fun i : ι => (y0 i a b : 𝕜)) = 0 := by funext i; simp [y0, h]
    rw [this, map_zero]; simp [h]

theorem W_cont (A : UniformInfinitePlaces k 𝕜 ι) (v : AdelicBoundedContinuous k n) (g : G k n) : ContinuousAt (fun y : ι → Mx n 𝕜 => RankinSelbergDefinitions.orb v (L A y) g) y0 := by
  have h1 : ContinuousAt (fun m => RankinSelbergDefinitions.orb v m g) ((1 : GL (Fin n) (RankinSelbergDefinitions.EE k)).val) := by
    have oe : Topology.IsOpenEmbedding (Units.val : GL (Fin n) (RankinSelbergDefinitions.EE k) → Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) := Units.isOpenEmbedding_val
    rw [← oe.continuousAt_iff]
    have : ((fun m => RankinSelbergDefinitions.orb v m g) ∘ (Units.val : GL (Fin n) (RankinSelbergDefinitions.EE k) → _)) = fun u => v (g * jE u) := by
      funext u; exact orb_val v u g
    rw [this]
    exact (v.continuous.comp (continuous_const.mul (GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.cont_emb infiniteInclusion GeneralLinearForms.Proofs₂.AdeleNormBasics.continuous_einf))).continuousAt
  have h2 : ContinuousAt (fun y : ι → Mx n 𝕜 => L A y) y0 := (L A).continuous.continuousAt
  refine ContinuousAt.comp (g := fun m => RankinSelbergDefinitions.orb v m g) ?_ h2
  rw [L_one]; exact h1

theorem W_one (A : UniformInfinitePlaces k 𝕜 ι) (v : AdelicBoundedContinuous k n) (g : G k n) : RankinSelbergDefinitions.orb v (L A (y0 : ι → Mx n 𝕜)) g = v g := by
  rw [L_one]
  have := orb_val v 1 g
  rwa [map_one, mul_one] at this

theorem W_le (v : AdelicBoundedContinuous k n) (C : ℝ) (hC : ∀ g, ‖v g‖ ≤ C) (m : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) (g : G k n) : ‖RankinSelbergDefinitions.orb v m g‖ ≤ C := by
  by_cases h : IsUnit m
  · obtain ⟨u, rfl⟩ := h
    rw [orb_val]; exact hC _
  · unfold RankinSelbergDefinitions.orb; rw [dif_neg h]
    simpa using (norm_nonneg _).trans (hC g)

end GeneralLinearForms.Proofs₂.PointwiseApproximateIdentity
