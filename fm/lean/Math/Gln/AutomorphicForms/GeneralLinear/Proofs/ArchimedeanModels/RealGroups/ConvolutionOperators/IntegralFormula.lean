import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionOperators.OrbitContinuity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def tt (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : Mx n 𝕜) : G k n := if h : IsUnit (of x) then jA A i h.unit else 1

theorem placeConvolution_eq_integral_matrixMeasure [MeasurableSpace 𝕜] (μ : Measure 𝕜) (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (β : Mx n 𝕜 → ℝ) (hs : tsupport β ⊆ {x | IsUnit (of x)}) (w : G k n → ℂ) (g : G k n) :
    cJ μ A i (fun x => (β x.val : ℂ)) w g = ∫ x, (ga β x : ℂ) * w (g * tt A i x) ∂muM μ n n := by
  unfold cJ GeneralLinearIntegral
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : IsUnit (of x)
  · have e : (hx.unit.val : Mx n 𝕜) = x := rfl
    simp only [ex0, dif_pos hx, tt, ga, e]
    push_cast
    ring
  · have h0 : β x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
    simp [ex0, hx, ga, h0]

theorem cJs_eq [MeasurableSpace 𝕜] (μ : Measure 𝕜) (A : UniformInfinitePlaces k 𝕜 ι) (β : ι → Mx n 𝕜 → ℝ) (hs : ∀ i, tsupport (β i) ⊆ {x | IsUnit (of x)}) (v : G k n → ℂ) :
    archKernelOperatorProd μ A β v = (Finset.univ : Finset ι).toList.foldr (fun i (w : G k n → ℂ) (g : G k n) => ∫ x, (ga (β i) x : ℂ) * w (g * tt A i x) ∂muM μ n n) v := by
  unfold archKernelOperatorProd
  congr 1
  funext i w g
  exact placeConvolution_eq_integral_matrixMeasure μ A i (β i) (hs i) w g

theorem pt (A : UniformInfinitePlaces k 𝕜 ι) (β : ι → Mx n 𝕜 → ℝ) (hs : ∀ i, tsupport (β i) ⊆ {x | IsUnit (of x)}) (v : AdelicBoundedContinuous k n) (g : G k n) (y : ι → Mx n 𝕜)
    {N : ℕ} (e : Fin N ≃ ι) (he : List.ofFn e = (Finset.univ : Finset ι).toList) :
    (∏ j, (ga (β (e j)) (y (e j)) : ℂ)) * v (g * (List.ofFn fun j => tt A (e j) (y (e j))).prod) = (al A β (L A y) : ℂ) * RankinSelbergDefinitions.orb v (L A y) g := by
  have h1 : (∏ j, (ga (β (e j)) (y (e j)) : ℂ)) = (al A β (L A y) : ℂ) := by
    unfold al
    rw [(L A).symm_apply_apply]
    push_cast
    exact Equiv.prod_comp e (fun i => (ga (β i) (y i) : ℂ))
  rw [h1]
  by_cases hu : ∀ i, IsUnit (of (y i))
  · have hL := (unit_L A y).2 hu
    have h2 : (List.ofFn fun j => tt A (e j) (y (e j))) = (Finset.univ : Finset ι).toList.map (jE ∘ fun i => A.infinitePlaceEmbedding₃ i (hu i).unit) := by
      rw [← he, List.map_ofFn]
      congr 1
      funext j
      simp only [tt, dif_pos (hu (e j)), Function.comp]
      rfl
    rw [h2, ← List.map_map, ← map_list_prod, prodL A y hu hL, ← orb_val, IsUnit.unit_spec]
  · have : L A y ∉ ProductSupportImage A β := fun h => hu ((unit_L A y).1 (KK_subset_isUnit A β hs h))
    rw [productKernel_eq_zero_of_notMem A β _ this]
    simp

theorem ex_e (ι : Type) [Fintype ι] : ∃ (N : ℕ) (e : Fin N ≃ ι), List.ofFn e = (Finset.univ : Finset ι).toList := by
  refine ⟨_, List.Nodup.getEquivOfForallMemList (Finset.univ : Finset ι).toList (Finset.nodup_toList _) (fun x => by simp), ?_⟩
  exact List.ofFn_get _

theorem main : BumpProductAsSingleIntegral := by
  intro k _ _ _ _ 𝕜 _ _ _ μ ι _ A n β hμ hβ
  letI : MeasurableSpace (Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) := borel _
  haveI : BorelSpace (Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) := ⟨rfl⟩
  haveI := hμ
  haveI : (muM μ n n).IsAddHaarMeasure := by
    unfold muM
    have : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
    have : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
    infer_instance
  haveI : SigmaFinite (muM μ n n) := inferInstance
  haveI : (Measure.pi fun _ : ι => muM μ n n).IsAddHaarMeasure := inferInstance
  have hs : ∀ i, tsupport (β i) ⊆ {x | IsUnit (of x)} := fun i => by rw [← tsupport_ofReal_comp]; exact (hβ i).1.2.2
  have hc : ∀ i, HasCompactSupport (β i) := fun i => by
    have := (hβ i).1.2.1
    unfold HasCompactSupport at this ⊢
    rwa [tsupport_ofReal_comp] at this
  have hcd := contDiff_al A β (fun i => (hβ i).2.1) hs
  have hts : tsupport (al A β) ⊆ {m | IsUnit m} := (tsupport_al_subset_KK A β hc).trans (KK_subset_isUnit A β hs)
  refine ⟨borel _, ⟨rfl⟩, (Measure.pi fun _ : ι => muM μ n n).map (L A), al A β, ContinuousLinearEquiv.isAddHaarMeasure_map (L A) _, hcd,
    HasCompactSupport.intro (isCompact_productSupportImage A β hc) (fun m hm => productKernel_eq_zero_of_notMem A β m hm), hts, ?_⟩
  intro v g
  haveI := ContinuousLinearEquiv.isAddHaarMeasure_map (L A) (Measure.pi fun _ : ι => muM μ n n)
  obtain ⟨N, e, he⟩ := ex_e ι
  have hFm : Integrable (fun m => (al A β m : ℂ) * RankinSelbergDefinitions.orb v m g) ((Measure.pi fun _ : ι => muM μ n n).map (L A)) :=
    (F_cont (al A β) hcd.continuous hts v g).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_productSupportImage A β hc) (fun m hm => by simp [productKernel_eq_zero_of_notMem A β m hm]))
  have emL : MeasurableEmbedding (L A : (ι → Mx n 𝕜) → Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) := (L (n := n) A).toHomeomorph.measurableEmbedding
  have hFy : Integrable (fun y => (al A β (L A y) : ℂ) * RankinSelbergDefinitions.orb v (L A y) g) (Measure.pi fun _ : ι => muM μ n n) := (emL.integrable_map_iff).1 hFm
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
  rw [emL.integral_map]
  exact mp.integral_comp emP (fun y => (al A β (L A y) : ℂ) * RankinSelbergDefinitions.orb v (L A y) g)

end GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula
