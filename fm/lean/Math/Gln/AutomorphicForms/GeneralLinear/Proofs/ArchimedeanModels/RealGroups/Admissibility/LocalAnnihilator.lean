import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.FiniteSpan

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealGroupAdmissibility
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open Polynomial

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ} {H : Type} [Group H]

theorem continuous_iterate_rightConvolution (hG : BumpCommutesWithIsotypicMean) (μ : Measure 𝕜) (ν : Measure (GL (Fin n) 𝕜)) (hμ : μ.IsAddHaarMeasure) (hν : NuK ν) (β : Mx n 𝕜 → ℝ) (hβ : IsSymmetricBumpKernel β)
    (hi : ∀ (o x : GL (Fin n) 𝕜), IsUnitaryGL o → β (o * x * o⁻¹).val = β x.val) (φ : GL (Fin n) 𝕜 → ℂ) (hφ : Continuous φ) (m : ℕ) :
    Continuous ((GeneralLinearForms.ArchimedeanModels.Rb μ (MonoidHom.id _) (fun x => (β x.val : ℂ)))^[m] φ) := by
  induction m with
  | zero => exact hφ
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (hG 𝕜 μ n ν β (fun _ => 0) _ hμ hν hβ hi continuous_const ih).1

theorem qR_cont (hG : BumpCommutesWithIsotypicMean) (μ : Measure 𝕜) (ν : Measure (GL (Fin n) 𝕜)) (hμ : μ.IsAddHaarMeasure) (hν : NuK ν) (β : Mx n 𝕜 → ℝ) (hβ : IsSymmetricBumpKernel β)
    (hi : ∀ (o x : GL (Fin n) 𝕜), IsUnitaryGL o → β (o * x * o⁻¹).val = β x.val) (q : ℂ[X]) (φ : GL (Fin n) 𝕜 → ℂ) (hφ : Continuous φ) :
    Continuous (qR μ (MonoidHom.id _) q (fun x => (β x.val : ℂ)) φ) := by
  unfold qR
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_iterate_rightConvolution hG μ ν hμ hν β hβ hi φ hφ m)

theorem delta (hB : InvariantBumpExists) (hP : BumpOperatorApproximatesScalar) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (φ : GL (Fin n) 𝕜 → ℂ) (hφ : Continuous φ)
    (h0 : ∀ β' : Mx n 𝕜 → ℝ, IsSymmetricBumpKernel β' → GeneralLinearForms.ArchimedeanModels.Rb μ (MonoidHom.id _) (fun x => (β' x.val : ℂ)) φ 1 = 0) : φ 1 = 0 := by
  by_contra hne
  have hpos : 0 < ‖φ 1‖ := norm_pos_iff.2 hne
  have hU : IsOpen {x : GL (Fin n) 𝕜 | ‖φ x - φ 1‖ < ‖φ 1‖ / 2} := isOpen_lt ((hφ.sub continuous_const).norm) continuous_const
  obtain ⟨β', h1, -, h3⟩ := hB 𝕜 n _ hU (by simp [hpos])
  obtain ⟨c, hc, h4⟩ := hP 𝕜 μ n β' hμ h1
  have h5 := h4 φ 1 (‖φ 1‖ / 2) hφ (fun x hx => by rw [one_mul]; exact (h3 x hx).le)
  rw [h0 β' h1, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le] at h5
  nlinarith

theorem loc (hrk : St_rk) (hL : PrincipalSeriesIsotypicAnnihilator) (hK : BumpCompositionIsKernelOperator) (hB : InvariantBumpExists) (hG : BumpCommutesWithIsotypicMean) (hP : BumpOperatorApproximatesScalar)
    (μ : Measure 𝕜) (ν : Measure (GL (Fin n) 𝕜)) (hμ : μ.IsAddHaarMeasure) (hν : NuK ν) (j : GL (Fin n) 𝕜 →* H) (L : List CharacterEntry) (hl : L.length = n)
    {Y : Type} (J : GL (Fin n) 𝕜 → Y) (𝒯 : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ 𝒯] (V : Set (H → ℂ))
    (hc : ∀ v ∈ V, ∀ g, Continuous fun x => v (g * j x))
    (ht : ∀ v ∈ V, ∀ g, ∃ θ ∈ 𝒯, ∀ o, IsUnitaryGL o → v (g * j o) = θ (J o)) :
    ∃ (β : Mx n 𝕜 → ℝ) (q : ℂ[X]), IsSymmetricBumpKernel β ∧ q.eval 0 ≠ 0 ∧ ∀ v ∈ V,
      (∀ F : GL (Fin n) 𝕜 → ℂ, IsRapidlyIntegrableKernel μ F → (∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ g, GeneralLinearForms.ArchimedeanModels.Rb μ (MonoidHom.id _) F φ g = 0) → ∀ g, GeneralLinearForms.ArchimedeanModels.Rb μ j F v g = 0) →
      ∀ g, qR μ j q (fun x => (β x.val : ℂ)) v g = 0 := by
  set Gs : Set (GL (Fin n) 𝕜 → ℂ) := {w | ∃ v ∈ V, ∃ g, w = fun x => v (g * j x)} with hGs
  obtain ⟨𝒮, hS1, hS2, hS3⟩ := pick (fun o : GL (Fin n) 𝕜 => IsUnitaryGL o) J Gs 𝒯 (by
    rintro _ ⟨v, hv, g, rfl⟩; exact ht v hv g)
  have hWc : ∀ w ∈ Submodule.span ℂ Gs, Continuous w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨v, hv, g, rfl⟩ := hw; exact hc v hv g
    | zero => exact continuous_const
    | add a b _ _ ha hb => exact ha.add hb
    | smul c a _ ha => exact continuous_const.smul ha
  have hWt : ∀ w ∈ Submodule.span ℂ Gs, ∀ o : GL (Fin n) 𝕜, (fun x => w (o * x)) ∈ Submodule.span ℂ Gs := by
    intro w hw o
    have : (Submodule.span ℂ Gs).map (LinearMap.funLeft ℂ ℂ (fun x => o * x)) ≤ Submodule.span ℂ Gs := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨v, hv, g, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨v, hv, g * j o, ?_⟩
      funext x
      show v (g * j (o * x)) = v (g * j o * j x)
      rw [map_mul, mul_assoc]
    exact this ⟨w, hw, rfl⟩
  obtain ⟨ε, he0, he1, he2⟩ := hrk 𝕜 n ν 𝒮 hν hS2 (fun θ hθ => hWc θ (hS1 hθ)) (fun θ hθ o _ => hS3 _ (hWt θ (hS1 hθ) o))
  obtain ⟨β, q, hb1, hb2, hq, hb3⟩ := hL 𝕜 μ n ν L 𝒮 ε hμ hν hl hS2 he0 he2
  refine ⟨β, q, hb1, hq, fun v hv hF g => ?_⟩
  have hev : eK ν j ε v = v := by
    funext g
    obtain ⟨θ, hθ, e⟩ := hS3 (fun x => v (g * j x)) (Submodule.subset_span ⟨v, hv, g, rfl⟩)
    have h1 := he1 θ hθ 1 isUnitary_one_generalLinearGroup
    rw [e 1 isUnitary_one_generalLinearGroup] at h1
    simp only [map_one, mul_one, one_mul] at h1
    rw [h1]
    unfold eK
    refine integral_congr_ae ?_
    filter_upwards [hν.2.1] with o ho
    rw [e o ho]
  have key : ∀ β' : Mx n 𝕜 → ℝ, IsSymmetricBumpKernel β' → ∀ g, GeneralLinearForms.ArchimedeanModels.Rb μ j (fun x => (β' x.val : ℂ)) (qR μ j q (fun x => (β x.val : ℂ)) v) g = 0 := by
    intro β' hβ' g
    obtain ⟨F, hF1, hF2⟩ := hK 𝕜 μ n ν β β' q ε hμ hν hb1 hβ' he0
    have h1 := hF2 H j v (hc v hv) g
    rw [hev] at h1
    rw [← h1]
    refine hF F hF1 (fun φ hφ g => ?_) g
    have hφc : Continuous φ := GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.continuous_of_smoothAt_id hφ.1
    rw [hF2 _ (MonoidHom.id _) φ (fun g => hφc.comp (continuous_const.mul continuous_id)) g]
    have : qR μ (MonoidHom.id _) q (fun x => (β x.val : ℂ)) (eK ν (MonoidHom.id _) ε φ) = fun _ => 0 := funext fun g => hb3 φ hφ g
    rw [this, rightConvolution_zero]
  have hd := delta hB hP μ hμ (qR μ (MonoidHom.id _) q (fun x => (β x.val : ℂ)) (fun x => v (g * j x)))
    (qR_cont hG μ ν hμ hν β hb1 hb2 q _ (hc v hv g)) (fun β' hβ' => by
      have h2 := key β' hβ' g
      have h3 := Rb_mul_eq_Rb_id μ j (fun x => (β' x.val : ℂ)) (qR μ j q (fun x => (β x.val : ℂ)) v) g 1
      rw [map_one, mul_one, h2] at h3
      rw [h3]
      congr 1
      funext x; exact (qR_tr μ j q _ v g x).symm)
  rw [← qR_tr, map_one, mul_one] at hd
  exact hd

end GeneralLinearForms.Proofs₂.RealGroupAdmissibility
