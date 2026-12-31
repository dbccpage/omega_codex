import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.RepresentingVectorBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.Measurability

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingRepresentingVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (continuous_of_smoothAt_id)
theorem main : ConverseTheoremPreliminaries.SliceMeasureIntegration → JacquetFunctionals.InducedSpaceStability → JacquetFunctionals.St_k2 → DixmierMalliavinFactorisation₂ → GodementBoundForComplexKernels → FiniteRegularityRieszRepresentation → AdjointOfDifferentiableKernel → KernelProductAdjointPair → KernelOperatorPreservesSmoothVectors → PrincipalSeriesPairingBound → BorelFunctionalSmoothCoefficients → PrincipalSeriesMapExistence := by
  intro hslz hk1d hk2 hdm hgod hrz hcks hcjV hnak hpkb hpkM k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 ℓ₀ x τ ν hsd hν hcs h𝒱 hprt
  have hμ := hsd.1
  have : IsFiniteMeasure (mu0 k f.n) := (hslz k f.n f.pos).1
  have hK := (hk2 𝕜 f.n).1
  obtain ⟨ρ, hdm⟩ := hdm 𝕜 μ f.n hsd
  obtain ⟨⟨N1, Cp, hpk⟩, -⟩ := hpkb k 𝕜 μ ι A f M 𝒰 𝒱 ℓ₀ x τ ν hμ hν hcs h𝒱 hprt
  obtain ⟨hI, hmv⟩ := hpkM k 𝕜 μ ι A f M 𝒰 𝒱 ℓ₀ x τ ν hμ hν hcs h𝒱 hprt
  obtain ⟨N2, hgod⟩ := hgod k 𝕜 μ ι A f M 𝒰 ρ hμ hcs
  obtain ⟨N3, hrz⟩ := hrz k 𝕜 μ ι A f M 𝒰 𝒱 ρ hμ hcs h𝒱
  obtain ⟨S, b, hb, hrep⟩ := hdm (max N1 (max N2 N3))
  set J := Fintype.piFinset fun _ : ι => S with hJ
  have hJm : ∀ w ∈ J, ∀ i, w i ∈ S := fun w hw i => Fintype.mem_piFinset.1 hw i
  set Fs : (ι → List (Fin f.n × Fin f.n × Bool)) → ι → GL (Fin f.n) 𝕜 → ℂ := fun w i x => conj (b (w i) x⁻¹) with hFsd
  have hFs : ∀ w ∈ J, ∀ i, IsCompactlySupportedContDiffKernel (max N1 (max N2 N3)) ρ (Fs w i) := fun w hw i => (hcks 𝕜 μ f.n _ ρ _ hμ (hb (w i) (hJm w hw i))).1
  have hKM : ∀ w ∈ J, ∀ i, IsRapidlyIntegrableKernel μ (Fs w i) := fun w hw i => (hcks 𝕜 μ f.n _ ρ _ hμ (hFs w hw i)).2
  have ex : ∀ w, ∃ (T : 𝒱 →ₗ[ℂ] 𝒱) (Cg Cn C1 : ℝ), w ∈ J → (∀ b : 𝒱, ((T b).1 : G k f.n → ℂ) = complexKernelOperatorProd μ A (Fs w) b.1) ∧
      (∀ (u : 𝒱) g, ‖(T u).1 g‖ ≤ Cg * ∫ y, ‖u.1 y‖ ∂mu0 k f.n) ∧ (∀ u : 𝒱, DerivativeWordsBound A N1 (T u).1 (Cn * ‖u.1‖)) ∧
      ∀ (Λ : (G k f.n → ℂ) →ₗ[ℂ] ℂ) (C : ℝ), 0 ≤ C → (∀ b ∈ 𝒱, ‖Λ b‖ ^ 2 ≤ C * n2 (b : G k f.n → ℂ)) →
        ∃ p ∈ 𝒰, (∀ b ∈ 𝒱, Λ (complexKernelOperatorProd μ A (Fs w) b) = ip (b : G k f.n → ℂ) p) ∧ ‖p‖ ≤ C1 * √C := fun w => by
    by_cases hw : w ∈ J
    · obtain ⟨T, -, hT, -, -⟩ := hcjV k 𝕜 μ ι A f M 𝒰 𝒱 hμ hcs h𝒱 (Fs w) (hKM w hw)
      obtain ⟨Cg, hCg⟩ := hgod (Fs w) fun i => CK_of_le ((le_max_left _ _).trans (le_max_right _ _)) (hFs w hw i)
      obtain ⟨Cn, hCn⟩ := hnak k 𝕜 μ ι A f M 𝒰 𝒱 N1 ρ (Fs w) hμ hcs h𝒱 fun i => CK_of_le (le_max_left _ _) (hFs w hw i)
      obtain ⟨C1, hC1⟩ := hrz (Fs w) fun i => CK_of_le ((le_max_right _ _).trans (le_max_right _ _)) (hFs w hw i)
      refine ⟨T, Cg, Cn, C1, fun _ => ⟨hT, fun u g => ?_, fun u => ?_, hC1⟩⟩
      · rw [hT u]; exact hCg u.1 ((h𝒱 _).1 u.2).1 g
      · obtain ⟨u', -, e, hna⟩ := hCn u.1 u.2
        have : (T u).1 = u' := DFunLike.coe_injective (by rw [hT u, e])
        rw [this]; exact hna
    · exact ⟨0, 0, 0, 0, fun h => absurd h hw⟩
  choose T Cg Cn C1 hex using ex
  have hAd : ∀ φ : ι → GL (Fin f.n) 𝕜 → ℂ, (∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))) → ∀ w : ι → List (Fin f.n × Fin f.n × Bool),
      ∀ i, wordDerivative (w i) (φ i) ∈ NormalisedPrincipalSeries (mir (x i)) := fun φ h w i => (hk1d 𝕜 f.n _ (φ i) (φ i) (h i) (h i)).2.2.2.1 (w i)
  have hstep : ∀ φ : ι → GL (Fin f.n) 𝕜 → ℂ, (∀ i, φ i ∈ NormalisedPrincipalSeries (mir (x i))) → ∀ v : 𝒱,
      TranslateFunctionalIntegral ν A τ φ v.1 = ∑ w ∈ J, TranslateFunctionalIntegral ν A τ (fun i => wordDerivative (w i) (φ i)) (T w v).1 := by
    intro φ hφ v
    have hm := fun w (hw : w ∈ J) => hmv (fun i => wordDerivative (w i) (φ i)) (hAd φ hφ w) ρ (fun i => b (w i))
      (fun i => CK_of_le (Nat.zero_le _) (hb (w i) (hJm w hw i))) v.1 v.2 (T w v).1 (T w v).2 ((hex w hw).1 v)
    rw [step μ A τ ν S b φ (fun i g => hrep (φ i) (hφ i).1 g) v.1 (fun w hw => (hm w hw).1)]
    exact Finset.sum_congr rfl fun w hw => (hm w hw).2
  set V := (mu0 k f.n).real Set.univ with hV
  refine ⟨3 * S.sup List.length, ∑ t ∈ J ×ˢ J ×ˢ J, |C1 t.1| * (|Cp| * |Cn t.2.2| * |Cg t.2.1| * √V), fun φ hφ => ?_⟩
  set ψ : (ι → List (Fin f.n × Fin f.n × Bool)) × (ι → List (Fin f.n × Fin f.n × Bool)) × (ι → List (Fin f.n × Fin f.n × Bool)) →
    ι → GL (Fin f.n) 𝕜 → ℂ := fun t i => wordDerivative (t.2.2 i) (wordDerivative (t.2.1 i) (wordDerivative (t.1 i) (φ i))) with hψd
  have hψ : ∀ t i, ψ t i ∈ NormalisedPrincipalSeries (mir (x i)) := fun t => hAd _ (hAd _ (hAd φ hφ t.1) t.2.1) t.2.2
  have hψc : ∀ t i, Continuous (ψ t i) := fun t i => continuous_of_smoothAt_id (hψ t i).1
  obtain ⟨p, p1, p2, p3⟩ := assemble 𝒰 𝒱 (J ×ˢ J ×ˢ J) (fun v => TranslateFunctionalIntegral ν A τ φ v.1)
    (fun t v => TranslateFunctionalIntegral ν A τ (ψ t) (T t.2.2 (T t.2.1 (T t.1 v))).1)
    (fun v => by
      show TranslateFunctionalIntegral ν A τ φ v.1 = _
      rw [hstep φ hφ v, Finset.sum_product]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [hstep _ (hAd φ hφ w1) _, Finset.sum_product]
      exact Finset.sum_congr rfl fun w2 _ => hstep _ (hAd _ (hAd φ hφ w1) w2) _)
    (fun t => |C1 t.1| * (|Cp| * |Cn t.2.2| * |Cg t.2.1| * √V) * ∏ i, sK (ψ t i))
    (fun t ht => by
      obtain ⟨h1, h23⟩ := Finset.mem_product.1 ht
      obtain ⟨h2, h3⟩ := Finset.mem_product.1 h23
      obtain ⟨l, hl⟩ := PKl A 𝒱 τ ν (ψ t) fun v hv => hI v hv (ψ t) (hψc t)
      obtain ⟨p, p1, p2, p3⟩ := one μ A 𝒰 𝒱 l (T t.1) (T t.2.1) (T t.2.2) (Fs t.1) (hex _ h1).1 (Cg t.2.1) (hex _ h2).2.1 (Cn t.2.2) Cp
        (∏ i, sK (ψ t i)) N1 (hex _ h3).2.2.1
        (fun u B hB => by
          rw [hl]
          exact hpk u.1 u.2 B hB (ψ t) (fun i => sK (ψ t i)) fun i => ⟨hψc t i, fun o ho => norm_le_unitarySupNorm hK (hψc t i) o ho⟩)
        (Finset.prod_nonneg fun i _ => unitarySupNorm_nonneg hK (hψc t i)) (C1 t.1) (hex _ h1).2.2.2
      exact ⟨p, p1, fun v => by rw [← hl]; exact p2 v, p3⟩)
  refine ⟨p, p1, fun v hv => p2 ⟨v, hv⟩, fun B hB => p3.trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨h1, h23⟩ := Finset.mem_product.1 ht
  obtain ⟨h2, h3⟩ := Finset.mem_product.1 h23
  refine Finset.prod_le_prod₀ (fun i _ => unitarySupNorm_nonneg hK (hψc t i)) fun i _ => unitarySupNorm_le fun o ho => ?_
  have e : ψ t i = wordDerivative (t.2.2 i ++ (t.2.1 i ++ t.1 i)) (φ i) := by simp only [hψd, fieldWord_append]
  rw [e]
  refine hB i _ ?_ o ho
  have l1 := Finset.le_sup (f := List.length) (hJm _ h1 i)
  have l2 := Finset.le_sup (f := List.length) (hJm _ h2 i)
  have l3 := Finset.le_sup (f := List.length) (hJm _ h3 i)
  simp only [List.length_append]
  omega

end GeneralLinearForms.Proofs₂.InducedPairingRepresentingVector
