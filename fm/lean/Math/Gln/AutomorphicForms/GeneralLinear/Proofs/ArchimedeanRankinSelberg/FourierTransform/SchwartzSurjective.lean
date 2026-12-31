import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Descent

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchwartzFourierSurjective
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

theorem Fm_const_mul {n : ℕ} (c : ℂ) (f : Mx n 𝕜 → ℂ) (y : Mx n 𝕜) : MatrixFourierTransform₂ μ (fun x => c * f x) y = c * MatrixFourierTransform₂ μ f y := by
  unfold MatrixFourierTransform₂
  simp_rw [mul_assoc]
  rw [integral_const_mul]

theorem Fm_mul_const {n : ℕ} (c : ℂ) (f : Mx n 𝕜 → ℂ) (y : Mx n 𝕜) : MatrixFourierTransform₂ μ (fun x => f x * c) y = MatrixFourierTransform₂ μ f y * c := by
  simp_rw [mul_comm _ c]; exact Fm_const_mul μ c f y

theorem pre (hfm : ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion) (hμ : IsSelfDualMeasure μ) {n : ℕ} (Ξ : 𝓢(Mx n 𝕜, ℂ)) : ∃ Ψ : 𝓢(Mx n 𝕜, ℂ), ∀ x, MatrixFourierTransform₂ μ Ψ x = Ξ x := by
  obtain ⟨X1, -, h1⟩ := hfm 𝕜 μ hμ n Ξ
  obtain ⟨X2, h2, -⟩ := hfm 𝕜 μ hμ n X1
  obtain ⟨X3, -, h3⟩ := hfm 𝕜 μ hμ n X2
  exact ⟨X3, fun x => by rw [h3, h2, h1, neg_neg]⟩

theorem Fm2_eq_mul_of_tensor {i l : ℕ} (Z : Mx i 𝕜 × Mx l 𝕜 → ℂ) (A : Mx i 𝕜 → ℂ) (B : Mx l 𝕜 → ℂ) (hZ : ∀ p, Z p = A p.1 * B p.2)
    (p : Mx i 𝕜 × Mx l 𝕜) : BlockPairFourierTransform μ Z p = MatrixFourierTransform₂ μ A p.1 * MatrixFourierTransform₂ μ B p.2 := by
  unfold BlockPairFourierTransform FirstBlockFourierTransform
  simp only [hZ]
  simp_rw [Fm_mul_const, Fm_const_mul]

theorem inj (hpfd : DoubleFourierSchwartzInversion) (hμ : IsSelfDualMeasure μ) {i l : ℕ} (X Y : 𝓢(Mx i 𝕜 × Mx l 𝕜, ℂ)) (h : ∀ p, BlockPairFourierTransform μ X p = BlockPairFourierTransform μ Y p) (p) : X p = Y p := by
  obtain ⟨Z, z1, z2⟩ := hpfd 𝕜 μ hμ i l X
  obtain ⟨W, w1, w2⟩ := hpfd 𝕜 μ hμ i l Y
  have e : (Z : Mx i 𝕜 × Mx l 𝕜 → ℂ) = W := funext fun q => by rw [z1, w1, h]
  have := z2 (-p)
  rw [e, w2, neg_neg] at this
  exact this.symm

theorem exists_schwartz_eq_of_hasCompactSupport (α : 𝕜 → ℂ) (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α) (h2 : HasCompactSupport α) :
    ∃ A : 𝓢(Mx 1 𝕜, ℂ), ∀ τ, A τ = α (τ 0 0) := by
  have c1 : HasCompactSupport (fun τ : Mx 1 𝕜 => α (τ 0 0)) :=
    h2.comp_homeomorph ((Homeomorph.funUnique (Fin 1) (Fin 1 → 𝕜)).trans (Homeomorph.funUnique (Fin 1) 𝕜))
  have c2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun τ : Mx 1 𝕜 => α (τ 0 0)) := h1.comp (contDiff_apply_apply ℝ 𝕜 0 0)
  exact ⟨c1.toSchwartzMap c2, fun τ => rfl⟩

theorem main : ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → SchwartzTensorProduct → DoubleFourierSchwartzInversion → St_sl → ExistsDescentSchwartzFunction → ExistsDescentTestFunction := by
  intro hfm hsten hpfd hsl hdxi 𝕜 _ _ _ μ hμ l α ρ η Θ a1 a2 a3 r1 r2 e1 e2
  have := hμ.1
  have : (muM μ 1 l).IsAddHaarMeasure := by
    unfold muM
    have : (Measure.pi fun _ : Fin l => μ).IsAddHaarMeasure := inferInstance
    have : SigmaFinite (Measure.pi fun _ : Fin l => μ) := inferInstance
    infer_instance
  obtain ⟨Θ', t1, -⟩ := hfm 𝕜 μ hμ l Θ
  obtain ⟨Ξ, hΞ⟩ := hdxi 𝕜 μ hμ.1 l α ρ η Θ' a1 a2 a3 r1 r2 e1 e2
  obtain ⟨Ψ, hΨ⟩ := pre μ hfm hμ Ξ
  obtain ⟨A, hA⟩ := exists_schwartz_eq_of_hasCompactSupport α a1 a2
  obtain ⟨a₀, ha⟩ := pre μ hfm hμ A
  have hri : ∀ v τ h, Integrable (fun u => MatrixFourierTransform₂ μ Ψ (cR τ u v h)) (muM μ 1 l) ∧
      ∫ u, MatrixFourierTransform₂ μ Ψ (cR τ u v h) ∂muM μ 1 l = η v * (∫ u, ρ u ∂muM μ 1 l) * α (τ 0 0) * MatrixFourierTransform₂ μ Θ h := by
    intro v τ h
    have e : (fun u => MatrixFourierTransform₂ μ Ψ (cR τ u v h)) = fun u => (η v * α (τ 0 0) * MatrixFourierTransform₂ μ Θ h) * ρ u := by
      funext u; rw [hΨ, hΞ, t1]; ring
    rw [e]
    refine ⟨(r1.continuous.integrable_of_hasCompactSupport r2).const_mul _, ?_⟩
    rw [integral_const_mul]; ring
  refine ⟨Ψ, a₀, ⟨fun τ => by rw [ha, hA], fun v t h => ?_, hri⟩⟩
  obtain ⟨X, x1, x2⟩ := hsl 𝕜 μ hμ 1 l Ψ v
  obtain ⟨Y, hY⟩ := hsten _ _ ((η v * ∫ u, ρ u ∂muM μ 1 l) • a₀) Θ
  refine ⟨(x1 (t, h)).1, ?_⟩
  rw [← (x1 (t, h)).2, inj μ hpfd hμ X Y (fun p => ?_) (t, h), hY]
  · simp [mul_assoc]
  · rw [← (x2 p).2, (hri v p.1 p.2).2, Fm2_eq_mul_of_tensor μ Y _ _ hY]
    have : (⇑((η v * ∫ u, ρ u ∂muM μ 1 l) • a₀) : Mx 1 𝕜 → ℂ) = fun x => (η v * ∫ u, ρ u ∂muM μ 1 l) * a₀ x := by
      funext x; simp
    rw [this, Fm_const_mul, ha, hA]

end GeneralLinearForms.Proofs₂.SchwartzFourierSurjective
