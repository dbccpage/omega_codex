import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.OnePlaceZetaIntegrals.Factorisation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.DeepCharacters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem core (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (i : ι) (W : GL (Fin n) 𝕜 → GL (Fin n) 𝕜 → ℂ) (kp kp' : (ι → GL (Fin n) 𝕜) → ℂ)
    (mm mm' : GL (Fin n) 𝕜 → (ι → GL (Fin n) 𝕜) → ℂ)
    (hk : ∀ x x' : ι → GL (Fin n) 𝕜, (∀ j, j ≠ i → x j = x' j) → kp x = kp x')
    (hk' : ∀ x x' : ι → GL (Fin n) 𝕜, (∀ j, j ≠ i → x j = x' j) → kp' x = kp' x')
    (hm : ∀ z x, mm z x = kp x * W (x i) z) (hm' : ∀ z x, mm' z x = kp' x * W (x i)⁻¹ z) (hm1 : ∀ z, mm z 1 = W 1 z)
    (hW : ∀ x₀ y x', W (x₀ * y) x' = W y (x₀⁻¹ * x')) (hc : ∀ z, Continuous (mm z))
    (P P' : ℂ → ℂ → Prop) (hP : ∀ s L L₂, P s L → P s L₂ → L = L₂) (hP' : ∀ s L L₂, P' s L → P' s L₂ → L = L₂)
    (c b : ℂ) (σ : ℝ)
    (hpo : ∀ (Ψ : ι → 𝓢(Mx n 𝕜, ℂ)) (z : GL (Fin n) 𝕜), ∃ I : ℂ → ℂ, IsEntireBoundedInStrips I ∧ ∀ s : ℂ, σ < s.re → ∃ L L' : ℂ, P s L ∧ L ≠ 0 ∧ P' s L' ∧
      Integrable (ZIi (fun i => Ψ i) (mm z) s) (Measure.pi fun _ : ι => muM μ n n) ∧
      I s = L * ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) (mm z) s ∧ I (1 - s) = c * exp (b * s) * L' * ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) (mm' z) s) :
    ∃ (D N : ℂ → ℂ) (σ : ℝ), (∃ s, σ < s.re ∧ D s ≠ 0) ∧ (∃ s, σ < s.re ∧ N s ≠ 0) ∧ ∀ (Ψ : 𝓢(Mx n 𝕜, ℂ)) (x₀ x' : GL (Fin n) 𝕜), ∃ I : ℂ → ℂ, IsEntireBoundedInStrips I ∧ ∀ s : ℂ, σ < s.re →
      I s = D s * GodementJacquetIntegralLeft μ (MonoidHom.id _) (fun x => W x x') Ψ (0, s) x₀ ∧
      I (1 - s) = N s * GodementJacquetIntegralRight μ (MonoidHom.id _) (fun x => W x x') (MatrixFourierTransform₂ μ Ψ) (0, 1 - s) x₀ := by
  have := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar (n := n) μ
  by_cases h0 : ∀ x x', W x x' = 0
  · refine ⟨fun _ => 1, fun _ => 1, 0, ⟨1, by simp, one_ne_zero⟩, ⟨1, by simp, one_ne_zero⟩, fun Ψ x₀ x' =>
      ⟨fun _ => 0, ⟨differentiable_const _, fun a b => ⟨0, fun s _ _ => by simp⟩⟩, fun s _ => ?_⟩⟩
    constructor
    · unfold GodementJacquetIntegralLeft GeneralLinearIntegral; simp [h0, ex0]
    · unfold GodementJacquetIntegralRight GeneralLinearIntegral; simp [h0, ex0]
  push Not at h0
  obtain ⟨x1, x1', hne⟩ := h0
  set z := x1⁻¹ * x1' with hz
  have hz0 : W 1 z ≠ 0 := by rw [hz, ← hW, mul_one]; exact hne
  set s₀ : ℂ := ((σ + 1 : ℝ) : ℂ) with hs₀
  have hs₀r : σ < s₀.re := by rw [hs₀, Complex.ofReal_re]; linarith
  obtain ⟨Ψ₀, hΨ₀⟩ := nz (ι := ι) (muM μ n n) (hh (mm z) s₀) I1 (hh_cont _ (hc z) s₀) (by rw [auxiliaryFunction_one, hm1]; exact hz0)
  set Lf : ℂ → ℂ := fun s => if h : ∃ L, P s L then h.choose else 0 with hLf
  set Lf' : ℂ → ℂ := fun s => if h : ∃ L, P' s L then h.choose else 0 with hLf'
  set β : ι → 𝓢(Mx n 𝕜, ℂ) := fun _ => Ψ₀ with hβ
  set D : ℂ → ℂ := fun s => Lf s * IntegralOffCoordinate (muM μ n n) i I1 (fB i (fun j => β j) kp s) with hD
  set N : ℂ → ℂ := fun s => c * exp (b * s) * Lf' s * IntegralOffCoordinate (muM μ n n) i I1 (fB i (fun j => MatrixFourierTransform₂ μ (β j)) kp' s) with hN
  have key : ∀ (Ψ : 𝓢(Mx n 𝕜, ℂ)) (x₀ x' : GL (Fin n) 𝕜), ∃ I : ℂ → ℂ, IsEntireBoundedInStrips I ∧ ∀ s : ℂ, σ < s.re →
      I s = D s * GodementJacquetIntegralLeft μ (MonoidHom.id _) (fun x => W x x') Ψ (0, s) x₀ ∧
      I (1 - s) = N s * GodementJacquetIntegralRight μ (MonoidHom.id _) (fun x => W x x') (MatrixFourierTransform₂ μ Ψ) (0, 1 - s) x₀ ∧ Lf s ≠ 0 ∧
      Integrable (ZIi (fun j => Function.update β i Ψ j) (mm (x₀⁻¹ * x')) s) (Measure.pi fun _ : ι => muM μ n n) ∧
      I s = Lf s * ArchimedeanZetaIntegral₃ μ (fun j => Function.update β i Ψ j) (mm (x₀⁻¹ * x')) s := by
    intro Ψ x₀ x'
    obtain ⟨I, hI, h⟩ := hpo (Function.update β i Ψ) (x₀⁻¹ * x')
    refine ⟨I, hI, fun s hs => ?_⟩
    obtain ⟨L, L', h1, h2, h3, h4, h6, h7⟩ := h s hs
    have eL : Lf s = L := by
      simp only [hLf]; rw [dif_pos ⟨L, h1⟩]; exact hP s _ _ (Exists.choose_spec ⟨L, h1⟩) h1
    have eL' : Lf' s = L' := by
      simp only [hLf']; rw [dif_pos ⟨L', h3⟩]; exact hP' s _ _ (Exists.choose_spec ⟨L', h3⟩) h3
    have z1 := zetaIntegral_factorisation μ i (fun j => Function.update β i Ψ j) kp (fun y => W y (x₀⁻¹ * x')) (mm (x₀⁻¹ * x')) (hm _) hk s
    have z2 := zetaIntegral_factorisation μ i (fun j => MatrixFourierTransform₂ μ (Function.update β i Ψ j)) kp' (fun y => W y⁻¹ (x₀⁻¹ * x')) (mm' (x₀⁻¹ * x')) (hm' _) hk' s
    rw [fB_congr_of_eq_off_index i (fun j => Function.update β i Ψ j) (fun j => β j) (fun j hj => by rw [Function.update_of_ne hj])] at z1
    rw [fB_congr_of_eq_off_index i (fun j => MatrixFourierTransform₂ μ (Function.update β i Ψ j)) (fun j => MatrixFourierTransform₂ μ (β j)) (fun j hj => by rw [Function.update_of_ne hj])] at z2
    simp only [Function.update_self] at z1 z2
    have w1 : (fun y => W y (x₀⁻¹ * x')) = fun y => (fun x => W x x') (x₀ * y) := by funext y; exact (hW x₀ y x').symm
    have w2 : (fun y : GL (Fin n) 𝕜 => W y⁻¹ (x₀⁻¹ * x')) = fun y => (fun x => W x x') (x₀ * y⁻¹) := by funext y; exact (hW x₀ y⁻¹ x').symm
    rw [w1, zl μ Ψ (fun x => W x x') s x₀] at z1
    rw [w2, zr μ (MatrixFourierTransform₂ μ Ψ) (fun x => W x x') s x₀] at z2
    refine ⟨?_, ?_, eL ▸ h2, h4, eL ▸ h6⟩
    · rw [h6, z1, hD]; simp only [eL]; ring
    · rw [h7, z2, hN]; simp only [eL']; ring
  obtain ⟨I₀, hI₀, hs⟩ := key Ψ₀ 1 z
  have e1 : (1 : GL (Fin n) 𝕜)⁻¹ * z = z := by simp
  have e2 : Function.update β i Ψ₀ = β := by rw [hβ]; exact Function.update_eq_self i _
  rw [e1, e2] at hs
  have hne0 : I₀ s₀ ≠ 0 := by
    obtain ⟨-, -, a3, a4, a5⟩ := hs s₀ hs₀r
    rw [a5]
    refine mul_ne_zero a3 ?_
    unfold ArchimedeanZetaIntegral₃
    have e3 : ZIi (fun j => β j) (mm z) s₀ = fun X => (∏ j, Ψ₀ (X j)) * hh (mm z) s₀ X := by funext X; exact ZIi_eq_prod_mul_hh _ _ _ _
    rw [e3] at a4 ⊢
    exact hΨ₀ a4
  refine ⟨D, N, σ, ⟨s₀, hs₀r, fun hd => hne0 ?_⟩, ?_, fun Ψ x₀ x' => ?_⟩
  · rw [(hs s₀ hs₀r).1, hd, zero_mul]
  · by_contra hcon
    push Not at hcon
    apply hne0
    have ha : AnalyticOnNhd ℂ I₀ Set.univ := hI₀.1.differentiableOn.analyticOnNhd isOpen_univ
    have hev : I₀ =ᶠ[𝓝 (((-σ : ℝ) : ℂ))] fun _ => 0 := by
      have ho : IsOpen {w : ℂ | w.re < 1 - σ} := isOpen_lt Complex.continuous_re continuous_const
      filter_upwards [ho.mem_nhds (show (((-σ : ℝ) : ℂ)).re < 1 - σ by rw [Complex.ofReal_re]; linarith)] with w hw
      have hw' : σ < (1 - w).re := by
        have : w.re < 1 - σ := hw
        simp; linarith
      have := (hs (1 - w) hw').2.1
      rw [hcon _ hw', zero_mul, sub_sub_cancel] at this
      exact this
    have := ha.eq_of_eventuallyEq analyticOnNhd_const hev
    rw [this]
  · obtain ⟨I, hI, h⟩ := key Ψ x₀ x'
    exact ⟨I, hI, fun s hs => ⟨(h s hs).1, (h s hs).2.1⟩⟩

end GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
