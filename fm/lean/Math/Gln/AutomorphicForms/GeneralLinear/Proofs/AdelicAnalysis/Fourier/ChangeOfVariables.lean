import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open MeasureTheory Measure Complex FourierTransform Real
open scoped ContDiff SchwartzMap RealInnerProductSpace

namespace GeneralLinearForms.Proofs₂.ArchimedeanFourierTransform₃

theorem cov {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [μ.IsAddHaarMeasure] (ν : Measure Y) [ν.IsAddHaarMeasure] (L : Y ≃L[ℝ] X) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (G : X → V),
      ∫ y, G (L y) ∂ν = c • ∫ x, G x ∂μ := by
  have : (ν.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map ν
  have : SecondCountableTopology X := (toEuclidean (E := X)).toHomeomorph.secondCountableTopology
  refine ⟨(addHaarScalarFactor (ν.map L) μ : ℝ), ?_, ?_⟩
  · exact_mod_cast addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  · intro V _ _ G
    have h := isAddLeftInvariant_eq_smul (ν.map L) μ
    have e : ∫ y, G (L y) ∂ν = ∫ x, G x ∂(ν.map L) :=
      (integral_map_equiv L.toHomeomorph.toMeasurableEquiv G).symm
    rw [e]
    conv_lhs => rw [h]
    rw [integral_smul_nnreal_measure]; rfl

theorem gen {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure W) [μ.IsAddHaarMeasure] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hB : ∀ u, (∀ x, B x u = 0) → u = 0) :
    ∃ c : ℝ, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (v : W → V), ContDiff ℝ ∞ v →
      HasCompactSupport v → ∀ v' : W → V, (∀ u, v' u = ∫ x, cexp (↑(-2 * π * B x u) * I) • v x ∂μ) →
      Continuous v' ∧ (∀ N : ℕ, ∃ C, ∀ u, ‖v' u‖ * (1 + ‖u‖) ^ N ≤ C) ∧
      ∀ x, v x = c • ∫ u, cexp (↑(2 * π * B x u) * I) • v' u ∂μ := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
  let T : E ≃L[ℝ] W := toEuclidean.symm
  have key : ∀ u, ∃ s : E, ∀ a : E, ⟪a, s⟫ = B (T a) u := fun u => by
    let l : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((B.flip u).comp T.toLinearEquiv.toLinearMap)
    refine ⟨(InnerProductSpace.toDual ℝ E).symm l, fun a => ?_⟩
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; rfl
  choose S hS using key
  let S1 : W →ₗ[ℝ] E :=
    { toFun := S
      map_add' := fun u u' => ext_inner_left ℝ fun a => by rw [inner_add_right, hS, hS, hS, map_add]
      map_smul' := fun r u => ext_inner_left ℝ fun a => by
        rw [RingHom.id_apply, inner_smul_right, hS, hS, map_smul]; rfl }
  have inj : Function.Injective S1 := (injective_iff_map_eq_zero S1).2 fun u hu => hB u fun x => by
    have := hS u (T.symm x)
    rw [T.apply_symm_apply] at this
    rw [← this]
    show ⟪_, S1 u⟫ = 0
    rw [hu, inner_zero_right]
  let SL : W ≃L[ℝ] E := (LinearMap.linearEquivOfInjective S1 inj (by simp [E])).toContinuousLinearEquiv
  have hSL : ∀ u, SL u = S u := fun u => rfl
  obtain ⟨c1, h1, H1⟩ := cov μ (volume : Measure E) T
  obtain ⟨c2, h2, H2⟩ := cov (volume : Measure E) μ SL
  refine ⟨c1 * c2⁻¹, ?_⟩
  intro V _ _ _ v hv hc v' hv'
  let f : 𝓢(E, V) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ T (hc.toSchwartzMap hv)
  let g : 𝓢(W, V) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ SL (𝓕 f)
  have hf : ∀ a, f a = v (T a) := fun a => rfl
  have e1 : ∀ u, v' u = c1⁻¹ • g u := fun u => by
    have h0 : g u = 𝓕 (f : E → V) (S u) := rfl
    have h3 := H1 V (fun x => cexp (↑(-2 * π * B x u) * I) • v x)
    rw [h0, Real.fourier_eq', hv' u]
    simp only [hS, hf]
    rw [h3, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
  have e2 : v' = fun u => c1⁻¹ • g u := funext e1
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; exact g.continuous.const_smul _
  · intro N
    refine ⟨c1⁻¹ * (2 ^ N * (Finset.Iic ((N, 0) : ℕ × ℕ)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) g), fun u => ?_⟩
    have h4 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl g u
    rw [norm_iteratedFDeriv_zero] at h4
    rw [e1, norm_smul, Real.norm_of_nonneg (inv_pos.2 h1).le, mul_assoc, mul_comm ‖g u‖]
    exact mul_le_mul_of_nonneg_left h4 (inv_pos.2 h1).le
  · intro x
    have h5 := H2 V (fun b => cexp (↑(2 * π * ⟪b, T.symm x⟫) * I) • c1⁻¹ • 𝓕 (f : E → V) b)
    have h6 : ∀ u, ⟪SL u, T.symm x⟫ = B x u := fun u => by
      rw [real_inner_comm, hSL, hS, T.apply_symm_apply]
    simp only [h6] at h5
    have h7 : ∀ u, c1⁻¹ • 𝓕 (f : E → V) (SL u) = v' u := fun u => (e1 u).symm
    simp only [h7] at h5
    have h8 : 𝓕⁻ (𝓕 (f : E → V)) = f := f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable
    have h9 := congrFun h8 (T.symm x)
    rw [Real.fourierInv_eq', hf, T.apply_symm_apply] at h9
    rw [h5]
    simp only [smul_comm _ c1⁻¹]
    rw [integral_smul, h9, smul_smul, smul_smul]
    have : c1 * c2⁻¹ * c2 * c1⁻¹ = 1 := by field_simp
    rw [this, one_smul]

end GeneralLinearForms.Proofs₂.ArchimedeanFourierTransform₃
