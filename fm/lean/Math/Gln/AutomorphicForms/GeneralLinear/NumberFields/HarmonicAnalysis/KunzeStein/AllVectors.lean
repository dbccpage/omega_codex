import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.SelfAdjointOperatorNorm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.HolderConverse
open Filter MeasureTheory Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace GeneralLinearForms.KunzeStein
namespace AllVectorsIntegrability
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] {m : Measure Γ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : Γ →* H ≃ₗᵢ[ℂ] H} {F : Γ → ℂ} {A : H →L[ℂ] H}

def Rep (m : Measure Γ) (U : Γ →* H ≃ₗᵢ[ℂ] H) (F : Γ → ℂ) (A : H →L[ℂ] H) : Prop := ∀ η ξ, ⟪η, A ξ⟫_ℂ = ∫ s, F s * ⟪η, U s ξ⟫_ℂ ∂m

theorem ex (hU : ∀ ξ, Continuous fun s => U s ξ) (hF : Integrable F m) : ∃ A, Rep m U F A := by
  have hi : ∀ ξ, Integrable (fun s => F s • U s ξ) m := fun ξ =>
    (hF.norm.mul_const ‖ξ‖).mono' (hF.1.smul (hU ξ).aestronglyMeasurable) (.of_forall fun s => by simp [norm_smul])
  let L : H →ₗ[ℂ] H :=
    { toFun := fun ξ => ∫ s, F s • U s ξ ∂m
      map_add' := fun x y => by simp only [map_add, smul_add]; exact integral_add (hi x) (hi y)
      map_smul' := fun a x => by simp only [map_smul, smul_comm _ a, integral_smul, RingHom.id_apply] }
  refine ⟨L.mkContinuous (∫ s, ‖F s‖ ∂m) fun ξ => ?_, fun η ξ => ?_⟩
  · refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp [norm_smul, integral_mul_const]
  · change ⟪η, ∫ s, F s • U s ξ ∂m⟫_ℂ = _
    rw [← integral_inner (hi ξ)]
    simp only [inner_smul_right]

theorem adj [m.IsInvInvariant] (h : Rep m U F A) : Rep m U (fun s => conj (F s⁻¹)) (adjoint A) := fun η ξ => by
  rw [adjoint_inner_right, ← inner_conj_symm, h, ← integral_conj, ← integral_inv_eq_self]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have : ⟪U s⁻¹ η, ξ⟫_ℂ = ⟪η, U s ξ⟫_ℂ := by
    rw [← (U s).inner_map_map, map_inv]; simp
  simp only [map_mul, inner_conj_symm, this]

theorem pt (h : Rep m U F A) (η ξ : H) (x : Γ) : ‖⟪adjoint A η, U x ξ⟫_ℂ‖ₑ ≤ ∫⁻ s, ‖F s‖ₑ * ‖⟪η, U (s * x) ξ⟫_ℂ‖ₑ ∂m := by
  rw [adjoint_inner_left, h]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  simp only [enorm_mul, map_mul]
  rfl

theorem bound [m.IsInvInvariant] (hU : ∀ ξ, Continuous fun s => U s ξ) {r q : ℝ} (hq : 2 < q) {C : ℝ≥0∞} {c : ℝ≥0} (hc : 1 ≤ c) (hC : C ^ (1 / q) ≤ c)
    (H' : ∀ F c : Γ → ℝ≥0∞, Measurable F → Measurable c → ∫⁻ s, F s ^ r ∂m ≤ 1 → ∫⁻ x, (∫⁻ s, F s * c (s * x) ∂m) ^ q ∂m ≤ C * ∫⁻ x, c x ^ q ∂m)
    (hS : Dense (Submodule.span ℂ {ξ | ∀ q > (2 : ℝ), MemLp (fun s => ⟪ξ, U s ξ⟫_ℂ) (.ofReal q) m} : Set H))
    (h : Rep m U F A) (hF : Measurable F) (h1 : ∫⁻ s, ‖F s‖ₑ ^ r ∂m ≤ 1) (h2 : ∀ t > (0 : ℝ), ∫⁻ s, ‖F s‖ₑ ^ t ∂m < ∞) (ξ : H) : ‖A ξ‖ ≤ c * ‖ξ‖ := by
  have hq0 : 0 < q := by linarith
  have hq' : (0 : ℝ) ≤ 1 / q := by positivity
  have hcj := (Real.HolderConjugate.conjExponent (p := q) (by linarith)).symm
  refine gauge A hc hS (fun ξ hξ => ?_) ξ
  have hm : ∀ η, Measurable fun s => ‖⟪η, U s ξ⟫_ℂ‖ₑ := fun η => (continuous_const.inner (hU ξ)).measurable.enorm
  have step : ∀ (F : Γ → ℂ) (A : H →L[ℂ] H), Rep m U F A → Measurable F → ∫⁻ s, ‖F s‖ₑ ^ r ∂m ≤ 1 → ∀ η,
      (∫⁻ x, ‖⟪adjoint A η, U x ξ⟫_ℂ‖ₑ ^ q ∂m) ^ (1 / q) ≤ c * (∫⁻ x, ‖⟪η, U x ξ⟫_ℂ‖ₑ ^ q ∂m) ^ (1 / q) := fun F A h hF h1 η => by
    refine le_trans ?_ (mul_le_mul' hC le_rfl)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq']
    exact ENNReal.rpow_le_rpow ((lintegral_mono fun x => ENNReal.rpow_le_rpow (pt h η ξ x) hq0.le).trans (H' _ _ hF.enorm (hm η) h1)) hq'
  refine ⟨fun η => (∫⁻ x, ‖⟪η, U x ξ⟫_ℂ‖ₑ ^ q ∂m) ^ (1 / q), (∫⁻ s, ‖F s‖ₑ ^ q.conjExponent ∂m) ^ (1 / q.conjExponent),
    ENNReal.rpow_lt_top_of_nonneg hcj.one_div_nonneg (h2 _ hcj.pos).ne, ?_, fun η => ?_, step F A h hF h1, fun η => ?_⟩
  · have := hξ q hq
    rwa [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top (hξ q hq).aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at this
  · have := step _ _ (adj h) (Complex.continuous_conj.measurable.comp (hF.comp measurable_inv)) (by
      simp only [← ofReal_norm, Complex.norm_conj] at h1 ⊢
      rwa [lintegral_inv_eq_self (fun s => ENNReal.ofReal ‖F s‖ ^ r)]) η
    rwa [adjoint_adjoint] at this
  · have := pt h η ξ 1
    simp only [map_one, mul_one, LinearIsometryEquiv.coe_one, id] at this
    exact this.trans (ENNReal.lintegral_mul_le_Lp_mul_Lq m hcj hF.enorm.aemeasurable (hm η).aemeasurable)
end AllVectorsIntegrability

theorem all (h : ConvolutionBoundAnyGroup) : St_allA := by
  intro Γ _ _ _ _ _ _ _ _ m _ _ hk H _ _ _ U hU hS ξ η p hp
  have hcj := (Real.HolderConjugate.conjExponent (p := p) (by linarith)).symm
  have hp0 := hcj.symm.pos
  obtain ⟨q, hq, C, hC, H'⟩ := h Γ m hk _ hcj.lt (by rw [Real.conjExponent, div_lt_iff₀ (by linarith)]; linarith)
  have hC' : C ^ (1 / q) ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by have : 0 < q := by linarith
                                                                   positivity) hC.ne).ne
  obtain ⟨c, hc1, hc⟩ : ∃ c : ℝ≥0, 1 ≤ c ∧ C ^ (1 / q) ≤ c :=
    ⟨(C ^ (1 / q)).toNNReal + 1, le_add_self, by rw [ENNReal.coe_add, ENNReal.coe_toNNReal hC']; exact le_self_add⟩
  have hu : Continuous fun s => ⟪η, U s ξ⟫_ℂ := continuous_const.inner (hU ξ)
  have hub : ∀ s, ‖⟪η, U s ξ⟫_ℂ‖ ≤ ‖η‖ * ‖ξ‖ := fun s => (norm_inner_le_norm _ _).trans_eq (by simp)
  generalize hue : (fun s => ⟪η, U s ξ⟫_ℂ) = u at hu
  have hue' : ∀ s, ⟪η, U s ξ⟫_ℂ = u s := congrFun hue
  simp only [hue'] at hub
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hu.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_top_of_le_ne_top (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top).ne
    (Dual.strong (C := .ofReal (‖η‖ * (c * ‖ξ‖))) hcj hu.measurable.enorm ?_))
  rintro G hG ⟨B, hB, hGB⟩ ⟨S, hSm, hS', hz⟩ h1
  have hGt : ∀ s, G s ≠ ∞ := fun s => ((hGB s).trans_lt hB).ne
  let F : Γ → ℂ := fun s => (G s).toReal * ((‖u s‖ : ℂ) / u s)
  have hum := hu.measurable
  have hF : Measurable F := by unfold F; fun_prop
  have hFG : ∀ s, ‖F s‖ₑ ≤ G s := fun s => by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    simp only [F, norm_mul, norm_div, Complex.norm_real, norm_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (div_self_le_one _)
  have h2 : ∀ t > (0 : ℝ), ∫⁻ s, ‖F s‖ₑ ^ t ∂m < ∞ := fun t ht =>
    Dual.fin ht hB (fun s => (hFG s).trans (hGB s)) hSm hS' fun s hs => le_zero_iff.1 ((hFG s).trans_eq (hz s hs))
  have hFi : Integrable F m := ⟨hF.aestronglyMeasurable, by simpa [HasFiniteIntegral] using h2 1 one_pos⟩
  obtain ⟨A, hA⟩ := AllVectorsIntegrability.ex hU hFi
  have hb := AllVectorsIntegrability.bound hU hq hc1 hc H' hS hA hF ((lintegral_mono fun s => ENNReal.rpow_le_rpow (hFG s) hcj.nonneg).trans h1) h2 ξ
  have e : ∀ s, F s * u s = (((G s).toReal * ‖u s‖ : ℝ) : ℂ) := fun s => by
    rcases eq_or_ne (u s) 0 with h0 | h0
    · simp [h0]
    · simp only [F]; push_cast; field_simp
  have hi : Integrable (fun s => (G s).toReal * ‖u s‖) m := by
    have := (hFi.mul_bdd hu.aestronglyMeasurable (.of_forall hub)).norm
    refine this.congr (.of_forall fun s => ?_)
    simp only [e, Complex.norm_real]
    exact Real.norm_of_nonneg (by positivity)
  calc _ = ∫⁻ s, ENNReal.ofReal ((G s).toReal * ‖u s‖) ∂m := lintegral_congr fun s => by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hGt s), ofReal_norm]
    _ = .ofReal (∫ s, (G s).toReal * ‖u s‖ ∂m) := (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun s => by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have h3 := hA η ξ
        simp only [hue', e] at h3
        rw [integral_complex_ofReal] at h3
        refine (le_abs_self _).trans ?_
        rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h3]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
end GeneralLinearForms.KunzeStein
