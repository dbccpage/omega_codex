import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Level.KernelAdditiveCharacter

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelKernel₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.InvariantMeasureUnfolding (uni_map)
open GeneralLinearForms.Proofs₂.WhittakerSuperdiagonal (sup_map)
open GeneralLinearForms.Proofs₂.MatrixChangeOfRing (map_up)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem measurableEmbedding_components (A : UniformInfinitePlaces k 𝕜 Unit) : MeasurableEmbedding ((GLSinglePlaceMulEquiv (n := n) A).symm : GL (Fin n) 𝕜 → GL (Fin n) (EE k)) :=
  (Homeomorph.mk (GLSinglePlaceMulEquiv A).symm.toEquiv (cont_Phs A) (continuous_place_equiv A)).measurableEmbedding

theorem unipotent_place_equiv (A : UniformInfinitePlaces k 𝕜 Unit) {u : GL (Fin n) (EE k)} (h : Uni u) : Uni (GLSinglePlaceMulEquiv A u) := uni_map (ee A).toRingHom h
theorem unipotent_place_equiv_symm (A : UniformInfinitePlaces k 𝕜 Unit) {u : GL (Fin n) 𝕜} (h : Uni u) : Uni ((GLSinglePlaceMulEquiv A).symm u) := uni_map (ee A).symm.toRingHom h
theorem supP (A : UniformInfinitePlaces k 𝕜 Unit) (u : GL (Fin n) (EE k)) : sup 0 (GLSinglePlaceMulEquiv A u) = ee A (sup 0 u) := sup_map (ee A).toRingHom 0 u
theorem upP (A : UniformInfinitePlaces k 𝕜 Unit) (h : GL (Fin n) (EE k)) : GLSinglePlaceMulEquiv A (up n.le_succ h) = up n.le_succ (GLSinglePlaceMulEquiv A h) :=
  map_up (ee A).toRingHom n.le_succ h
theorem size_pos_GL (x : GL (Fin n) 𝕜) : 0 < bn x := by unfold bn; positivity
theorem enorm_ofReal_of_nonneg₂ {t : ℝ} (ht : 0 ≤ t) : ‖((t : ℝ) : ℂ)‖ₑ = ENNReal.ofReal t := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ht]

theorem main : EisensteinSums.St_kern → ArchimedeanWhittakerIntegrals.St_hg → EisensteinSums.ArchimedeanHaarUnimodular → CutoffKernelAtOnePlace := by
  intro hk hg _ 𝕜 _ _ _ μ hμ ⟨k, _, _, ⟨A⟩⟩ m c r ε hc hε
  obtain ⟨ν', hH, -, -, hI⟩ := hg 𝕜 μ hμ (m + 1)
  have := hH
  obtain ⟨δ, hδ, hsm⟩ := small (n := m + 1) A ε hε
  obtain ⟨δ', hδ', hsm'⟩ := small (n := m) A ε hε
  obtain ⟨K, hK, hKb⟩ := exists_size_le_mul_norm (n := m) A
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ν'.map (GLSinglePlaceMulEquiv (n := m + 1) A).symm := ⟨_, rfl⟩
  have : ν.IsHaarMeasure := by
    rw [hν]; exact MulEquiv.isHaarMeasure_map ν' (GLSinglePlaceMulEquiv A).symm (cont_Phs A) (continuous_place_equiv A)
  obtain ⟨β, κ, a, hβm, hβ0, hβs, hβ1, hκm, hκd, hac, ha1, hau, has, hW⟩ :=
    hk k m (c : k) r (min δ δ') ν (by exact_mod_cast hc) (lt_min hδ hδ')
  have hb : ∀ x, bn x ≤ K * nm ((GLSinglePlaceMulEquiv (n := m + 1) A).symm x) := fun x => by
    have := hKb ((GLSinglePlaceMulEquiv A).symm x); rwa [MulEquiv.apply_symm_apply] at this
  refine ⟨fun x => β ((GLSinglePlaceMulEquiv A).symm x), fun x => κ ((GLSinglePlaceMulEquiv A).symm x), fun h => a ((GLSinglePlaceMulEquiv A).symm h),
    hβm.comp (cont_Phs A).measurable, fun x => hβ0 _, ?_, ?_, ?_, hκm.comp (cont_Phs A).measurable, ?_,
    hac.comp (cont_Phs A), ?_, ?_, ?_, ?_⟩
  · intro x hx i j
    have := hsm _ ((hβs _ hx).trans (min_le_left _ _)) i j
    rwa [MulEquiv.apply_symm_apply] at this
  · rw [(hI _).1]
    have h1 : Integrable β ν := by
      by_contra h; rw [integral_undef h] at hβ1; exact zero_ne_one hβ1
    rw [hν] at h1
    exact ((measurableEmbedding_components A).integrable_map_iff.1 h1).ofReal
  · rw [(hI _).2]
    have e : ∫ x, β ((GLSinglePlaceMulEquiv A).symm x) ∂ν' = 1 := by rw [← (measurableEmbedding_components A).integral_map, ← hν, hβ1]
    have e2 := integral_ofReal (𝕜 := ℂ) (μ := ν') (f := fun x => β ((GLSinglePlaceMulEquiv A).symm x))
    rw [e] at e2
    simpa using e2
  · rw [(hI _).1]
    refine ⟨((hκm.comp (cont_Phs A).measurable).mul
      (Complex.continuous_ofReal.comp (GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.continuous_groupNorm₂.pow r)).measurable).aestronglyMeasurable, ?_⟩
    obtain ⟨C0, hC0⟩ := hκd 0
    have t : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ∞ := by
      refine lt_of_le_of_lt (le_of_eq ?_) ((hC0 1 (by simp)).trans_lt ENNReal.ofReal_lt_top)
      exact lintegral_congr fun x => by simp
    rw [hν, (measurableEmbedding_components A).lintegral_map] at t
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
      ((lintegral_const_mul' (ENNReal.ofReal (K ^ r)) _ ENNReal.ofReal_ne_top).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top t))
    show ‖κ ((GLSinglePlaceMulEquiv A).symm x) * ((bn x ^ r : ℝ) : ℂ)‖ₑ ≤ _
    rw [enorm_mul, enorm_ofReal_of_nonneg₂ (pow_nonneg (size_pos_GL x).le r), mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_mul (pow_nonneg hK r), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (size_pos_GL x).le (hb x) r)
  · show a ((GLSinglePlaceMulEquiv A).symm 1) = 1
    rw [map_one]; exact ha1
  · intro u h hu
    show a ((GLSinglePlaceMulEquiv A).symm (u * h)) = _
    rw [map_mul, hau _ _ (unipotent_place_equiv_symm A hu), psi_e A, ← supP, MulEquiv.apply_symm_apply]
  · intro h hh
    obtain ⟨u, σ, t, hu, hσ, he, ht, hat⟩ := has _ hh
    refine ⟨GLSinglePlaceMulEquiv A u, GLSinglePlaceMulEquiv A σ, t, unipotent_place_equiv A hu, hsm' σ (hσ.trans (min_le_right _ _)), ?_, ht, ?_⟩
    · rw [← map_mul, ← he, MulEquiv.apply_symm_apply]
    · show a ((GLSinglePlaceMulEquiv A).symm (GLSinglePlaceMulEquiv A σ)) = t
      rw [MulEquiv.symm_apply_apply]; exact hat
  · intro W C hWc hWb hWu h
    have hC : 0 ≤ C := by
      by_contra hn
      have h1 := (norm_nonneg _).trans (hWb 1)
      have h2 := mul_neg_of_neg_of_pos (not_le.1 hn) (pow_pos (size_pos_GL (1 : GL (Fin (m + 1)) 𝕜)) r)
      linarith
    have key := hW (fun y => W (GLSinglePlaceMulEquiv A y)) (C * K ^ r) (hWc.comp (continuous_place_equiv A)) (fun y => ?_) (fun u x hu => ?_)
      ((GLSinglePlaceMulEquiv A).symm h)
    · rw [(hI _).2, (hI _).2]
      rw [hν, (measurableEmbedding_components A).integral_map, (measurableEmbedding_components A).integral_map] at key
      simpa only [map_mul, upP, MulEquiv.apply_symm_apply] using key
    · refine (hWb _).trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos_GL _).le (hKb y) r) hC
    · show W (GLSinglePlaceMulEquiv A (u * x)) = _
      rw [map_mul, hWu _ _ (unipotent_place_equiv A hu), psi_e A, supP]

end GeneralLinearForms.Proofs₂.LevelKernel₂
