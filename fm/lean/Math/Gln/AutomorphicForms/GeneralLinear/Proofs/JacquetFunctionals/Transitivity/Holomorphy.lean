import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Transitivity.ShiftedExponents
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.IntertwiningConstant.Cancellation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant (norm_addChar_apply continuous_addChar_rclike addChar_map_add₂)

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem continuous_superdiagonalSum_unipotentColumn : Continuous (fun x : Fin m → 𝕜 => sup 0 (uc x)) := by
  unfold sup
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  split_ifs
  · simp only [CellParametrisation.columnUnipotent_val_eq_one_add_lastColumnMatrix, Matrix.add_apply, CellParametrisation.LastColumnMatrix₂, Matrix.of_apply]
    refine continuous_const.add ?_
    split_ifs
    · induction a using Fin.lastCases with
      | last => simpa using continuous_const
      | cast i => simpa using continuous_apply i
    · exact continuous_const
  · exact continuous_const

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem est (rs : LastColumnRestrictionBounds) (k2 : St_k2) (lst : ExponentListShiftRules) (μ : Measure 𝕜) (c : 𝕜) (hm : IsLam (n := m) μ c (lam μ c)) (x₁ : CharacterEntry) (X : List CharacterEntry)
    (Fs : ℂ → GL (Fin (m + 1)) 𝕜 → ℂ) (hHS : HS Fs) (hmem : ∀ s, Fs s ∈ NormalisedPrincipalSeries (x₁ :: auxiliaryItem₄ (n := m) X (s • vt m))) (s₀ : ℂ) (ϱ : ℝ) :
    ∃ K : ℝ, ∀ s ∈ Metric.ball s₀ 1, ∀ x : Fin m → 𝕜, ‖x‖ ≤ ϱ → ‖lam μ c (auxiliaryItem₄ X (s • vt m)) (lastColumnRestriction (Fs s) x)‖ ≤ K ∧
      ∀ x', ‖x'‖ ≤ ϱ → ‖lam μ c (auxiliaryItem₄ X (s • vt m)) (lastColumnRestriction (Fs s) x) - lam μ c (auxiliaryItem₄ X (s • vt m)) (lastColumnRestriction (Fs s) x')‖ ≤ K * ‖x - x'‖ := by
  obtain ⟨N, C, hcts⟩ := hm.cts X ((‖s₀‖ + 1) * ‖vt m‖)
  obtain ⟨C', hr⟩ := (rs 𝕜 m x₁ X).2.2 ((‖s₀‖ + 1) * ‖vv (m + 1)‖) ϱ N
  obtain ⟨B, hB⟩ := exists_PBk_on_ball k2 Fs hHS.1 (N + 1) s₀
  refine ⟨C * (C' * B), fun s hs x hx => ?_⟩
  have hsn : ‖s‖ ≤ ‖s₀‖ + 1 := by
    have := mem_ball_iff_norm.1 hs
    have h2 := norm_sub_norm_le s s₀
    linarith
  have z1 : ‖s • vt m‖ ≤ (‖s₀‖ + 1) * ‖vt m‖ := by rw [norm_smul]; exact mul_le_mul_of_nonneg_right hsn (norm_nonneg _)
  have z2 : ‖s • vv (m + 1)‖ ≤ (‖s₀‖ + 1) * ‖vv (m + 1)‖ := by rw [norm_smul]; exact mul_le_mul_of_nonneg_right hsn (norm_nonneg _)
  have hNr := near_shiftExponents_of_norm_le lst (x₁ :: X) (s • vv (m + 1)) _ z2
  rw [shl_cons_eq] at hNr
  obtain ⟨p1, p2⟩ := hr _ hNr (Fs s) (hmem s) B (hB s hs) x hx
  have mem := (rs 𝕜 m x₁ (auxiliaryItem₄ X (s • vt m))).1 (Fs s) (hmem s)
  refine ⟨hcts _ z1 _ (mem x) _ p1, fun x' hx' => ?_⟩
  rw [← map_sub]
  have := hcts _ z1 _ (sub_mem_inducedSpace _ _ _ (mem x) (mem x')) _ (p2 x' hx')
  calc _ ≤ _ := this
    _ = _ := by ring

theorem lam_cont (rs : LastColumnRestrictionBounds) (k2 : St_k2) (lst : ExponentListShiftRules) (μ : Measure 𝕜) (c : 𝕜) (hm : IsLam (n := m) μ c (lam μ c)) (x₁ : CharacterEntry) (X : List CharacterEntry)
    (Fs : ℂ → GL (Fin (m + 1)) 𝕜 → ℂ) (hHS : HS Fs) (hmem : ∀ s, Fs s ∈ NormalisedPrincipalSeries (x₁ :: auxiliaryItem₄ (n := m) X (s • vt m))) (s : ℂ) :
    Continuous fun x : Fin m → 𝕜 => lam μ c (auxiliaryItem₄ X (s • vt m)) (lastColumnRestriction (Fs s) x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨K, hK⟩ := est rs k2 lst μ c hm x₁ X Fs hHS hmem s (‖x₀‖ + 1)
  refine continuousAt_of_locally_lipschitz one_pos K fun y hy => ?_
  rw [dist_eq_norm, dist_eq_norm]
  rw [dist_eq_norm] at hy
  refine (hK s (Metric.mem_ball_self one_pos) y ?_).2 x₀ (by linarith [norm_nonneg x₀])
  have := norm_sub_norm_le y x₀
  linarith

theorem jacquet_integral_holomorphic (hint : St_hint) (rs : LastColumnRestrictionBounds) (k2 : St_k2) (lst : ExponentListShiftRules) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (c : 𝕜)
    (hm : IsLam (n := m) μ c (lam μ c)) (x₁ : CharacterEntry) (X : List CharacterEntry) (S : Set (Fin m → 𝕜)) (hS : IsCompact S)
    (Fs : ℂ → GL (Fin (m + 1)) 𝕜 → ℂ) (hHS : HS Fs) (hmem : ∀ s, Fs s ∈ NormalisedPrincipalSeries (x₁ :: auxiliaryItem₄ (n := m) X (s • vt m))) (hcar : ∀ s, IsSupportedInCellOver S (Fs s)) :
    Differentiable ℂ fun s => ∫ x, lam μ c (auxiliaryItem₄ X (s • vt m)) (lastColumnRestriction (Fs s) x) * ek (-(c * sup 0 (uc x))) ∂(Measure.pi fun _ => μ) := by
  intro s₀
  obtain ⟨ϱ, hϱ⟩ := hS.isBounded.exists_norm_le
  obtain ⟨K, hK⟩ := est rs k2 lst μ c hm x₁ X Fs hHS hmem s₀ ϱ
  refine hint _ (Measure.pi fun _ => μ) (fun x s => lam μ c (auxiliaryItem₄ X (s • vt m)) (lastColumnRestriction (Fs s) x) * ek (-(c * sup 0 (uc x))))
    (S.indicator fun _ => K) s₀ 1 one_pos ?_ ?_ ?_ ?_
  · rw [integrable_indicator_iff hS.measurableSet]
    exact integrableOn_const (hS.measure_lt_top.ne)
  · intro s _
    exact ((lam_cont rs k2 lst μ c hm x₁ X Fs hHS hmem s).mul
      (continuous_addChar_rclike.comp (continuous_const.mul continuous_superdiagonalSum_unipotentColumn).neg)).aestronglyMeasurable
  · intro x
    refine (Differentiable.mul_const ?_ _).differentiableOn
    exact hm.hol X (vt m) (fun s => lastColumnRestriction (Fs s) x) ((rs 𝕜 m x₁ X).2.1 Fs x hHS).1
      fun s => (rs 𝕜 m x₁ (auxiliaryItem₄ X (s • vt m))).1 (Fs s) (hmem s) x
  · intro x s hs
    rw [norm_mul, norm_addChar_apply, mul_one]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact (hK s hs x (hϱ x hx)).1
    · rw [Set.indicator_of_notMem hx, rsp_eq_zero_of_notMem S _ (hcar s) x hx, map_zero, norm_zero]

end GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
