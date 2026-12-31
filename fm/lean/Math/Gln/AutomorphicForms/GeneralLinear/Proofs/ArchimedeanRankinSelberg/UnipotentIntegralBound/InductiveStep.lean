import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.IwasawaTorusPart

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TelescopingExponentProduct₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : JacquetFunctionals.UnipotentCoordinatesSplitting → JacquetFunctionals.St_k1 → JacquetFunctionals.InducedSpaceStability → JacquetFunctionals.St_k2 → JacquetFunctionals.St_res → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → UnipotentIntegralTransformLowerRank → IwasawaTorusProductFormula → St_nest → UnipotentConvergenceRankStep := by
  intro hNd _ hk1d hk2 hres _ hgkt hhsu hnest 𝕜 _ _ _ μ hμ n L hl hp ⟨C₀, hC₀⟩
  have := hμ
  have u1 : ∀ m : ℕ, IsUnitaryGL (1 : GL (Fin m) 𝕜) := fun m => by simp [IsUnitaryGL]
  obtain ⟨C, hC1, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ B : ℝ, (∀ o, IsUnitaryGL o → ‖f o‖ ≤ B) →
      Integrable (fun x => f (wl n * nN x)) (Measure.pi fun _ => μ) ∧ ∫ x, ‖f (wl n * nN x)‖ ∂(Measure.pi fun _ => μ) ≤ C * B :=
    ⟨|C₀|, abs_nonneg _, fun f hf B hB => ⟨(hC₀ f hf B hB).1, (hC₀ f hf B hB).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) ((norm_nonneg _).trans (hB 1 (u1 n))))⟩⟩
  have hP : Integrable (PP (𝕜 := 𝕜) (n := n) L) (Measure.pi fun _ => μ) := hnest 𝕜 μ hμ n (cE 𝕜 n L) (cond L hl hp)
  have hP0 : ∀ x : Fin n → 𝕜, 0 ≤ PP L x := fun x => Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by positivity) _
  refine ⟨C * ∫ x, PP (𝕜 := 𝕜) (n := n) L x ∂(Measure.pi fun _ => μ), fun f hf B hB => ?_⟩
  obtain ⟨e, hmp, he⟩ := hNd 𝕜 μ n inferInstance
  have hfm : Measurable fun y => f (wl (n + 1) * nN y) :=
    (WhittakerCutoffContinuation.continuous_of_smoothAt_id hf.1).measurable.comp (((continuous_const.mul continuous_id).measurable).comp nN_meas)
  set g : (Fin n → 𝕜) × ({p : Fin n × Fin n // p.1 < p.2} → 𝕜) → ℝ≥0∞ := fun p => ‖f (up (Nat.le_succ n) (wl n * nN p.2) * sg (n + 1) * ur p.1)‖ₑ with hg
  have hge : ∀ y, g (e y) = ‖f (wl (n + 1) * nN y)‖ₑ := fun y => by rw [hg]; simp only; rw [← (he y).2.1]
  have hgm : Measurable g := by
    have : g = fun p => ‖f (wl (n + 1) * nN (e.symm p))‖ₑ := funext fun p => by rw [← hge, e.apply_symm_apply]
    rw [this]; exact (hfm.comp e.symm.measurable).enorm
  have hin : ∀ x, ∫⁻ z, g (x, z) ∂(Measure.pi fun _ => μ) ≤ ENNReal.ofReal (PP L x) * ENNReal.ofReal (C * B) := fun x => by
    obtain ⟨y, t, o, hy, ho, hd, -⟩ := (hk2 𝕜 (n + 1)).2.2 (sg (n + 1) * ur x) _ (WhittakerCutoffContinuation.Bn_bn_self _)
    have : ∀ z, g (x, z) = ‖f (up (Nat.le_succ n) (wl n * nN z) * (y * dg t * o))‖ₑ := fun z => by rw [hg]; simp only; rw [mul_assoc, hd]
    simp only [this]
    rw [hgkt 𝕜 μ hμ n L f hf y t o hy, prodE hhsu L x y t o hy ho hd]
    exact mul_le_mul_right (inner μ hk1d hk2 hres L C hC f hf B hB o ho) _
  have hle : ∫⁻ y, ‖f (wl (n + 1) * nN y)‖ₑ ∂(Measure.pi fun _ => μ) ≤ ENNReal.ofReal (C * (∫ x, PP (𝕜 := 𝕜) (n := n) L x ∂(Measure.pi fun _ => μ)) * B) := by
    simp only [← hge]
    rw [hmp.lintegral_comp_emb e.measurableEmbedding g, lintegral_prod g hgm.aemeasurable]
    refine (lintegral_mono hin).trans ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal hP (Eventually.of_forall hP0),
      ← ENNReal.ofReal_mul (integral_nonneg hP0)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hint : Integrable (fun y => f (wl (n + 1) * nN y)) (Measure.pi fun _ => μ) :=
    ⟨hfm.aestronglyMeasurable, lt_of_le_of_lt hle ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have h0 : 0 ≤ C * (∫ x, PP (𝕜 := 𝕜) (n := n) L x ∂(Measure.pi fun _ => μ)) * B :=
    mul_nonneg (mul_nonneg hC1 (integral_nonneg hP0)) ((norm_nonneg _).trans (hB 1 (u1 _)))
  rw [← ofReal_integral_norm_eq_lintegral_enorm hint] at hle
  exact (ENNReal.ofReal_le_ofReal_iff h0).1 hle

end GeneralLinearForms.Proofs₂.TelescopingExponentProduct₂
