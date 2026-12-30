import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.ArchimedeanHeight
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.MaassMeanValue
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
set_option synthInstance.maxHeartbeats 200000
theorem entireWhittakerFamilyOfKirillov_holds : EntireWhittakerFamilyOfKirillov := by
  intro hK hC hJP hIP hCo hFl K _ _ m π e u l z lN hm hu hI hlN
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let ν : Measure (ArchimedeanGL₃ K (n + 1)) := Measure.haar
  obtain ⟨f, a, Fk, k, F₀, w, C₀, hf, ha, hkm, hkd, hkW, hF₀c, hwc, hw0, hfac, hwe⟩ :=
    rep (ν := ν) hK hC hCo π e u l z hu hI inferInstance
  obtain ⟨F, hF0, hFs, hFd, hFc, hFb⟩ := hFl K (n + 1) e l (u, z) f hf
  obtain ⟨B0, hB0⟩ := F0_bd hF₀c
  obtain ⟨Kb, hKb⟩ := exists_ht_kI_bound (K := K) (m := n + 1)
  obtain ⟨c1, hc1⟩ := hJP K (n + 1) lN hlN
  obtain ⟨c2, hc2⟩ := hIP K n lN hlN
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 hw0
  set x0 := (ArchimedeanAntidiagonal K (n + 1))⁻¹ * g0
  set W0 : Par K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ := fun μ g => C₀ * ∫ x, k g x * cF F₀ (F μ) x ∂ν with hW0
  have hbμ : ∀ μ, ∃ (C : ℝ) (r : ℕ), ∀ g, ‖F μ g‖ ≤ C * ht g ^ r := fun μ => by
    obtain ⟨C, r, h⟩ := hFb ‖μ‖; exact ⟨C, r, h μ le_rfl⟩
  have hol : ∀ g, Differentiable ℂ fun μ => W0 μ g := fun g =>
    (w_hol hkm hkd hFd (fun μ => (hFs μ).1) hFb hF₀c hB0 hKb g).const_mul C₀
  have Wc : ∀ μ, Cone (max c1 c2) μ → ∃ f', Sect e l μ f' ∧ W0 μ = Jac lN f' := fun μ hμ => by
    obtain ⟨C, r, h⟩ := hbμ μ
    obtain ⟨f', hf', e'⟩ := cone hkm hkd ha hkW hF₀c hB0 hKb
      (fun f' s => hc1 e l μ f' (cone_mono hμ (le_max_left _ _)) s)
      (fun f' s => hc2 e l μ f' (cone_mono hμ (le_max_right _ _)) s) (hFs μ) h
    exact ⟨fun x => C₀ * f' x, sect_smul hf' C₀, funext fun g => by rw [jac_smul, ← e']⟩
  have W0w : ∀ g, W0 (u, z) g = w g := fun g => by simp only [hW0, hF0]; exact (hwe g).symm
  refine ⟨fun μ g => W0 μ (g * x0), max c1 c2, fun g => hol _, fun μ => ⟨?_, ?_, ?_⟩, fun R => ?_, ?_, ?_, ?_,
    fun μ hμ => ?_⟩
  · obtain ⟨C, r, h⟩ := hbμ μ
    exact ((w_meas hkm (continuous_extendedFunction hF₀c hB0 hKb (hFs μ).1 h)).const_mul C₀).comp (continuous_mul_const x0).measurable
  · intro v hv g
    refine sub_eq_zero.1 (ext_cone (c := max c1 c2) (D := fun μ => W0 μ (v * g * x0) - cb false v * W0 μ (g * x0))
      ((hol _).sub ((hol _).const_mul _)) (fun μ hμ => ?_) μ)
    obtain ⟨f', s, e'⟩ := Wc μ hμ
    simp only [e', mul_assoc]
    exact sub_eq_zero.2 ((hc1 e l μ f' (cone_mono hμ (le_max_left _ _)) s).2.1 v hv (g * x0))
  · intro g
    refine sub_eq_zero.1 (ext_cone (c := max c1 c2) (D := fun μ => W0 μ (mI K (n + 1) * g * x0) - sgP e l * W0 μ (g * x0))
      ((hol _).sub ((hol _).const_mul _)) (fun μ hμ => ?_) μ)
    obtain ⟨f', s, e'⟩ := Wc μ hμ
    simp only [e', mul_assoc]
    exact sub_eq_zero.2 (jac_sign s (g * x0))
  · obtain ⟨C, N, h⟩ := w_bd hkd hFb hB0 hKb R
    refine ⟨‖C₀‖ * max C 0 * ht x0 ^ N, N, fun μ hμ g => ?_⟩
    calc ‖W0 μ (g * x0)‖ = ‖C₀‖ * ‖∫ x, k (g * x0) x * cF F₀ (F μ) x ∂ν‖ := norm_mul _ _
      _ ≤ ‖C₀‖ * (max C 0 * ht (g * x0) ^ N) := mul_le_mul_of_nonneg_left ((h μ hμ _).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (ht_pos _).le _))) (norm_nonneg _)
      _ ≤ ‖C₀‖ * (max C 0 * (ht g * ht x0) ^ N) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (ht_pos _).le (ht_mul _ _) _) (le_max_right _ _)) (norm_nonneg _)
      _ = _ := by rw [mul_pow]; ring
  · show Continuous fun g => W0 (u, z) (g * x0)
    simp only [W0w]
    exact hwc.comp (continuous_mul_const x0)
  · show W0 (u, z) (ArchimedeanAntidiagonal K (n + 1) * x0) ≠ 0
    rw [W0w, mul_inv_cancel_left]
    exact hg0
  · have : (fun g => W0 (u, z) (g * x0)) = S1.rtO x0 w := funext fun g => W0w _
    show Fac false π (fun g => W0 (u, z) (g * x0))
    rw [this]
    exact RankinSelbergArchimedeanGL2.fac_op hu hfac (S1.goodOp_rightTranslate x0)
  · obtain ⟨f', s, e'⟩ := Wc μ hμ
    exact ⟨fun g => 1 * f' (g * x0), section_rightTranslate s 1 x0, funext fun g => by
      show W0 μ (g * x0) = _
      rw [jacquetIntegral_const_mul_rightTranslate, one_mul, e']⟩
end ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
