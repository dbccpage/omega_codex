import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.BumpNonvanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.LongWeylElement

open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupNorm_ge_one Bn_bn_self groupNorm_continuous groupIntegrable_mono)

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem conv (hg : ArchimedeanWhittakerIntegrals.St_hg) (hk : ArchimedeanParameters.CutoffKernelAtOnePlace) (hM : ArchimedeanParameters.InverseTransposeBlockMatrixIdentity) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure)
    (har : ∃ (k : Type) (_ : Field k) (_ : NumberField k), Nonempty (ArchimedeanParameters.UniformInfinitePlaces k 𝕜 Unit)) (m : ℕ) (hm : 1 ≤ m)
    (W : GL (Fin (m + 1)) 𝕜 → ℂ) (hc : Continuous W) (C0 : ℝ) (r0 : ℕ)
    (hb : ∀ (g : GL (Fin (m + 1)) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → ‖W g‖ ≤ C0 * C ^ r0)
    (ht : ∀ u x, Uni u → W (u * x) = ek (sup 0 u) * W x) (hne : W (wl (m + 1)) ≠ 0) (r : ℕ) (ε0 : ℝ) (hε0 : 0 < ε0) :
    ∃ (κ : GL (Fin (m + 1)) 𝕜 → ℂ) (a : GL (Fin m) 𝕜 → ℂ) (c0 : ℂ), Measurable κ ∧ IGc μ (fun x => κ x * (ArchimedeanParameters.bn x ^ r : ℝ)) ∧ c0 ≠ 0 ∧
      Continuous a ∧ a 1 = 1 ∧ (∀ u h, Uni u → a (u * h) = ek ((((-1 : ℤ) : ℤ) : 𝕜) * sup 0 u) * a h) ∧
      (∀ h, a h ≠ 0 → ∃ u σ, ∃ t : ℝ, Uni u ∧ (∀ i j, ‖(σ.val - 1) i j‖ ≤ ε0) ∧ h = u * σ ∧ 0 ≤ t ∧ a σ = t) ∧
      ∀ (x : GL (Fin 1) 𝕜) (Y : Fin 1 → Fin (m + 1 - 1 - 1) → 𝕜), cvK μ W κ (sg (m + 1) * hY x Y) = a (ArchimedeanParameters.lw x Y) * c0 := by
  have hwl := GeneralLinearForms.Proofs₂.LongWeylElement.main GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main 𝕜 (m + 1)
  set w : GL (Fin (m + 1)) 𝕜 := wl (m + 1) with hw
  have ww : w * w = 1 := longWeylElement_mul_self
  set V : GL (Fin (m + 1)) 𝕜 → ℂ := fun h => W (w * transposeInverse₃ h) with hV
  have Vc : Continuous V := hc.comp (continuous_const.mul continuous_transposeInv₂)
  have t1 : transposeInverse₃ (1 : GL (Fin (m + 1)) 𝕜) = 1 := (tE (𝕜 := 𝕜) (n := m + 1)).map_one
  have V1 : V 1 ≠ 0 := by simp only [hV, t1, mul_one]; exact hne
  obtain ⟨ε1, hε1, hn1⟩ := exists_norm_sub_apply_one_le_of_continuous V Vc (‖V 1‖ / 2) (by have := norm_pos_iff.2 V1; positivity)
  obtain ⟨M, hM0, hMb⟩ := bn_mul_left_le_const_mul w
  have Vb : ∀ x, ‖V x‖ ≤ (|C0| * M ^ r0) * ArchimedeanParameters.bn x ^ (max r r0) := fun x => by
    have h1 := hb (w * transposeInverse₃ x) _ (groupNorm_ge_one _) (Bn_bn_self _)
    have h2 := hMb (transposeInverse₃ x)
    rw [groupNorm_transposeInv] at h2
    have h3 := groupNorm_ge_one x
    have h4 := groupNorm_ge_one (w * transposeInverse₃ x)
    calc ‖V x‖ ≤ C0 * ArchimedeanParameters.bn (w * transposeInverse₃ x) ^ r0 := h1
      _ ≤ |C0| * ArchimedeanParameters.bn (w * transposeInverse₃ x) ^ r0 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C0| * (M * ArchimedeanParameters.bn x) ^ r0 := by gcongr
      _ = (|C0| * M ^ r0) * ArchimedeanParameters.bn x ^ r0 := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have Vt : ∀ u x, Uni u → V (u * x) = ek ((((-1 : ℤ) : ℤ) : 𝕜) * sup 0 u) * V x := fun u x hu => by
    obtain ⟨u1, u2⟩ := hwl.2.2.2.1 u hu
    have e : w * transposeInverse₃ (u * x) = (w * transposeInverse₃ u * w) * (w * transposeInverse₃ x) := by
      rw [invTranspose_mul₁₁]; simp only [mul_assoc]; rw [← mul_assoc w w, ww, one_mul]
    simp only [hV]
    rw [e, ht _ _ u1, u2]
    simp
  obtain ⟨β, κ₀, a, b1, b2, b3, b4, b5, k1, k2, a1, a2, a3, a4, key⟩ :=
    hk 𝕜 μ hμ har m (-1) (max r r0) (min ε0 ε1) (by norm_num) (lt_min hε0 hε1)
  set q : GL (Fin (m + 1)) 𝕜 := w * sg (m + 1) with hq
  obtain ⟨M', hM0', hMb'⟩ := bn_mul_left_le_const_mul q⁻¹
  have pm : Measurable fun x : GL (Fin (m + 1)) 𝕜 => q * transposeInverse₃ x := (continuous_const.mul continuous_transposeInv₂).measurable
  refine ⟨fun x => κ₀ (q * transposeInverse₃ x), a, GeneralLinearIntegral μ fun x => V x * β x, k1.comp pm, ?_, ?_, a1, a2, a3, ?_, ?_⟩
  · have i1 := (IG_comp_mul_transposeInv hg μ hμ q fun y => κ₀ y * (ArchimedeanParameters.bn y ^ (max r r0) : ℝ)).2.2 k2
    refine groupIntegrable_mono μ (M' ^ r) ((k1.comp pm).mul (Complex.measurable_ofReal.comp (groupNorm_continuous.measurable.pow_const r))) (fun x => ?_) i1
    have h1 := hMb' (q * transposeInverse₃ x)
    rw [inv_mul_cancel_left, groupNorm_transposeInv] at h1
    have h3 := groupNorm_ge_one x
    have h4 := groupNorm_ge_one (q * transposeInverse₃ x)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc ‖κ₀ (q * transposeInverse₃ x)‖ * ArchimedeanParameters.bn x ^ r ≤ ‖κ₀ (q * transposeInverse₃ x)‖ * (M' * ArchimedeanParameters.bn (q * transposeInverse₃ x)) ^ r := by gcongr
      _ = M' ^ r * (‖κ₀ (q * transposeInverse₃ x)‖ * ArchimedeanParameters.bn (q * transposeInverse₃ x) ^ r) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · exact c0_ne hg μ hμ V Vc V1 β b1 b2 (fun x hx => hn1 x fun i j => (b3 x hx i j).trans (min_le_right _ _)) b4 b5
  · intro h hh
    obtain ⟨u, σ, t, c1, c2, c3⟩ := a4 h hh
    exact ⟨u, σ, t, c1, fun i j => (c2 i j).trans (min_le_left _ _), c3⟩
  · intro x Y
    have e1 := hM 𝕜 m 1 hm x Y
    rw [pow_one] at e1
    have e2 : ∀ y, W (sg (m + 1) * hY x Y * y) = V (up m.le_succ (ArchimedeanParameters.lw x Y) * (q * transposeInverse₃ y)) := fun y => by
      simp only [hV]
      rw [← mul_assoc, hq, ← e1, invTranspose_mul₁₁, invTranspose_mul₁₁, invTranspose_invTranspose₉, invTranspose_invTranspose₉, tinv_wl_eq_wl, ← mul_assoc, ← mul_assoc, ww, one_mul]
    unfold cvK
    simp only [e2]
    rw [(IG_comp_mul_transposeInv hg μ hμ q fun y => V (up m.le_succ (ArchimedeanParameters.lw x Y) * y) * κ₀ y).1]
    exact key V _ Vc Vb Vt _

end GeneralLinearForms.Proofs₂.WhittakerCutoffKernel
