import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliOperator
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.GammaZeroCount
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGammaFactor.BumpFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.EntryFunctions

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.L_j35 GeneralLinearForms.Proofs₂.GammaFactorGrowth

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def IsSmoothCompactSupportKernel (κ : Mx n 𝕜 → ℂ) : Prop := Cpt κ ∧ ContDiff ℝ (⊤ : ℕ∞) κ
def mw (x : GL (Fin n) 𝕜) : ℂ := 1 / (md (of (x.val : Mx n 𝕜)).det : ℂ) ^ n

theorem continuous_mw : Continuous (mw : GL (Fin n) 𝕜 → ℂ) := by
  unfold mw
  refine continuous_const.div ?_ ?_
  · refine (continuous_ofReal.comp ?_).pow n
    unfold md
    exact (continuous_norm.comp (Continuous.matrix_det Units.continuous_val)).pow _
  · intro x
    have h : (of (x.val : Mx n 𝕜)).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero
    have : md (of (x.val : Mx n 𝕜)).det ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h)
    exact pow_ne_zero _ (ofReal_ne_zero.2 this)

theorem ex0_mul_const (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) (X : Mx n 𝕜) : ex0 (fun x => F x * c) X = ex0 F X * c := by
  unfold ex0; split_ifs <;> simp

theorem extendByZero_kernel_mul (κ : Mx n 𝕜 → ℂ) (F : GL (Fin n) 𝕜 → ℂ) (X : Mx n 𝕜) : ex0 (fun x => κ x.val * F x) X = κ X * ex0 F X := by
  unfold ex0; split_ifs with h
  · rfl
  · simp

theorem extendByZero_div_modulus_det_pow (F : GL (Fin n) 𝕜 → ℂ) (X : Mx n 𝕜) : ex0 F X / (md (of X).det : ℂ) ^ n = ex0 (fun x => F x * mw x) X := by
  unfold ex0; split_ifs with h
  · simp only [mw]; rw [mul_one_div]; rfl
  · simp

theorem e2_swap (Φ : GL (Fin n) 𝕜 → GL (Fin n) 𝕜 → ℂ) (X Y : Mx n 𝕜) :
    ex0 (fun x => ex0 (fun y => Φ x y) Y) X = ex0 (fun y => ex0 (fun x => Φ x y) X) Y := by
  unfold ex0; split_ifs <;> rfl

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem ig1 (μ : Measure 𝕜) (κ : Mx n 𝕜 → ℂ) (F : GL (Fin n) 𝕜 → ℂ) :
    GeneralLinearIntegral μ (fun x => κ x.val * F x) = ∫ X, κ X * ex0 (fun x => F x * mw x) X ∂muM μ n n := by
  unfold GeneralLinearIntegral
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only
  rw [extendByZero_div_modulus_det_pow, ← extendByZero_kernel_mul]
  congr 1; funext x; ring

theorem int1 (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (κ : Mx n 𝕜 → ℂ) (hκ : Cpt κ) (F : GL (Fin n) 𝕜 → ℂ) (hF : Continuous F) :
    Integrable (fun X => κ X * ex0 F X) (muM μ n n) := by
  have := haar (n := n) μ
  have h := cpt_mul κ hκ F hF
  exact h.1.integrable_of_hasCompactSupport h.2.1

theorem integrableGL_compactSupport_mul (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (κ : Mx n 𝕜 → ℂ) (hκ : Cpt κ) (F : GL (Fin n) 𝕜 → ℂ) (hF : Continuous F) :
    IGc μ (fun x => κ x.val * F x) := by
  unfold IGc
  refine (int1 μ κ hκ _ (hF.mul continuous_mw)).congr (Eventually.of_forall fun X => ?_)
  simp only
  rw [extendByZero_div_modulus_det_pow, ← extendByZero_kernel_mul]
  congr 1; funext x; simp only [Pi.mul_apply]; ring

def TwoKernelIntegrand (κ₁ κ₂ : Mx n 𝕜 → ℂ) (Φ : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 → ℂ) (p : Mx n 𝕜 × Mx n 𝕜) : ℂ :=
  κ₁ p.1 * κ₂ p.2 * ex0 (fun x => ex0 (fun y => Φ (x, y)) p.2) p.1

theorem th_int (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (κ₁ κ₂ : Mx n 𝕜 → ℂ) (h₁ : Cpt κ₁) (h₂ : Cpt κ₂)
    (Φ : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 → ℂ) (hΦ : Continuous Φ) : Integrable (TwoKernelIntegrand κ₁ κ₂ Φ) ((muM μ n n).prod (muM μ n n)) := by
  have := haar (n := n) μ
  set O : Set (Mx n 𝕜 × Mx n 𝕜) := {y | IsUnit (of y)} ×ˢ {y | IsUnit (of y)} with hO
  have hOo : IsOpen O := unit_open.prod unit_open
  have hs : tsupport (TwoKernelIntegrand κ₁ κ₂ Φ) ⊆ tsupport κ₁ ×ˢ tsupport κ₂ := by
    refine closure_minimal (fun p hp => ?_) ((isClosed_tsupport _).prod (isClosed_tsupport _))
    refine ⟨subset_tsupport _ fun h => hp ?_, subset_tsupport _ fun h => hp ?_⟩ <;> simp [TwoKernelIntegrand, h]
  have hc : ContinuousOn (TwoKernelIntegrand κ₁ κ₂ Φ) O := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun p : Mx n 𝕜 × Mx n 𝕜 => κ₁ p.1 * κ₂ p.2 * Φ (uf p.1, uf p.2)) p :=
      ((h₁.1.comp continuous_fst).mul (h₂.1.comp continuous_snd)).continuousAt.mul
        (hΦ.continuousAt.comp (((continuousAt_toUnit p.1 hp.1).comp continuousAt_fst).prodMk ((continuousAt_toUnit p.2 hp.2).comp continuousAt_snd)))
    refine h1.congr ?_
    filter_upwards [hOo.mem_nhds hp] with z hz
    have hz1 : IsUnit (of z.1) := hz.1
    have hz2 : IsUnit (of z.2) := hz.2
    simp [TwoKernelIntegrand, ex0, uf, hz1, hz2]
  have hsO : tsupport (TwoKernelIntegrand κ₁ κ₂ Φ) ⊆ O := hs.trans (Set.prod_mono h₁.2.2 h₂.2.2)
  have hcont : Continuous (TwoKernelIntegrand κ₁ κ₂ Φ) := hc.continuous_of_tsupport_subset hOo hsO
  have hcs : HasCompactSupport (TwoKernelIntegrand κ₁ κ₂ Φ) := (h₁.2.1.isCompact.prod h₂.2.1.isCompact).of_isClosed_subset (isClosed_tsupport _) hs
  exact hcont.integrable_of_hasCompactSupport hcs

theorem ig2 (μ : Measure 𝕜) (κ₁ κ₂ : Mx n 𝕜 → ℂ) (Φ : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 → ℂ) :
    GeneralLinearIntegral μ (fun x => κ₁ x.val * GeneralLinearIntegral μ fun y => κ₂ y.val * Φ (x, y)) =
      ∫ X, ∫ Y, TwoKernelIntegrand κ₁ κ₂ (fun p => Φ p * mw p.2 * mw p.1) (X, Y) ∂muM μ n n ∂muM μ n n := by
  rw [ig1]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [TwoKernelIntegrand]
  by_cases h : IsUnit (of X)
  · have e : ∀ G : GL (Fin n) 𝕜 → ℂ, ex0 G X = G h.unit := fun G => by simp [ex0, h]
    simp only [e]
    rw [ig1, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    simp only
    rw [ex0_mul_const]; ring
  · have e : ∀ G : GL (Fin n) 𝕜 → ℂ, ex0 G X = 0 := fun G => by simp [ex0, h]
    simp [e]

theorem fubini_two_kernels (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (κ₁ κ₂ : Mx n 𝕜 → ℂ) (h₁ : Cpt κ₁) (h₂ : Cpt κ₂)
    (Φ : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 → ℂ) (hΦ : Continuous Φ) :
    GeneralLinearIntegral μ (fun x => κ₁ x.val * GeneralLinearIntegral μ fun y => κ₂ y.val * Φ (x, y)) = GeneralLinearIntegral μ fun y => κ₂ y.val * GeneralLinearIntegral μ fun x => κ₁ x.val * Φ (x, y) := by
  have := haar (n := n) μ
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  rw [ig2, ig2 μ κ₂ κ₁ (fun p => Φ (p.2, p.1))]
  have hc : Continuous fun p : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 => Φ p * mw p.2 * mw p.1 :=
    (hΦ.mul (continuous_mw.comp continuous_snd)).mul (continuous_mw.comp continuous_fst)
  rw [integral_integral_swap (f := fun X Y => TwoKernelIntegrand κ₁ κ₂ (fun p => Φ p * mw p.2 * mw p.1) (X, Y)) (th_int μ κ₁ κ₂ h₁ h₂ _ hc)]
  refine integral_congr_ae (Eventually.of_forall fun Y => integral_congr_ae (Eventually.of_forall fun X => ?_))
  simp only [TwoKernelIntegrand]
  rw [e2_swap]
  have : (fun y : GL (Fin n) 𝕜 => ex0 (fun x => Φ (x, y) * mw y * mw x) X) = fun y => ex0 (fun x => Φ (x, y) * mw x * mw y) X := by
    funext y; congr 1; funext x; ring
  rw [this]; ring

end GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
