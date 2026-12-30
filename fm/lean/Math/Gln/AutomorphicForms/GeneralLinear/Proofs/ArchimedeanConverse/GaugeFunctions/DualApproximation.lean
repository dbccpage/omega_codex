import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.TranslatesAndCutoffs
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GodementBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.NormLeftMultiplication
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GaugeFunctions.TransposeInverse

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeDualApproximation
open GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.LongWeylElement (longElement_mul_apply mul_longElement_apply invTranspose_mul₁₁ invTranspose_invTranspose₉ tinv_wl_eq_wl longWeylElement_mul_self)

variable {n : ℕ}

theorem bn_wl_mul (x : GL (Fin n) ℝ) : bn (wl n * x) = bn x := by
  have h1 : ∀ a b, (wl n * x).val a b = x.val (Fin.rev a) b := fun a b => longElement_mul_apply x.val a b
  have hi : (wl n : GL (Fin n) ℝ)⁻¹ = wl n := inv_eq_of_mul_eq_one_right longWeylElement_mul_self
  have h2 : ∀ a b, (wl n * x).inv a b = x.inv a (Fin.rev b) := fun a b => by
    have : (wl n * x).inv = x.inv * (wl n : GL (Fin n) ℝ).val := by
      show ((wl n * x)⁻¹).val = (x⁻¹).val * _
      rw [_root_.mul_inv_rev, hi]; rfl
    rw [this]; exact mul_longElement_apply x.inv a b
  unfold bn
  simp_rw [h1, h2, Finset.sum_add_distrib]
  congr 2
  · exact Equiv.sum_comp Fin.revPerm (fun a => ∑ b, ‖x.val a b‖)
  · exact Finset.sum_congr rfl fun a _ => Equiv.sum_comp Fin.revPerm (fun b => ‖x.inv a b‖)

theorem bn_wl_mul_tinv (x : GL (Fin n) ℝ) : bn (wl n * transposeInverse₃ x) = bn x := by
  rw [bn_wl_mul]; exact GeneralLinearForms.Proofs₂.WhittakerCutoffKernel.groupNorm_transposeInv x

theorem dual_dual₃ {α : Type} (W : GL (Fin n) ℝ → α) : dl (dl W) = W := by
  funext g
  show W (wl n * transposeInverse₃ (wl n * transposeInverse₃ g)) = W g
  rw [invTranspose_mul₁₁, invTranspose_invTranspose₉, tinv_wl_eq_wl, ← mul_assoc, longWeylElement_mul_self, one_mul]

theorem dual_central_character {W : GL (Fin n) ℝ → ℂ} {ω : ℝˣ → ℂ} (h : ∀ z g, W (blockScalarDiagonal n z * g) = ω z * W g) (z : ℝˣ) (g : GL (Fin n) ℝ) :
    dl W (blockScalarDiagonal n z * g) = ω z⁻¹ * dl W g := by
  show W (wl n * transposeInverse₃ (blockScalarDiagonal n z * g)) = ω z⁻¹ * W (wl n * transposeInverse₃ g)
  rw [invTranspose_mul₁₁, GeneralLinearForms.Proofs₂.WhittakerTypeTransposeInverse.transposeInv_scalar_eq_scalar_inv, ← mul_assoc, GeneralLinearForms.Proofs₂.ZetaWhittakerNonvanishing.mul_scalarMatrix_comm_field, mul_assoc, h]

theorem dual_convolution (T : HaarIntegralInverseTransposeInvariant) (W κ : GL (Fin n) ℝ → ℂ) : dl (cvR W fun x => κ (transposeInverse₃ x)) = cvR (dl W) κ := by
  funext g
  show GeneralLinearIntegral volume (fun x => W (wl n * transposeInverse₃ g * x) * κ (transposeInverse₃ x)) = GeneralLinearIntegral volume (fun x => W (wl n * transposeInverse₃ (g * x)) * κ x)
  rw [← (T n (fun x => W (wl n * transposeInverse₃ (g * x)) * κ x)).1]
  congr 1; funext x
  rw [invTranspose_mul₁₁, invTranspose_invTranspose₉, mul_assoc]

theorem cutoff_mono_of_le {m : ℕ} {ε ε' : ℝ} {a : GL (Fin m) ℝ → ℂ} (h : Cta ε' a) (he : ε' ≤ ε) : Cta ε a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun x hx => ?_⟩
  obtain ⟨u, σ, t, a1, a2, a3⟩ := h4 x hx
  exact ⟨u, σ, t, a1, fun i j => (a2 i j).trans he, a3⟩

theorem main : ArchimedeanConverse.BumpMeansNonzero → HaarIntegralInverseTransposeInvariant → DualWhittakerType → GodementJacquetEquationOfConvolution → RealPlaceWhittakerKernels → FactorisableVectorConvolution → FactorisableVectorDualCutoff := by
  intro hapx T hz hF hD hcv k _ _ _ _ A m S M a β κ w Θ τ ε hg hA h1 hε
  obtain ⟨r, ⟨C, hC⟩, hcl⟩ := hcv k A (m + 1) S M a β κ w Θ hg hA
  obtain ⟨⟨hWC, ω, hω⟩, hGG⟩ := hA.2.2.2.2.2.2.2.2.2 τ
  have hV := (hz (m + 1) 1 (w τ)).2 hWC
  obtain ⟨ε', hε', hle, hne⟩ := hapx (m + 1) (dl (w τ)) ε hV.1.1 h1 hε
  obtain ⟨b, κm, a0, b1, b2, b3, b4, b5, k1, k2, hcta, hker⟩ := hD m (-1) r ε' (Or.inr rfl) hε'
  rw [if_neg (by decide)] at hcta
  obtain ⟨e1, e2, -⟩ := hker (dl (w τ)) C (fun z => ω z⁻¹) hV.1.1
    (fun y g hy => by have := hV.1.2.1 y g hy; simpa using this)
    (fun x => by have := hC τ (wl (m + 1) * transposeInverse₃ x); rwa [bn_wl_mul_tinv] at this) (dual_central_character hω)
  have hdl := dual_convolution T (w τ) κm
  have m1 : Measurable fun x => κm (transposeInverse₃ x) := k1.comp GeneralLinearForms.Proofs₂.TransposeInverseDuality.continuous_transposeInv₃.measurable
  have i1 : IGc volume (fun x => κm (transposeInverse₃ x) * (bn x ^ r : ℝ)) := by
    have := (T (m + 1) (fun x => κm x * (bn x ^ r : ℝ))).2.2 k2
    simpa only [GeneralLinearForms.Proofs₂.WhittakerCutoffKernel.groupNorm_transposeInv] using this
  have w1 : WCc 1 (cvR (w τ) fun x => κm (transposeInverse₃ x)) := by
    rw [← hdl] at e2
    obtain ⟨c1, ω', c2⟩ := e2
    have := (hz (m + 1) _ _).2 c1
    rw [dual_dual₃] at this
    refine ⟨by simpa using this, fun z => ω' z⁻¹, fun z g => ?_⟩
    have := dual_central_character c2 z g
    rwa [dual_dual₃] at this
  have g1 := hF (m + 1) r _ (w τ) C (β τ) m1 i1 hWC.1.1 (hC τ) hGG
  refine ⟨_, _, fun h => conj (a0 h), GeneralLinearIntegral volume fun x => dl (w τ) x * b x, (hcl τ _ m1 i1 w1 g1).1, cutoff_mono_of_le hcta hle,
    hne b b1 b2 b3 b4 b5, fun h => ?_⟩
  rw [hdl, e1, Complex.conj_conj, mul_comm]

end GeneralLinearForms.Proofs₂.GaugeDualApproximation
