import Gln.AutomorphicForms.GeneralLinear.Proofs.CayleyRelation.LinearPart

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyChainRule
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem fd [FiniteDimensional ℝ 𝕜] {σ : k →+* ℂ} (h : IsRealLinearSection σ) (Y : Matrix (Fin n) (Fin n) (EE k))
    (b : (Fin (n * n) → EE k) → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (x : Mx n 𝕜) (a c : Fin n) (z : 𝕜) :
    fderiv ℝ (fun x : Mx n 𝕜 => b (aS σ Y x)) x (singleTerm₂ a c z) =
      ∑ r, fderiv ℝ b (aS σ Y x) (Pi.single (finProdFinEquiv (r, c)) (uS σ (sS σ (Y r a) * cc z))) := by
  have hA : HasFDerivAt (aS σ Y) (LinearMap.toContinuousLinearMap (CayleyLinearPart (𝕜 := 𝕜) h Y)) x := by
    have e : (aS σ Y : Mx n 𝕜 → _) = fun x => MatrixZetaIntegrals.vec Y + (LinearMap.toContinuousLinearMap (CayleyLinearPart (𝕜 := 𝕜) h Y)) (x - E1) :=
      funext (aS_eq σ Y)
    rw [e]
    exact (((LinearMap.toContinuousLinearMap (CayleyLinearPart (𝕜 := 𝕜) h Y)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).sub_const E1)).const_add _
  have hbd : DifferentiableAt ℝ b (aS σ Y x) := hb.differentiable (by simp) _
  have h2 := (hbd.hasFDerivAt.comp x hA).fderiv
  have h3 : fderiv ℝ (fun x : Mx n 𝕜 => b (aS σ Y x)) x =
      (fderiv ℝ b (aS σ Y x)).comp (LinearMap.toContinuousLinearMap (CayleyLinearPart (𝕜 := 𝕜) h Y)) := h2
  rw [h3, ContinuousLinearMap.comp_apply]
  have h4 : (LinearMap.toContinuousLinearMap (CayleyLinearPart (𝕜 := 𝕜) h Y)) (singleTerm₂ a c z) = LinearPart₂ σ Y (singleTerm₂ a c z) := rfl
  rw [h4, Lf_sgl_eq_sum_single h, map_sum]

theorem ex {σ : k →+* ℂ} (h : IsRealLinearSection σ) {m : ℕ} (T : (Fin m → EE k) →L[ℝ] ℂ) (p : Fin m) (z : ℂ) :
    T (Pi.single p (uS σ z)) = z.re * T (Pi.single p (uS σ 1)) + z.im * T (Pi.single p (uS σ I)) := by
  rw [h.lin z, Pi.single_add, Pi.single_smul, Pi.single_smul, map_add, map_smul, map_smul,
    Complex.real_smul, Complex.real_smul]

theorem wirtinger_chain_rule_identity (ζ D1 DI : ℂ) : ((((ζ * 1).re : ℂ) * D1 + ((ζ * 1).im : ℂ) * DI) -
    I * (((ζ * I).re : ℂ) * D1 + ((ζ * I).im : ℂ) * DI)) / 2 = ζ * ((D1 - I * DI) / 2) := by
  obtain ⟨α, β⟩ := ζ
  have e : (⟨α, β⟩ : ℂ) = α + β * I := Complex.mk_eq_add_mul_I α β
  simp only [mul_one, mul_re, mul_im, I_re, I_im, mul_zero, zero_sub, add_zero, zero_add, ofReal_neg]
  rw [e]
  linear_combination ((β : ℂ) * DI / 2) * I_sq

theorem main : DeterminantOperators.EmbeddingRingMapSection → St_ch1 := by
  intro hS k _ _ n σ Y b hb
  have h := IsRealLinearSection.of hS σ
  refine ⟨fun hr a c => ?_, fun hr a c => ?_⟩
  · funext x
    have hI : singleTerm₂ a c (RCLike.I : ℝ) = 0 := by
      funext i j; simp [singleTerm₂]
    have hd : (dd ℝ : ℂ) = 1 := by simp [dd]
    have hg : (dgS σ : ℂ) = 1 := by simp [dgS, hr]
    simp only [pM, dS, hI, map_zero, mul_zero, sub_zero, hd, hg, div_one, uS_I_eq_zero_of_isReal σ hr, Pi.single_zero]
    rw [fd h Y b hb]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ex h, uS_I_eq_zero_of_isReal σ hr, Pi.single_zero, map_zero, mul_zero, add_zero]
    congr 1
    have : cc (1 : ℝ) = 1 := by simp [cc]
    rw [this, mul_one]
    apply Complex.ext
    · simp
    · simp [sS_im_eq_zero_of_isReal σ hr]
  · funext x
    have hd : (dd ℂ : ℂ) = 2 := by simp [dd, Complex.finrank_real_complex]
    have hg : (dgS σ : ℂ) = 2 := by simp [dgS, hr]
    have c1 : cc (1 : ℂ) = 1 := by simp [cc]
    have cI : cc (RCLike.I : ℂ) = I := by simp [cc]
    simp only [pM, dS, hd, hg]
    rw [fd h Y b hb, fd h Y b hb, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [c1, cI, ex h _ _ (sS σ (Y r a) * 1), ex h _ _ (sS σ (Y r a) * I)]
    exact wirtinger_chain_rule_identity _ _ _

end GeneralLinearForms.Proofs₂.CayleyChainRule
