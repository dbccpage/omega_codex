import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.MinusOneAtInfinity

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal NNReal Topology Matrix.Norms.Operator SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonRightSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SpinorDefinitions
open GeneralLinearForms.Proofs₂.ProductIntegral GeneralLinearForms.Proofs₂.LevelMatrixCoefficient

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem bT_vec_eq_prod_E (A : UniformInfinitePlaces k 𝕜 ι) (Ψ : ι → GodementJacquet.Mx n 𝕜 → ℂ) (Y : Matrix (Fin n) (Fin n) (EE k)) :
    bT A Ψ (MatrixZetaIntegrals.vec Y) = ∏ i, Ψ i fun a c => A.E (Y a c) i := by
  unfold bT
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1; funext a c
  have h := finProdFinEquiv.symm_apply_apply (a, c)
  rw [finProdFinEquiv_symm_apply] at h
  have ha : (finProdFinEquiv (a, c)).divNat = a := (Prod.ext_iff.1 h).1
  have hc' : (finProdFinEquiv (a, c)).modNat = c := (Prod.ext_iff.1 h).2
  simp only [MatrixZetaIntegrals.vec]; rw [ha, hc']

theorem zetaIntegral_const_mul [MeasurableSpace 𝕜] (μ : Measure 𝕜) (Ψ : ι → GodementJacquet.Mx n 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ) (c s : ℂ) :
    ArchimedeanZetaIntegral₃ μ Ψ (fun x => c * m x) s = c * ArchimedeanZetaIntegral₃ μ Ψ m s := by
  unfold ArchimedeanZetaIntegral₃
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [ZIi]
  by_cases h : ∀ i, IsUnit (of (X i))
  · rw [dif_pos h, dif_pos h]; ring
  · rw [dif_neg h, dif_neg h]; simp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ConverseTheoremPreliminaries.SliceMeasureIntegration → ClassAdmissibility.ClassInnerProductProperties → ElementAtInfinityEqProductOfParts → HaarIntegralOfPartsAtInfinity → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → LocalZetaFunction.St_pi → InvariantSpaceUnitaryCentralCharacter → ArchimedeanProductFourierTransform → DualArchimedeanZetaFactorIntegral := by
  intro hb hc hl hs _ hpj hbr hfm hpi descentField1 htE k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 T hSD hMd hCS
  have hH := hSD.1
  obtain ⟨c₀, hc0, hz⟩ := hbr k 𝕜 μ ι A f.n M hSD.1
  obtain ⟨c₁, hc1, ht⟩ := htE k 𝕜 μ ι A f.n hSD.1
  obtain ⟨ω, hω, hAu⟩ := descentField1 k f M 𝒰 hCS
  have hω0 : ω (zm k) ≠ 0 := fun h => by have := hω (zm k); rw [h, norm_zero] at this; exact zero_ne_one this
  refine ⟨c₀ * (c₁ * (ω (zm k))⁻¹), mul_ne_zero (by exact_mod_cast hc0.ne') (mul_ne_zero (by exact_mod_cast hc1.ne') (inv_ne_zero hω0)), fun μ' Ψ φ hφ s w hw => ?_⟩
  have hA := hAu φ hφ
  have hL : Lev Set.univ M (φ : G k f.n → ℂ) := (hCS.2 φ hφ).2.1
  have hm : Continuous fun x : ι → GL (Fin f.n) 𝕜 => GodementJacquet.ip (fun g => φ (g * (pj A x)⁻¹)) φ := by
    have h1 := (continuous_inner_translate hs f.pos A φ φ).comp (continuous_inv (G := ι → GL (Fin f.n) 𝕜))
    refine h1.congr fun x => ?_
    simp only [Function.comp, GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.prod_place_embedding_inv]
  have hΨc : ∀ i, Continuous fun X : GodementJacquet.Mx f.n 𝕜 => MatrixFourierTransform₂ μ (Ψ i) (-X) := fun i => by
    obtain ⟨Ψ', h1, -⟩ := hfm 𝕜 μ hSD f.n (Ψ i)
    have : (fun X : GodementJacquet.Mx f.n 𝕜 => MatrixFourierTransform₂ μ (Ψ i) (-X)) = fun X => Ψ' (-X) := funext fun X => (h1 _).symm
    rw [this]; exact Ψ'.continuous.comp continuous_neg
  have hDV : LocalZetaFunction.CongruenceSetAwayFrom f.n ∅ M = LocalZetaFunction.AdelicPrincipalCongruenceSet f.n M := by ext y; simp [LocalZetaFunction.CongruenceSetAwayFrom, LocalZetaFunction.AdelicPrincipalCongruenceSet]
  unfold LocalZetaFunction.B0
  rw [hDV, core hb hc hl μ A M c₀ (fun F hF => (hz F hF).2) (fun i X => MatrixFourierTransform₂ μ (Ψ i) (-X)) hΨc
    (fun x => c₁ * GodementJacquet.ip (fun g => φ (g * (pj A x)⁻¹)) φ) (continuous_const.mul hm) s w hw _ (fun y hy => ?_),
    zetaIntegral_comp_neg μ (fun i => MatrixFourierTransform₂ μ (Ψ i))]
  · have hmm : (fun x : ι → GL (Fin f.n) 𝕜 => (c₁ : ℂ) * GodementJacquet.ip (fun g => φ (g * (pj A (-x))⁻¹)) φ) = fun x => ((c₁ : ℂ) * (ω (zm k))⁻¹) * GodementJacquet.ip (fun g => φ (g * (pj A x)⁻¹)) φ := ?_
    · rw [hmm, zetaIntegral_const_mul]; ring
    funext x
    rw [mul_assoc]; congr 1
    unfold GodementJacquet.ip
    rw [← integral_const_mul]
    congr 1; funext g
    rw [← mul_assoc]; congr 1
    rw [productEmbedding_neg hpj, _root_.mul_inv_rev]; beta_reduce; rw [← mul_assoc]
    have h1 := hA.2.2 (zm k) (g * (pj A x)⁻¹ * (blockScalarDiagonal f.n (zm k))⁻¹)
    rw [GeneralLinearForms.Proofs₂.FourierCoefficientOneStep.scalarMatrix_mul_comm₁₁, inv_mul_cancel_right] at h1
    rw [h1, inv_mul_cancel_left₀ hω0]
  · have e1 : conj (TranslatedInnerProduct φ φ y) = GodementJacquet.ip (fun g => φ (g * (pj A fun i => gA A i y)⁻¹)) φ := by
      rw [matrix_coeff_eq_inner_infinite_part hpj (hc k f.n) A hL hy, ← matrix_coeff_eq_inner_translate, (hpi k f.n ω φ φ φ f.pos hω hA hA hA).2.2.1, matrix_coeff_eq_inner_translate]
    have e2 : tE (bT A fun i => ⇑(Ψ i)) (MatrixZetaIntegrals.vec (glInfiniteComponent y).valᵀ) = c₁ * ∏ i, MatrixFourierTransform₂ μ (Ψ i) (-((gA A i y).val : GodementJacquet.Mx f.n 𝕜)) := by
      rw [ht, bT_vec_eq_prod_E]; rfl
    rw [e1, e2, Finset.prod_empty]
    have e3 : ∀ a b c d d' : ℂ, d = d' → 1 * (a * d) * b * c = d' * (a * b) * c := fun a b c d d' h => by rw [h]; ring
    exact e3 _ _ _ _ _ rfl

end GeneralLinearForms.Proofs₂.PoissonRightSide
