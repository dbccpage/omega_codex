import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothVectorIntegrals.Smoothness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionOperators.ProductOfPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionOperators.CompositeAdjoint

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothVectorIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupIntegrable_mono extendByZero_of_isUnit extendByZero_eq_zero_of_not_isUnit₂ groupNorm_ge_one Bn_bn_self groupNorm_continuous)
open GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula (L MatrixPlaceLinearEquiv)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def vl (h : GL (Fin n) 𝕜) : Mx n 𝕜 := h.val

theorem isOpenEmbedding_vl₂ : Topology.IsOpenEmbedding (vl : GL (Fin n) 𝕜 → Mx n 𝕜) := by
  have oe : Topology.IsOpenEmbedding (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) := Units.isOpenEmbedding_val
  exact oe

theorem extendZero_toMatrix (φ : GL (Fin n) 𝕜 → ℂ) (h : GL (Fin n) 𝕜) : ex0 φ (vl h) = φ h := by
  have hu : IsUnit (of (vl h)) := h.isUnit
  unfold ex0; rw [dif_pos hu]; congr 1; ext1; rfl

theorem extendZero_of_notMem_range (φ : GL (Fin n) 𝕜 → ℂ) (x : Mx n 𝕜) (hx : x ∉ Set.range (vl : GL (Fin n) 𝕜 → Mx n 𝕜)) : ex0 φ x = 0 := by
  refine extendByZero_eq_zero_of_not_isUnit₂ φ fun hu => hx ⟨hu.unit, rfl⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

theorem measurableEmbedding_vl : MeasurableEmbedding (vl : GL (Fin n) 𝕜 → Mx n 𝕜) := isOpenEmbedding_vl₂.measurableEmbedding

def lam : Measure (GL (Fin n) 𝕜) := (muM μ n n).comap vl
def cw (F : GL (Fin n) 𝕜 → ℂ) (h : GL (Fin n) 𝕜) : ℂ := F h / md (of (vl h)).det ^ n

theorem tr_int (φ : GL (Fin n) 𝕜 → ℂ) : GeneralLinearIntegral μ φ = ∫ h, cw φ h ∂lam μ := by
  have e : (fun h => cw φ h) = fun h => (fun x : Mx n 𝕜 => ex0 φ x / md (of x).det ^ n) (vl h) := by
    funext h; simp only [extendZero_toMatrix, cw]
  rw [e, ← (measurableEmbedding_vl (n := n) (𝕜 := 𝕜)).integral_map (fun x : Mx n 𝕜 => ex0 φ x / md (of x).det ^ n), lam, measurableEmbedding_vl.map_comap, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  · intro x hx; rw [extendZero_of_notMem_range φ x hx]; simp

theorem IGc_iff_integrable_cw (φ : GL (Fin n) 𝕜 → ℂ) : IGc μ φ ↔ Integrable (cw φ) (lam μ) := by
  have e : cw φ = (fun x : Mx n 𝕜 => ex0 φ x / md (of x).det ^ n) ∘ vl := by
    funext h; simp only [extendZero_toMatrix, cw, Function.comp]
  rw [e, ← measurableEmbedding_vl.integrable_map_iff, lam, measurableEmbedding_vl.map_comap]
  unfold IGc
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).symm
  by_contra hc
  exact hx (by simp only [extendZero_of_notMem_range φ x hc]; simp)

theorem continuous_weighted {F : GL (Fin n) 𝕜 → ℂ} (hF : Continuous F) : Continuous (cw F) := by
  unfold cw
  have h1 : Continuous fun h : GL (Fin n) 𝕜 => (md (of (vl h)).det : ℝ) :=
    GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_modulus₄.comp (Continuous.matrix_det isOpenEmbedding_vl₂.continuous)
  refine hF.div ((continuous_ofReal.comp h1).pow n) fun h => ?_
  have hd : (of (vl h)).det ≠ 0 := by
    have : IsUnit (of (vl h)) := h.isUnit
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at this; exact this
  refine pow_ne_zero _ (ofReal_ne_zero.2 ?_)
  unfold md
  exact pow_ne_zero _ (norm_ne_zero_iff.2 hd)

variable (A : UniformInfinitePlaces k 𝕜 ι) (i : ι)

theorem continuous_archPlaceEmbedding : Continuous (A.infinitePlaceEmbedding₃ i : GL (Fin n) 𝕜 → GL (Fin n) (RankinSelbergDefinitions.EE k)) := by
  have h : Continuous (fun x : 𝕜 => (Pi.single i x : ι → 𝕜)) := by
    refine continuous_pi fun l => ?_
    by_cases h : l = i
    · subst h; simp only [Pi.single_eq_same]; exact continuous_id
    · simpa [Pi.single_apply, h] using continuous_const
  exact GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.cont_emb (A.s i) (A.conti.comp h)

theorem archPlaceEmbedding_val (h : GL (Fin n) 𝕜) : (A.infinitePlaceEmbedding₃ i h).val = 1 + L A (Pi.single i (vl h - vl 1)) := by
  refine Matrix.ext fun a b => ?_
  show (1 : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) a b + A.E.symm (Pi.single i ((h.val - 1) a b)) = (1 : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) a b + L A (Pi.single i (vl h - vl 1)) a b
  rw [GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula.L_apply]
  congr 2
  funext i'
  by_cases hi : i' = i
  · subst hi; simp only [Pi.single_eq_same]; rfl
  · simp [Pi.single_apply, hi]

theorem norm_vl_le_bn (h : GL (Fin n) 𝕜) : ‖vl h‖ ≤ bn h := by
  have h0 : 0 ≤ bn h := by linarith [groupNorm_ge_one h]
  refine (pi_norm_le_iff_of_nonneg h0).2 fun a => (pi_norm_le_iff_of_nonneg h0).2 fun b => (Bn_bn_self h a b).1

theorem L_bd : ∃ C, 0 < C ∧ ∀ y : ι → Mx n 𝕜, ‖L A y‖ ≤ C * ‖y‖ :=
  SemilinearMapClass.bound_of_continuous (MatrixPlaceLinearEquiv A).toLinearMap (L A).continuous
def LinearBoundConstant : ℝ := (L_bd (n := n) A).choose

def WeightBoundConstant : ℝ := 1 + 2 * (‖(1 : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k))‖ + LinearBoundConstant (n := n) A * (1 + bn (1 : GL (Fin n) 𝕜)))

theorem norm_jI_val_le (h : GL (Fin n) 𝕜) : ‖(A.infinitePlaceEmbedding₃ i h).val‖ ≤ (‖(1 : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k))‖ + LinearBoundConstant (n := n) A * (1 + bn (1 : GL (Fin n) 𝕜))) * bn h := by
  rw [archPlaceEmbedding_val]
  have h1 := groupNorm_ge_one h
  have h2 : ‖L A (Pi.single i (vl h - vl 1))‖ ≤ LinearBoundConstant (n := n) A * (bn h + bn (1 : GL (Fin n) 𝕜)) := by
    refine ((L_bd (n := n) A).choose_spec.2 _).trans (mul_le_mul_of_nonneg_left ?_ (L_bd (n := n) A).choose_spec.1.le)
    rw [Pi.norm_single]
    exact (norm_sub_le _ _).trans (add_le_add (norm_vl_le_bn h) (norm_vl_le_bn 1))
  have h3 := norm_nonneg (1 : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k))
  have h4 : 0 ≤ LinearBoundConstant (n := n) A := (L_bd (n := n) A).choose_spec.1.le
  have h5 := groupNorm_ge_one (1 : GL (Fin n) 𝕜)
  refine (norm_add_le _ _).trans ?_
  nlinarith [mul_nonneg h4 (mul_nonneg (by linarith : 0 ≤ bn (1 : GL (Fin n) 𝕜)) (by linarith : 0 ≤ bn h - 1)), mul_nonneg h3 (by linarith : 0 ≤ bn h - 1)]

theorem groupSize_inv_eq (h : GL (Fin n) 𝕜) : bn h⁻¹ = bn h := by
  unfold bn
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact add_comm _ _

theorem be_jI_le (h : GL (Fin n) 𝕜) : be (A.infinitePlaceEmbedding₃ i h) ≤ WeightBoundConstant (n := n) A * bn h := by
  unfold be WeightBoundConstant
  have h1 := norm_jI_val_le A i h
  have h2 := norm_jI_val_le A i h⁻¹
  rw [map_inv, groupSize_inv_eq] at h2
  have h3 := groupNorm_ge_one h
  nlinarith

theorem dat {F : GL (Fin n) 𝕜 → ℂ} (hF : IsRapidlyIntegrableKernel μ F) : Dat (lam μ) (fun h : GL (Fin n) 𝕜 => A.infinitePlaceEmbedding₃ i h) (fun h => ‖cw F h‖) (fun h => WeightBoundConstant (n := n) A * bn h) where
  cX := Units.continuous_val.comp (continuous_archPlaceEmbedding A i)
  a0 := fun _ => norm_nonneg _
  bX := be_jI_le A i
  int := fun r => by
    have h1 := ((IGc_iff_integrable_cw μ _).1 (hF.2 r)).norm.const_mul (WeightBoundConstant (n := n) A ^ r)
    refine h1.congr (Eventually.of_forall fun h => ?_)
    have h0 : 0 ≤ bn h := by linarith [groupNorm_ge_one h]
    simp only [cw, norm_div, norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    ring

end GeneralLinearForms.Proofs₂.SmoothVectorIntegrals
