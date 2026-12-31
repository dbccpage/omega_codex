import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.GeneralLinearGroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.InversionInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.GroupIntegralHolomorphic

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.LongWeylElement

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def tE : GL (Fin n) 𝕜 ≃* GL (Fin n) 𝕜 where
  toFun := transposeInverse₃
  invFun := transposeInverse₃
  left_inv := invTranspose_invTranspose₉
  right_inv := invTranspose_invTranspose₉
  map_mul' := invTranspose_mul₁₁

lemma continuous_transposeInv₂ : Continuous (transposeInverse₃ : GL (Fin n) 𝕜 → GL (Fin n) 𝕜) := by
  rw [Units.continuous_iff]
  constructor
  · exact (Units.continuous_val.comp continuous_inv).matrix_transpose
  · exact Units.continuous_val.matrix_transpose

theorem map_transposeInv_haar (ν : Measure (GL (Fin n) 𝕜)) [ν.IsHaarMeasure] : ν.map transposeInverse₃ = ν := by
  have h1 : (ν.map transposeInverse₃).IsHaarMeasure := tE.isHaarMeasure_map ν continuous_transposeInv₂ continuous_transposeInv₂
  have h2 : ν.map transposeInverse₃ = Measure.haarScalarFactor (ν.map transposeInverse₃) ν • ν := Measure.isMulLeftInvariant_eq_smul _ _
  set c := Measure.haarScalarFactor (ν.map transposeInverse₃) ν with hc
  have m := (continuous_transposeInv₂ (𝕜 := 𝕜) (n := n)).measurable
  have h3 : ν = c • c • ν := by
    have e : (ν.map transposeInverse₃).map transposeInverse₃ = ν := by
      rw [Measure.map_map m m, show (transposeInverse₃ ∘ transposeInverse₃ : GL (Fin n) 𝕜 → _) = id from funext invTranspose_invTranspose₉, Measure.map_id]
    conv_lhs => rw [← e, h2, Measure.map_smul _ m.aemeasurable, h2]
  obtain ⟨K⟩ := (inferInstance : Nonempty (TopologicalSpace.PositiveCompacts (GL (Fin n) 𝕜)))
  have k0 : ν K ≠ 0 := (Measure.measure_pos_of_nonempty_interior ν K.interior_nonempty).ne'
  have k1 : ν K ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have h4 : ν K = ((c * c : ℝ≥0) : ℝ≥0∞) * ν K := by
    conv_lhs => rw [h3]
    rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
  have h5 : ((c * c : ℝ≥0) : ℝ≥0∞) = 1 := (ENNReal.mul_eq_right k0 k1).1 h4.symm
  have h6 : c * c = 1 := by exact_mod_cast h5
  have h7 : c = 1 := by
    have : (c : ℝ) * c = 1 := by exact_mod_cast h6
    have h8 : (c : ℝ) = 1 := by nlinarith [c.coe_nonneg]
    exact_mod_cast h8
  rw [h2, h7, one_smul]

def tM : GL (Fin n) 𝕜 ≃ᵐ GL (Fin n) 𝕜 where
  toEquiv := tE.toEquiv
  measurable_toFun := continuous_transposeInv₂.measurable
  measurable_invFun := continuous_transposeInv₂.measurable

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem IG_comp_mul_transposeInv (hg : ArchimedeanWhittakerIntegrals.St_hg) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (q : GL (Fin n) 𝕜) (F : GL (Fin n) 𝕜 → ℂ) :
    GeneralLinearIntegral μ (fun x => F (q * transposeInverse₃ x)) = GeneralLinearIntegral μ F ∧ (IGc μ (fun x => F (q * transposeInverse₃ x)) ↔ IGc μ F) := by
  obtain ⟨ν, i1, i2, i3, h⟩ := hg 𝕜 μ hμ n
  have mp : MeasurePreserving (tM.trans (MeasurableEquiv.mulLeft q)) ν ν :=
    (measurePreserving_mul_left ν q).comp ⟨continuous_transposeInv₂.measurable, map_transposeInv_haar ν⟩
  constructor
  · rw [(h _).2, (h _).2]
    exact mp.integral_comp' F
  · rw [(h _).1, (h _).1]
    exact mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
lemma groupNorm_transposeInv (x : GL (Fin n) 𝕜) : ArchimedeanParameters.bn (transposeInverse₃ x) = ArchimedeanParameters.bn x := by
  unfold ArchimedeanParameters.bn
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  show ‖x.invᵀ b a‖ + ‖x.valᵀ b a‖ = _
  simp [add_comm]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
lemma bn_le_of_Bn₂ {C : ℝ} {x : GL (Fin n) 𝕜} (h : HasEntriesBoundedBy C x) : ArchimedeanParameters.bn x ≤ 1 + n * (n * (2 * C)) := by
  unfold ArchimedeanParameters.bn
  have : ∑ a : Fin n, ∑ b : Fin n, (‖x.val a b‖ + ‖x.inv a b‖) ≤ ∑ a : Fin n, ∑ b : Fin n, 2 * C :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by have := h a b; linarith [this.1, this.2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
lemma bn_mul_left_le_const_mul (c : GL (Fin n) 𝕜) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : GL (Fin n) 𝕜, ArchimedeanParameters.bn (c * y) ≤ M * ArchimedeanParameters.bn y := by
  obtain ⟨M, hM, hb⟩ := GeneralLinearForms.Proofs₂.DescentLeftSide.exists_entryBound_mul_right c⁻¹
  refine ⟨1 + n * (n * (2 * M)), by positivity, fun y => ?_⟩
  have h1 := GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.groupNorm_ge_one y
  have h0 : HasEntriesBoundedBy (ArchimedeanParameters.bn y) y⁻¹ := fun a b => ⟨(GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.Bn_bn_self y a b).2, (GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.Bn_bn_self y a b).1⟩
  have h2 := hb y⁻¹ _ (by linarith) h0
  have h3 : HasEntriesBoundedBy (ArchimedeanParameters.bn y * M) (c * y) := fun a b => by
    have := h2 a b
    rw [← _root_.mul_inv_rev] at this
    exact ⟨this.2, this.1⟩
  have h4 := bn_le_of_Bn₂ h3
  have : (n : ℝ) * (n * (2 * M)) ≥ 0 := by positivity
  nlinarith

end GeneralLinearForms.Proofs₂.WhittakerCutoffKernel
