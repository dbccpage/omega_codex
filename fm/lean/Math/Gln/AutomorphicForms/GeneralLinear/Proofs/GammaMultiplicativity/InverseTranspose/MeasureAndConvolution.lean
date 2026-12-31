import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.HaarMeasure.Unimodularity
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.DualCoefficients.Factorization
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HaarMeasure.RightInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelInverseTranspose
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.AdelicGLUnimodular (invTranspose_involutive_apply invTranspose_map_mul continuous_invTranspose₅ tE)
open GeneralLinearForms.Proofs₂.DualFactorisationAtPlaces (map_transposeInv_eq transposeInv_one_eq)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem mp (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] : ν.map (tE : GL (Fin n) (EE k) ≃ₜ* GL (Fin n) (EE k)) = ν := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) (EE k)) := inferInstanceAs (SecondCountableTopology (_ → _ → _))
  have : SecondCountableTopology (GL (Fin n) (EE k)) := sc_units _
  have : LocallyCompactSpace (GL (Fin n) (EE k)) := Units.isOpenEmbedding_val.locallyCompactSpace
  have hc : mulEquivHaarChar (tE : GL (Fin n) (EE k) ≃ₜ* GL (Fin n) (EE k)) = 1 := by
    have h := mulEquivHaarChar_trans (φ := (tE : GL (Fin n) (EE k) ≃ₜ* GL (Fin n) (EE k))) (ψ := tE)
    have e : (tE : GL (Fin n) (EE k) ≃ₜ* GL (Fin n) (EE k)).trans tE = ContinuousMulEquiv.refl _ :=
      ContinuousMulEquiv.ext fun x => invTranspose_involutive_apply x
    rw [e, mulEquivHaarChar_refl] at h
    exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 (by rw [sq]; exact h.symm)
  have : ν.Regular := inferInstance
  have := mulEquivHaarChar_smul_map ν (tE : GL (Fin n) (EE k) ≃ₜ* GL (Fin n) (EE k))
  rwa [hc, one_smul] at this

def tM : GL (Fin n) (EE k) ≃ᵐ GL (Fin n) (EE k) := (tE : GL (Fin n) (EE k) ≃ₜ* GL (Fin n) (EE k)).toHomeomorph.toMeasurableEquiv

theorem mpM (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] : ν.map (tM : GL (Fin n) (EE k) ≃ᵐ GL (Fin n) (EE k)) = ν := mp ν

theorem int_t (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] (f : GL (Fin n) (EE k) → ℂ) : ∫ x, f (transposeInverse₃ x) ∂ν = ∫ x, f x ∂ν := by
  conv_rhs => rw [← mpM ν]
  exact (integral_map_equiv tM f).symm

theorem lint_t (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] (f : GL (Fin n) (EE k) → ℝ≥0∞) : ∫⁻ x, f (transposeInverse₃ x) ∂ν = ∫⁻ x, f x ∂ν := by
  conv_rhs => rw [← mpM ν]
  exact (lintegral_map_equiv f tM).symm

theorem jE_inverseTranspose (hc : St_cmp) (x : GL (Fin n) (EE k)) : (jE (transposeInverse₃ x) : G k n) = transposeInverse₃ (jE x) := by
  refine (hc k n).ext _ _ ?_ fun v => ?_
  · rw [((hc k n).jE _).1]
    show _ = GeneralLinearGroup.map pinf (transposeInverse₃ (jE x))
    rw [map_transposeInv_eq]
    show _ = transposeInverse₃ (glInfiniteComponent (jE x))
    rw [((hc k n).jE _).1]
  · rw [((hc k n).jE _).2 v]
    show _ = GeneralLinearGroup.map (pv v) (transposeInverse₃ (jE x))
    rw [map_transposeInv_eq]
    show _ = transposeInverse₃ (gv v (jE x))
    rw [((hc k n).jE _).2 v, transposeInv_one_eq]

theorem cv (hc : St_cmp) (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] (κ : GL (Fin n) (EE k) → ℂ) (F : G k n → ℂ) :
    cvE ν κ F ∘ transposeInverse₃ = cvE ν (κ ∘ transposeInverse₃) (F ∘ transposeInverse₃) := by
  funext g
  show ∫ x, F (transposeInverse₃ g * jE x) * κ x ∂ν = ∫ x, F (transposeInverse₃ (g * jE x)) * κ (transposeInverse₃ x) ∂ν
  rw [← int_t ν]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show F (transposeInverse₃ g * jE (transposeInverse₃ x)) * κ (transposeInverse₃ x) = F (transposeInverse₃ (g * jE x)) * κ (transposeInverse₃ x)
  rw [jE_inverseTranspose hc, invTranspose_map_mul]

theorem tr_le (A : Matrix (Fin n) (Fin n) (EE k)) : ‖Aᵀ‖ ≤ n * ‖A‖ := by
  have h : ‖Aᵀ‖₊ ≤ n * ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def Aᵀ]
    refine Finset.sup_le fun i _ => ?_
    have : ∀ j ∈ Finset.univ, ‖Aᵀ i j‖₊ ≤ ‖A‖₊ := fun j _ => by
      rw [Matrix.linfty_opNNNorm_def A]
      refine le_trans ?_ (Finset.le_sup (f := fun a => ∑ b, ‖A a b‖₊) (Finset.mem_univ j))
      exact Finset.single_le_sum (f := fun b => ‖A j b‖₊) (fun _ _ => zero_le) (Finset.mem_univ i)
    refine (Finset.sum_le_sum this).trans ?_
    simp
  exact_mod_cast h

theorem matrixSize_nonneg₃ (x : GL (Fin n) (EE k)) : 0 ≤ nm x := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem matrixSize_mul_le₃ (a b : GL (Fin n) (EE k)) : nm (a * b) ≤ nm a * nm b := by
  show ‖a.val * b.val‖ + ‖b.inv * a.inv‖ ≤ (‖a.val‖ + ‖a.inv‖) * (‖b.val‖ + ‖b.inv‖)
  have h1 := norm_mul_le a.val b.val
  have h2 := norm_mul_le b.inv a.inv
  nlinarith [norm_nonneg a.val, norm_nonneg b.val, norm_nonneg a.inv, norm_nonneg b.inv,
    mul_nonneg (norm_nonneg a.val) (norm_nonneg b.inv), mul_nonneg (norm_nonneg a.inv) (norm_nonneg b.val)]

theorem matrixSize_pow_le (y : GL (Fin n) (EE k)) (j : ℕ) : nm (y ^ j) ≤ nm (1 : GL (Fin n) (EE k)) * nm y ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← mul_assoc]
    exact (matrixSize_mul_le₃ _ _).trans (mul_le_mul_of_nonneg_right ih (matrixSize_nonneg₃ y))

theorem matrixSize_inverseTranspose_le (x : GL (Fin n) (EE k)) : nm (transposeInverse₃ x) ≤ n * nm x := by
  show ‖x.invᵀ‖ + ‖x.valᵀ‖ ≤ n * (‖x.val‖ + ‖x.inv‖)
  linarith [tr_le x.inv, tr_le x.val]

theorem measurable_nm : Measurable (nm : GL (Fin n) (EE k) → ℝ) := by
  have : Continuous (nm : GL (Fin n) (EE k) → ℝ) :=
    (continuous_norm.comp Units.continuous_val).add (continuous_norm.comp Units.continuous_coe_inv)
  exact this.measurable

theorem half {y : GL (Fin n) (EE k)} (h : ‖y.val - 1‖ ≤ 1 / 2) :
    ‖y.inv‖ ≤ 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ ∧ ‖y.val‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2 ∧
      ‖y.inv - 1‖ ≤ 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ * ‖y.val - 1‖ := by
  have e : y.inv - 1 = -(y.inv * (y.val - 1)) := by rw [mul_sub, y.inv_val, mul_one]; abel
  have h1 : ‖y.inv - 1‖ ≤ ‖y.inv‖ * ‖y.val - 1‖ := by rw [e, norm_neg]; exact norm_mul_le _ _
  have h2 : ‖y.inv‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + ‖y.inv - 1‖ := by
    have := norm_add_le (1 : Matrix (Fin n) (Fin n) (EE k)) (y.inv - 1)
    rwa [add_sub_cancel] at this
  have h3 : ‖y.val‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + ‖y.val - 1‖ := by
    have := norm_add_le (1 : Matrix (Fin n) (Fin n) (EE k)) (y.val - 1)
    rwa [add_sub_cancel] at this
  have h4 : ‖y.inv‖ * ‖y.val - 1‖ ≤ ‖y.inv‖ * (1 / 2) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have h5 : ‖y.inv‖ ≤ 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ := by linarith
  exact ⟨h5, by linarith, h1.trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))⟩

end GeneralLinearForms.Proofs₂.KernelInverseTranspose
