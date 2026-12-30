import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.OrderOfZero.Local
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Convolution.LebesgueMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.SelfDualReal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanConvolutionFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (IGc_iff_integrable_cw)
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupNorm_ge_one Bn_bn_self groupNorm_continuous)

variable {n : ℕ}

theorem igc_mul_bn_pow_of_le {κ₁ : GL (Fin n) ℝ → ℂ} (hκ : Measurable κ₁) {r r' : ℕ} (hr : r' ≤ r) (hI : IGc volume (fun x => κ₁ x * (bn x ^ r : ℝ))) :
    IGc volume (fun x => κ₁ x * (bn x ^ r' : ℝ)) := by
  rw [IGc_iff_integrable_cw] at hI ⊢
  have hm : Measurable fun x : GL (Fin n) ℝ => κ₁ x * ((bn x ^ r' : ℝ) : ℂ) :=
    hκ.mul (Complex.measurable_ofReal.comp (groupNorm_continuous.pow r').measurable)
  refine hI.mono (GeneralLinearForms.Proofs₂.ConvolutionAtOnePlace.measurable_cw hm).aestronglyMeasurable (Eventually.of_forall fun h => ?_)
  unfold SmoothVectorIntegrals.cw
  rw [norm_div, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
  have h1 := groupNorm_ge_one h
  have h0 : (0 : ℝ) ≤ bn h := zero_le_one.trans h1
  rw [Real.norm_of_nonneg (pow_nonneg h0 _), Real.norm_of_nonneg (pow_nonneg h0 _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hr) (norm_nonneg _)) (norm_nonneg _)

theorem w_bd {c : ℝ} {W : GL (Fin n) ℝ → ℂ} (h : IsWhittakerTypeWithGauges c W) : ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖W x‖ ≤ C * bn x ^ r := by
  obtain ⟨_, _, r, B, M, hB⟩ := h
  refine ⟨M 0, |B 0|, abs_nonneg _, fun x => ?_⟩
  have h1 := hB x (bn x) (groupNorm_ge_one x) (Bn_bn_self x) 0 1 (fun _ => 1) 1 (fun a b _ => by simp [Matrix.one_apply]) (by simp [IsUnitaryGL])
  have e : (dg fun _ : Fin n => (1 : ℝˣ)) = 1 := by
    ext i j; simp [dg, Matrix.one_apply]
  have e2 : hgt (fun _ : Fin n => (1 : ℝˣ)) = 1 := by simp [hgt]
  simp only [e, e2, one_mul, mul_one, pow_zero, ite_self, Finset.prod_const_one, one_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (zero_le_one.trans (groupNorm_ge_one x)) _))

theorem w_bd_all {ι : Type} [Fintype ι] {c : ℝ} {w : ι → GL (Fin n) ℝ → ℂ} (h : ∀ i, IsWhittakerTypeWithGauges c (w i)) : ∃ (r : ℕ) (C : ℝ), ∀ i x, ‖w i x‖ ≤ C * bn x ^ r := by
  choose r C hC hb using fun i => w_bd (h i)
  refine ⟨∑ i, r i, ∑ i, C i, fun i x => (hb i x).trans ?_⟩
  have h1 := groupNorm_ge_one x
  exact mul_le_mul (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)) (pow_le_pow_right₀ h1 (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)))
    (pow_nonneg (zero_le_one.trans h1) _) (Finset.sum_nonneg fun j _ => hC j)

theorem wcc_comp_mul_right {c : ℝ} {W : GL (Fin n) ℝ → ℂ} (h : WCc c W) (x₀ : GL (Fin n) ℝ) : WCc c fun g => W (g * x₀) := by
  obtain ⟨⟨h1, e, he⟩, ω, hω⟩ := h
  exact ⟨⟨GeneralLinearForms.Proofs₂.LocalOrderOfZero.wt_tr h1 x₀, e, fun z g => by simpa only [mul_assoc] using he z (g * x₀)⟩, ω, fun z g => by simpa only [mul_assoc] using hω z (g * x₀)⟩

theorem fourierCoeff_comp_mul_right {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (c : k) (φ : G k n → ℂ) (y : G k n) (j : ℕ) :
    coF c (fun x => φ (x * y)) j = fun g => coF c φ j (g * y) := by
  induction j with
  | zero => rfl
  | succ j ih => funext g; simp only [coF, ih, step, mul_assoc]

theorem coeff_comp_mul_right {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (c : k) (p : ℕ) (φ : G k n → ℂ) (y g : G k n) :
    co c p (fun x => φ (x * y)) g = co c p φ (g * y) := by
  unfold co; rw [fourierCoeff_comp_mul_right]

end GeneralLinearForms.Proofs₂.ArchimedeanConvolutionFactor
