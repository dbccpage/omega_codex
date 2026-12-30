import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.MatrixCoefficients
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.ArchimedeanHeight
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergPoles.ConjugateCharacters
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Gauges
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.I
namespace ConvolvedKernels
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
open ArchimedeanWhittakerTheory (ht IsPolynomiallyBounded Sect RightConvolution₃)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] [SFinite ν]
def cv (ν : Measure (ArchimedeanGL₃ K m)) (κ A : ArchimedeanGL₃ K m → ℂ) (z : ArchimedeanGL₃ K m) : ℂ := ∫ y, κ y * A (y⁻¹ * z) ∂ν
theorem hmp : MeasurePreserving (fun q : ArchimedeanGL₃ K m × ArchimedeanGL₃ K m => (q.1, q.1 * q.2)) (ν.prod ν) (ν.prod ν) :=
  measurePreserving_prod_mul ν ν
variable {κ A : ArchimedeanGL₃ K m → ℂ}
theorem m1 (hκ : Measurable κ) (hA : Continuous A) :
    Measurable fun q : ArchimedeanGL₃ K m × ArchimedeanGL₃ K m => κ q.1 * A (q.1⁻¹ * q.2) :=
  (hκ.comp measurable_fst).mul (hA.comp ((continuous_fst.inv).mul continuous_snd)).measurable
theorem fubini_integral_convolution_mul (hκ : Measurable κ) (hA : Continuous A) {F : ArchimedeanGL₃ K m → ℂ} (hF : Continuous F)
    (hi : Integrable (fun q : ArchimedeanGL₃ K m × ArchimedeanGL₃ K m => κ q.1 * A q.2 * F (q.1 * q.2)) (ν.prod ν)) :
    ∫ z, cv ν κ A z * F z ∂ν = ∫ y, κ y * ∫ x, A x * F (y * x) ∂ν ∂ν := by
  have hm : Measurable fun q : ArchimedeanGL₃ K m × ArchimedeanGL₃ K m => κ q.1 * A (q.1⁻¹ * q.2) * F q.2 :=
    (m1 hκ hA).mul (hF.comp continuous_snd).measurable
  have hP : Integrable (fun q : ArchimedeanGL₃ K m × ArchimedeanGL₃ K m => κ q.1 * A (q.1⁻¹ * q.2) * F q.2) (ν.prod ν) := by
    refine (hmp.integrable_comp hm.aestronglyMeasurable).1 ?_
    convert hi using 1
    funext q
    simp
  simp only [cv, ← integral_mul_const]
  rw [integral_integral_swap (f := fun z y => κ y * A (y⁻¹ * z) * F z) (by
    exact hP.swap)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  show ∫ x, κ y * A (y⁻¹ * x) * F x ∂ν = κ y * ∫ x, A x * F (y * x) ∂ν
  rw [← integral_mul_left_eq_self _ y, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [mul_assoc]
theorem P_int {r : ℕ} (h1 : Integrable (fun x => ‖κ x‖ * ht x ^ r) ν) (h2 : Integrable (fun x => ‖A x‖ * ht x ^ r) ν) :
    Integrable (fun q : ArchimedeanGL₃ K m × ArchimedeanGL₃ K m => (‖κ q.1‖ * ht q.1 ^ r) * (‖A q.2‖ * ht q.2 ^ r)) (ν.prod ν) :=
  h1.mul_prod h2
theorem height_mul_pow_le (x y : ArchimedeanGL₃ K m) (r : ℕ) : ht (x * y) ^ r ≤ ht x ^ r * ht y ^ r := by
  rw [← mul_pow]; exact pow_le_pow_left₀ (ArchimedeanWhittakerTheory.ht_pos _).le (ArchimedeanWhittakerTheory.ht_mul x y) r
theorem Q_int (hκ : Measurable κ) (hA : Continuous A) {r : ℕ} (h1 : Integrable (fun x => ‖κ x‖ * ht x ^ r) ν)
    (h2 : Integrable (fun x => ‖A x‖ * ht x ^ r) ν) :
    Integrable (fun q : ArchimedeanGL₃ K m × ArchimedeanGL₃ K m => ‖κ q.1‖ * ‖A (q.1⁻¹ * q.2)‖ * ht q.2 ^ r) (ν.prod ν) := by
  have hm : Measurable fun q : ArchimedeanGL₃ K m × ArchimedeanGL₃ K m => ‖κ q.1‖ * ‖A (q.1⁻¹ * q.2)‖ * ht q.2 ^ r :=
    ((hκ.comp measurable_fst).norm.mul (hA.comp ((continuous_fst.inv).mul continuous_snd)).norm.measurable).mul
      ((ArchimedeanWhittakerTheory.ht_cont.comp continuous_snd).pow r).measurable
  refine (hmp.integrable_comp hm.aestronglyMeasurable).1 ?_
  refine (P_int h1 h2).mono' (((hm.comp (measurable_fst.prodMk (measurable_fst.mul measurable_snd))).aestronglyMeasurable)) (.of_forall fun q => ?_)
  simp only [Function.comp, inv_mul_cancel_left]
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg (ArchimedeanWhittakerTheory.ht_pos _).le r))]
  calc ‖κ q.1‖ * ‖A q.2‖ * ht (q.1 * q.2) ^ r ≤ ‖κ q.1‖ * ‖A q.2‖ * (ht q.1 ^ r * ht q.2 ^ r) :=
        mul_le_mul_of_nonneg_left (height_mul_pow_le _ _ r) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring
theorem measurable_cv (hκ : Measurable κ) (hA : Continuous A) : Measurable (cv ν κ A) :=
  ((m1 hκ hA).stronglyMeasurable.integral_prod_left' (μ := ν)).measurable
theorem integrable_norm_cv_mul_ht_pow (hκ : Measurable κ) (hA : Continuous A) {r : ℕ} (h1 : Integrable (fun x => ‖κ x‖ * ht x ^ r) ν)
    (h2 : Integrable (fun x => ‖A x‖ * ht x ^ r) ν) : Integrable (fun z => ‖cv ν κ A z‖ * ht z ^ r) ν := by
  have R := (Q_int hκ hA h1 h2).integral_prod_right
  refine R.mono' ((measurable_cv hκ hA).norm.mul ((ArchimedeanWhittakerTheory.ht_cont.pow r).measurable)).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (ArchimedeanWhittakerTheory.ht_pos _).le r))]
  show _ ≤ ∫ x, ‖κ x‖ * ‖A (x⁻¹ * z)‖ * ht z ^ r ∂ν
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ((norm_integral_le_integral_norm _).trans (le_of_eq ?_)) (pow_nonneg (ArchimedeanWhittakerTheory.ht_pos _).le r)
  simp only [norm_mul]
theorem integrable_convolution_kernel (hκ : Measurable κ) (hA : Continuous A) {r : ℕ} (h1 : Integrable (fun x => ‖κ x‖ * ht x ^ 0) ν)
    (h2 : Integrable (fun x => ‖A x‖ * ht x ^ 0) ν) : Integrable (cv ν κ A) ν := by
  have := integrable_norm_cv_mul_ht_pow hκ hA h1 h2
  simp only [pow_zero, mul_one] at this
  exact (integrable_norm_iff (measurable_cv hκ hA).aestronglyMeasurable).1 this
theorem rk_conv (hκ : Measurable κ) (hA : Continuous A) {F : ArchimedeanGL₃ K m → ℂ} (hF : Continuous F) {C : ℝ} {r : ℕ}
    (hb : ∀ z, ‖F z‖ ≤ C * ht z ^ r) (h1 : Integrable (fun x => ‖κ x‖ * ht x ^ r) ν)
    (h2 : Integrable (fun x => ‖A x‖ * ht x ^ r) ν) (g : ArchimedeanGL₃ K m) :
    RightConvolution₃ ν (cv ν κ A) F g = RightConvolution₃ ν κ (RightConvolution₃ ν A F) g := by
  have c0 := C_nonneg hb
  have hi : Integrable (fun q : ArchimedeanGL₃ K m × ArchimedeanGL₃ K m => κ q.1 * A q.2 * F (g * (q.1 * q.2))) (ν.prod ν) := by
    refine ((P_int h1 h2).const_mul (C * ht g ^ r)).mono' ?_ (.of_forall fun q => ?_)
    · exact (((hκ.comp measurable_fst).mul (hA.comp continuous_snd).measurable).mul
        (hF.comp (continuous_const.mul (continuous_fst.mul continuous_snd))).measurable).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      have b2 : ht (g * (q.1 * q.2)) ^ r ≤ ht g ^ r * (ht q.1 ^ r * ht q.2 ^ r) :=
        (height_mul_pow_le _ _ _).trans (mul_le_mul_of_nonneg_left (height_mul_pow_le _ _ _) (pow_nonneg (ArchimedeanWhittakerTheory.ht_pos _).le r))
      calc ‖κ q.1‖ * ‖A q.2‖ * ‖F (g * (q.1 * q.2))‖ ≤ ‖κ q.1‖ * ‖A q.2‖ * (C * (ht g ^ r * (ht q.1 ^ r * ht q.2 ^ r))) :=
            mul_le_mul_of_nonneg_left ((hb _).trans (mul_le_mul_of_nonneg_left b2 c0)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring
  have := fubini_integral_convolution_mul hκ hA (hF.comp (continuous_const.mul continuous_id)) hi
  simp only [RightConvolution₃, Function.comp, mul_assoc] at this ⊢
  exact this
theorem exists_height_pow_bound_of_section {e l μ} {f : ArchimedeanGL₃ K m → ℂ} (hf : Sect e l μ f) : ∃ (C : ℝ) (r : ℕ), ∀ g, ‖f g‖ ≤ C * ht g ^ r := by
  obtain ⟨B, N, B0, h⟩ := ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals.sect_bd hf
  obtain ⟨C, C1, hC⟩ := ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals.exists_ok_mul_ht (K := K) (m := m)
  exact ⟨B * C ^ N, N, fun g => (h _ g (one_le_mul_of_one_le_of_one_le C1 (ArchimedeanWhittakerTheory.one_le_ht g)) (hC g)).trans
    (le_of_eq (by rw [mul_pow]; ring))⟩
end ConvolvedKernels
end CyclicBaseChange.I
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.I
namespace ConvolvedKernels
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
open ArchimedeanWhittakerTheory (ht IsPolynomiallyBounded Sect RightConvolution₃ ArchimedeanMaximalCompact kI μK)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] [SFinite ν]
set_option maxHeartbeats 1000000 in
theorem core {π : Cusp K (Fin m)} {e l μ} {φ : G K m → ℂ} {f₀ : ArchimedeanGL₃ K m → ℂ} {a : ArchimedeanMatrixAlgebra₂ K m → ℂ} {w : ArchimedeanGL₃ K m → ℂ}
    {W : ∀ v : Pl K, AutomorphicComparison.GLv (Fin m) v → ℂ} {M : Measure (G1 K (Fin m))} (hφ : IsSmoothBoundedCuspidal φ) (hf : Sect e l μ f₀)
    (ha : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) m).Test a) (hwc : Continuous w) (hw0 : w ≠ 0) (hfac : Fac false π w) (hW1 : ∀ v, W v 1 = 1)
    (hrep : ∀ g α, ∫ x, a (rI x) * PartialWhittakerCoefficient (χb K false) 1 φ (g * x, α) ∂ν = pW w W (g, α)) (hM : IsFiniteMeasure M)
    (hη : ∀ κ : ArchimedeanGL₃ K m → ℂ, Integrable κ ν → (∃ y : G K m, ∫ x, κ x * φ (y * (x, 1)) ∂ν ≠ 0) →
      ∃ (η : G1 K (Fin m) → ℂ) (F₀ : ArchimedeanMaximalCompact K m → ℂ), Integrable η M ∧ Continuous F₀ ∧
        (∀ g, ∫ y, φ (y.1 * (g, 1)) * η y ∂M = ∫ k, F₀ k * f₀ (kI k * g) ∂μK K m) ∧
        ∫ y, (∫ x, κ x * φ (y.1 * (x, 1)) ∂ν) * η y ∂M ≠ 0) :
    ∃ (f w' : ArchimedeanGL₃ K m → ℂ) (B : ℝ), Sect e l μ f ∧ Continuous w' ∧ (∀ g, ‖w' g‖ ≤ B) ∧ ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant false w' ∧ w' ≠ 0 ∧ Fac false π w' ∧
      ∀ κ : ArchimedeanGL₃ K m → ℂ, Measurable κ → (∀ r : ℕ, Integrable (fun x => ‖κ x‖ * ht x ^ r) ν) → RightConvolution₃ ν κ f = 0 → RightConvolution₃ ν κ w' = 0 := by
  obtain ⟨B₀, hB0⟩ := hφ.bd 0
  have hB : ∀ g, ‖φ g‖ ≤ B₀ := A1.RightDerivativesBounded.norm hB0
  obtain ⟨c1, c2, c3, c4⟩ := whittaker_WK_norm_le hφ hB (1 : GF K m)
  have hw : ∀ g, w g = ∫ x, a (rI x) * PartialWhittakerCoefficient (χb K false) 1 φ (g * x, 1) ∂ν := fun g => by
    have := hrep g 1
    simp only [pW, map_one, hW1, finprod_one, mul_one] at this
    exact this.symm
  have A2 := testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha
  have cA : Continuous fun x : ArchimedeanGL₃ K m => a (rI x) := ha.cont
  have i0 : Integrable (fun x => ‖a (rI x)‖) ν := by simpa using (A2 0).2
  refine ⟨RightConvolution₃ ν (fun x => a (rI x)) f₀, w, (∫ x, ‖a (rI x)‖ ∂ν) * B₀, ArchimedeanWhittakerTheory.Coef.section_smoothing ν hf ha, hwc, fun g => ?_, fun u hu g => ?_,
    hw0, hfac, fun κ hκ hmom H => ?_⟩
  · rw [hw, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (i0.mul_const B₀) (.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (c4 _) (norm_nonneg _))
  · rw [hw, hw, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have := c3 u hu (g * x)
    simp only [mul_assoc] at this ⊢
    rw [this]; ring
  obtain ⟨C, r, hC⟩ := exists_height_pow_bound_of_section hf
  set κ' := cv ν κ fun x : ArchimedeanGL₃ K m => a (rI x) with hκ'
  have ci : Integrable κ' ν := integrable_convolution_kernel (r := 0) hκ cA (hmom 0) (A2 0).2
  have z1 : ∀ g, RightConvolution₃ ν κ' f₀ g = 0 := fun g => by
    rw [hκ', rk_conv hκ cA hf.1 hC (hmom r) (A2 r).2]
    exact congrFun H g
  have z2 : psK ν κ' φ = 0 := by
    by_contra hc
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hc
    obtain ⟨η, F₀, hηi, hF₀, hcη, hne⟩ := hη κ' ci ⟨y, hy⟩
    apply hne
    have e1 : ∫ y, psK ν κ' φ y.1 * η y ∂M = ∫ x, κ' x * cF F₀ f₀ x ∂ν := by
      rw [fubini_kernel_convolution ci hφ.cont hB M continuous_subtype_val.measurable hηi]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [cF, ← hcη, ← integral_const_mul, mul_assoc]
    obtain ⟨B0, hb⟩ := F0_bd hF₀
    obtain ⟨Kb, hKb⟩ := exists_ht_kI_bound (K := K) (m := m)
    have e2 := fubini_kernel_maximalCompact (ν := ν) (k := fun _ => κ') ((measurable_cv hκ cA).comp measurable_snd) hF₀ hb hKb hf.1 hC 1
      (integrable_norm_cv_mul_ht_pow hκ cA (hmom r) (A2 r).2)
    refine e1.trans (e2.trans ?_)
    simp [z1]
  funext g
  have ew : w = RightConvolution₃ ν (fun x => a (rI x)) fun x => PartialWhittakerCoefficient (χb K false) 1 φ (x, 1) := funext hw
  rw [ew, ← rk_conv (C := B₀) (r := 0) hκ cA c1 (fun z => by simpa using c4 z) (hmom 0) (A2 0).2]
  have := whittaker_kernelSmoothing_eq_integral (L2.ps_χb false) ci hφ.cont hB 1 (g, 1)
  rw [z2] at this
  simp only [Prod.mk_mul_mk, mul_one] at this
  show ∫ x, κ' x * PartialWhittakerCoefficient (χb K false) 1 φ (g * x, 1) ∂ν = 0
  rw [← this]
  simp [PartialWhittakerCoefficient]
end ConvolvedKernels
end CyclicBaseChange.I
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.I
namespace ConvolvedKernels
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters RankinSelbergTheory.PoleAnalysis ArchimedeanUnfolding₂
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (UniT supA IntegralGLSubgroup)
open ArchimedeanWhittakerTheory (ht IsPolynomiallyBounded Sect RightConvolution₃)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem adm_flip' {π : Cusp K (Fin m)} {W} (h : Adm true π W) : Adm false π (W2 W) := by
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨Λ, hΛ, y, e⟩ := h.1 v
    let ε : GLv (Fin m) v := eG _ m
    have sq : ε * ε = 1 := eG_mul_self_eq_one
    refine ⟨Λ ∘ₗ (π.loc v).π ε, fun u hu z => ?_, (π.loc v).π ε y, ?_⟩
    · have := hΛ (ε * u * ε) (conj_uni hu) ((π.loc v).π ε z)
      have e2 : (π.loc v).π (ε * u * ε) ((π.loc v).π ε z) = (π.loc v).π ε ((π.loc v).π u z) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_assoc, sq, mul_one, map_mul, Module.End.mul_apply]
      rw [e2, superdiagonalSum_conj_alternatingSign] at this
      simp only [LinearMap.comp_apply]
      rw [this]
      simp [ψb, AddChar.inv_apply]
    · funext g
      simp only [W2, e, LinearMap.comp_apply]
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  · filter_upwards [h.2, eventually_localComponent_mem_integral₂ (RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters.E K m).2] with v ⟨a, b⟩ c
    rw [component_alternatingSignMatrix] at c
    have sq : (eG (AdelicSymplecticBasics.Fv K v) m) * (eG (AdelicSymplecticBasics.Fv K v) m) = 1 := eG_mul_self_eq_one
    refine ⟨by rw [W2, mul_one, sq, a], fun k hk g => ?_⟩
    have : eG (AdelicSymplecticBasics.Fv K v) m * (g * k) * eG (AdelicSymplecticBasics.Fv K v) m =
        (eG (AdelicSymplecticBasics.Fv K v) m * g * eG (AdelicSymplecticBasics.Fv K v) m) * (eG (AdelicSymplecticBasics.Fv K v) m * k * eG (AdelicSymplecticBasics.Fv K v) m) := by
      calc _ = eG (AdelicSymplecticBasics.Fv K v) m * g * 1 * k * eG (AdelicSymplecticBasics.Fv K v) m := by simp only [mul_one, mul_assoc]
        _ = _ := by rw [← sq]; simp only [mul_assoc]
    rw [W2, W2, this, b _ (mul_mem (mul_mem c hk) c)]
theorem fac_flip {π : Cusp K (Fin m)} {w : ArchimedeanGL₃ K m → ℂ} (h : Fac false π w) :
    Fac true π fun g => w ((RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters.E K m).1 * g * (RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters.E K m).1) := fun W' a => by
  obtain ⟨φ, m', hφ, e⟩ := h (W2 W') (adm_flip' a)
  refine ⟨SymplecticTransfer.rt (RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters.E K m) φ, π.rinv _ _ m', L2.smoothCuspidal_rightTranslate hφ _, funext fun g => ?_⟩
  have h1 := WK_inv_rt_E_eq_WK_conj hφ.toAu (L2.ps_χb false) g
  rw [← L2.χb_not] at h1
  refine h1.trans ?_
  rw [e, pW, pW]
  congr 1
  refine finprod_congr fun v => ?_
  simp only [Prod.snd_mul, map_mul, component_alternatingSignMatrix, W2]
  congr 1
  have sq : (eG (AdelicSymplecticBasics.Fv K v) m) * (eG (AdelicSymplecticBasics.Fv K v) m) = 1 := eG_mul_self_eq_one
  calc _ = (eG (AdelicSymplecticBasics.Fv K v) m * eG (AdelicSymplecticBasics.Fv K v) m) * cp v g.2 * (eG (AdelicSymplecticBasics.Fv K v) m * eG (AdelicSymplecticBasics.Fv K v) m) := by simp only [mul_assoc]
    _ = _ := by rw [sq]; simp
theorem archimedeanEmbedding_eq_fst : ArchimedeanWhittakerTheory.R.eI K m = (RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters.E K m).1 := by
  have : (toGL (diagonal fun i : Fin m => (-1 : K) ^ i.val)) = eG K m := RootExchange₂.toGL_eq' rfl
  rw [ArchimedeanWhittakerTheory.R.eI, this]; rfl
theorem ee : ArchimedeanWhittakerTheory.R.eI K m * ArchimedeanWhittakerTheory.R.eI K m = 1 := by
  rw [archimedeanEmbedding_eq_fst]; exact congrArg Prod.fst (E_sq (K := K) (m := m))
theorem fac_e {π : Cusp K (Fin m)} {w : ArchimedeanGL₃ K m → ℂ} (h : Fac false π w) : Fac true π fun g => w (ArchimedeanWhittakerTheory.R.eI K m * g) := by
  have := whittaker_closed_rightTranslate (ArchimedeanWhittakerTheory.R.eI K m) (fac_flip h)
  rw [← archimedeanEmbedding_eq_fst] at this
  convert this using 1
  funext g
  simp only [SymplecticTransfer.rt]
  rw [show ArchimedeanWhittakerTheory.R.eI K m * (g * ArchimedeanWhittakerTheory.R.eI K m) * ArchimedeanWhittakerTheory.R.eI K m = ArchimedeanWhittakerTheory.R.eI K m * g * (ArchimedeanWhittakerTheory.R.eI K m * ArchimedeanWhittakerTheory.R.eI K m) by
    simp only [mul_assoc], ee, mul_one]
theorem ne_e {w : ArchimedeanGL₃ K m → ℂ} (h : ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant false w) : ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant true fun g => w (ArchimedeanWhittakerTheory.R.eI K m * g) := fun u hu g => by
  have := h _ (UnitaryWhittaker.ArchimedeanZetaAssembly.unipotent_conj_alternatingSign hu) (ArchimedeanWhittakerTheory.R.eI K m * g)
  rw [UnitaryWhittaker.ArchimedeanZetaAssembly.cb_false_conj_eI_eq_cb_true hu] at this
  rw [← this]
  simp [mul_assoc]
end ConvolvedKernels
end CyclicBaseChange.I
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.I
open AutomorphicRepresentationsGL RankinSelbergTheory
open ArchimedeanWhittakerTheory (ht IsPolynomiallyBounded Sect RightConvolution₃)
theorem coefB : CoefB := by
  intro K _ _ _ n π e u l z ν b hn hu hI hν
  haveI : SFinite ν := inferInstance
  obtain ⟨φ, f, a, w, W, M, hφ, hf, ha, hwc, hw0, hfac, hW1, hrep, hM, hη⟩ := ArchimedeanWhittakerTheory.Coef.coefI K n π e u l z ν hn hu hI hν
  obtain ⟨f', w', B, h1, h2, h3, h4, h5, h6, h7⟩ := ConvolvedKernels.core hφ hf ha hwc hw0 hfac hW1 hrep hM hη
  cases b
  · exact ⟨f', w', h1, h2, ⟨B, 0, fun g => by simpa using h3 g⟩, h4, h5, h6, h7⟩
  · refine ⟨f', fun g => w' (ArchimedeanWhittakerTheory.R.eI K n * g), h1, h2.comp (continuous_const.mul continuous_id),
      ⟨B, 0, fun g => by simpa using h3 _⟩, ConvolvedKernels.ne_e h4, fun h0 => h5 ?_, ConvolvedKernels.fac_e h6, fun κ c1 c2 c3 => ?_⟩
    · funext g
      have := congrFun h0 (ArchimedeanWhittakerTheory.R.eI K n * g)
      simpa [← mul_assoc, ConvolvedKernels.ee] using this
    · funext g
      have := congrFun (h7 κ c1 c2 c3) (ArchimedeanWhittakerTheory.R.eI K n * g)
      simpa [RightConvolution₃, mul_assoc] using this
theorem facOp : FacOp := ConvolvedKernels.facOpP
theorem link (hF : FacOp) (hS : SB) (hI : Irr) (h1 : WhittakerSumOfKFiniteProducts) : Link := ConvolvedKernels.linkP hF hS hI h1
end CyclicBaseChange.I
end
end
