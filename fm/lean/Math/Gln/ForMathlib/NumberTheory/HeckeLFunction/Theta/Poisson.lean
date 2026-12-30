import Gln.ForMathlib.Algebra.RealProducts
import Gln.ForMathlib.NumberTheory.NumberField.IdealCosets
import Gln.ForMathlib.Analysis.Fourier.LatticePoissonSummation
import Gln.ForMathlib.Analysis.SpecialFunctions.GaussianMoments
import Gln.ForMathlib.NumberTheory.HeckeLFunction.Theta.Defs
import Gln.ForMathlib.NumberTheory.NumberField.EuclideanEmbedding

noncomputable section
namespace HeckeLFunction
open NumberField Complex MeasureTheory NumberField.mixedEmbedding.euclidean
open NumberField.InfinitePlace NumberField.mixedEmbedding AlgebraicNumberTheory
open AnalyticNumberTheory HeckeCharacter
open scoped Classical Real ComplexConjugate Nat nonZeroDivisors

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

def localKernel (w : InfinitePlace K) (k : ℤ) (u : ℝ) (z : ℂ) : ℂ :=
  harmonicPoly w k (z * (Real.exp u : ℝ)) * (Real.exp (-(π * w.mult * ‖z‖ ^ 2 * Real.exp (2 * u))) : ℝ)

theorem gaussianKernel_eq_prod_localKernel (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (x : K) :
    gaussianKernel k u x = ∏ w : InfinitePlace K, localKernel w (k w) (u w) (w.embedding x) := by
  simp only [gaussianKernel, localKernel, norm_embedding_eq]

omit [NumberField K] in
theorem continuous_localKernel (w : InfinitePlace K) (k : ℤ) (u : ℝ) : Continuous (localKernel w k u) := by
  unfold localKernel harmonicPoly
  split_ifs <;> fun_prop

omit [NumberField K] in
theorem exists_norm_localKernel_mul_pow_le (w : InfinitePlace K) (k : ℤ) (u : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖localKernel w k u z‖ * (1 + ‖z‖ ^ 2) ^ N ≤ C := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ z, ‖harmonicPoly w k z‖ = ‖z‖ ^ n := by
    unfold harmonicPoly
    split_ifs <;> exact ⟨_, fun z => by rw [norm_pow]; try rw [RCLike.norm_conj]⟩
  set a := π * w.mult * Real.exp (2 * u) with ha
  have hm : (0 : ℝ) < w.mult := by exact_mod_cast mult_pos
  have h0 : 0 < a := by positivity
  refine ⟨Real.exp u ^ n * ((n + N)! / a ^ (n + N) * Real.exp a), by positivity, fun z => ?_⟩
  have e : -(π * w.mult * ‖z‖ ^ 2 * Real.exp (2 * u)) = -(a * ‖z‖ ^ 2) := by rw [ha]; ring
  rw [localKernel, norm_mul, hn, e, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  set r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg _
  have h1 := Real.pow_div_factorial_le_exp (a * (1 + r ^ 2)) (by positivity) (n + N)
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add, ← le_div_iff₀' (by positivity)] at h1
  have h2 : r ^ n ≤ (1 + r ^ 2) ^ n := by gcongr; nlinarith [sq_nonneg (r - 1)]
  calc r ^ n * Real.exp u ^ n * Real.exp (-(a * r ^ 2)) * (1 + r ^ 2) ^ N
      ≤ (1 + r ^ 2) ^ n * Real.exp u ^ n * Real.exp (-(a * r ^ 2)) * (1 + r ^ 2) ^ N := by gcongr
    _ = Real.exp u ^ n * Real.exp (-(a * r ^ 2)) * (1 + r ^ 2) ^ (n + N) := by ring
    _ ≤ Real.exp u ^ n * Real.exp (-(a * r ^ 2)) *
        (Real.exp a * Real.exp (a * r ^ 2) * (n + N)! / a ^ (n + N)) := by gcongr
    _ = _ := by rw [Real.exp_neg]; field_simp

omit [NumberField K] in
theorem fourier_localKernel_of_isReal (w : InfinitePlace K) (hw : w.IsReal) (k : ℤ) (u η : ℝ) :
    ∫ x : ℝ, cexp (((-2 * π * (x * η) : ℝ) : ℂ) * I) * localKernel w k u x =
      (-I) ^ (k.natAbs % 2) * (Real.exp (-(w.mult * u)) : ℝ) * localKernel w (-k) (-u) η := by
  have hm : w.mult = 1 := hw.mult_eq_one
  set c := Real.exp u with hc
  have c0 : 0 < c := Real.exp_pos _
  have e1 : Real.exp (2 * u) = c ^ 2 := by rw [hc, ← Real.exp_nat_mul]; norm_num
  have e2 : Real.exp (2 * -u) = (c ^ 2)⁻¹ := by rw [← e1, ← Real.exp_neg]; ring_nf
  have e3 : Real.exp (-u) = c⁻¹ := Real.exp_neg _
  have ha : 0 < π * c ^ 2 := by positivity
  have e4 : √(π / (π * c ^ 2)) = c⁻¹ := by
    rw [show π / (π * c ^ 2) = c⁻¹ ^ 2 by field_simp, Real.sqrt_sq (by positivity)]
  have cc : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  have pp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have e5 : ((Real.exp (-(π * η ^ 2 * (c ^ 2)⁻¹)) : ℝ) : ℂ) =
      cexp ((-2 * π * η * I) ^ 2 / (4 * ((π * c ^ 2 : ℝ) : ℂ))) := by
    rw [ofReal_exp]; congr 1; push_cast; rw [mul_pow _ I, I_sq]; field_simp; ring
  have e6 : ∀ x : ℝ, ((Real.exp (-(π * x ^ 2 * c ^ 2)) : ℝ) : ℂ) =
      cexp (-((π * c ^ 2 : ℝ) : ℂ) * x ^ 2) := fun x => by
    rw [ofReal_exp]; congr 1; push_cast; ring
  have e7 : ∀ x : ℝ, cexp (((-2 * π * (x * η) : ℝ) : ℂ) * I) = cexp (-2 * π * η * I * x) := fun x => by
    congr 1; push_cast; ring
  simp only [localKernel, harmonicPoly, if_pos hw, hm, Nat.cast_one, mul_one, one_mul, ← hc, e1, e2, e3, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Int.natAbs_neg, e5, e6, e7]
  rcases Nat.mod_two_eq_zero_or_one k.natAbs with h | h
  · simp only [h, pow_zero, one_mul]
    rw [← e4, ← integral_gaussian_mul_cexp ha]
    congr 1; funext x; ring
  · simp only [h, pow_one]
    have h1 := integral_gaussian_mul_self_mul_cexp ha (-2 * π * η * I)
    rw [e4] at h1
    have : ∀ x : ℝ, cexp (-2 * π * η * I * x) * (x * c * cexp (-((π * c ^ 2 : ℝ) : ℂ) * x ^ 2)) =
      c * (cexp (-((π * c ^ 2 : ℝ) : ℂ) * x ^ 2) * x * cexp (-2 * π * η * I * x)) := fun x => by ring
    simp_rw [this]
    rw [integral_const_mul, h1]
    generalize cexp _ = E
    push_cast
    field_simp

omit [NumberField K] in
theorem fourier_localKernel_of_isComplex (w : InfinitePlace K) (hw : w.IsComplex) (k : ℤ) (u : ℝ) (y : ℂ) :
    ∫ z : ℂ, cexp (((-2 * π * (2 * (z * y).re) : ℝ) : ℂ) * I) * localKernel w k u z =
      (-I) ^ k.natAbs * (Real.exp (-(w.mult * u)) : ℝ) * localKernel w (-k) (-u) y * 2⁻¹ := by
  have hm : w.mult = 2 := hw.mult_eq_two
  have hw' : ¬ w.IsReal := not_isReal_iff_isComplex.2 hw
  set c := Real.exp u with hc
  have c0 : 0 < c := Real.exp_pos _
  have e1 : Real.exp (2 * u) = c ^ 2 := by rw [hc, ← Real.exp_nat_mul]; norm_num
  have e2 : Real.exp (2 * -u) = (c ^ 2)⁻¹ := by rw [← e1, ← Real.exp_neg]; ring_nf
  have e2' : Real.exp (-(2 * u)) = (c ^ 2)⁻¹ := by rw [← e1, ← Real.exp_neg]
  have e3 : Real.exp (-u) = c⁻¹ := Real.exp_neg _
  have ha : 0 < 2 * π * c ^ 2 := by positivity
  have cc : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  have pp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have e5 : ((Real.exp (-(π * 2 * ‖y‖ ^ 2 * (c ^ 2)⁻¹)) : ℝ) : ℂ) =
      cexp ((-2 * π * I * y) * (-2 * π * I * conj y) / ((2 * π * c ^ 2 : ℝ) : ℂ)) := by
    rw [ofReal_exp]; congr 1; push_cast
    rw [← Complex.mul_conj', mul_mul_mul_comm (-2 * π * I : ℂ), ← sq, mul_pow _ I, I_sq]; field_simp
  have e6 : ∀ (z p : ℂ), cexp (((-2 * π * (2 * (z * y).re) : ℝ) : ℂ) * I) *
      (p * ((Real.exp (-(π * 2 * ‖z‖ ^ 2 * c ^ 2)) : ℝ) : ℂ)) =
      p * cexp (-((2 * π * c ^ 2 : ℝ) : ℂ) * ‖z‖ ^ 2 + (-2 * π * I * y) * z + (-2 * π * I * conj y) * conj z) := fun z p => by
    rw [ofReal_exp, mul_left_comm, ← Complex.exp_add, ofReal_mul _ (2 * _), ← Complex.add_conj, map_mul]
    congr 2; push_cast; ring
  simp only [localKernel, harmonicPoly, if_neg hw', hm, Nat.cast_ofNat, ← hc, e1, e2, e2', e3, Int.natAbs_neg, e5, e6]
  have key1 : ∫ z : ℂ, (z * c) ^ k.natAbs * cexp (-((2 * π * c ^ 2 : ℝ) : ℂ) * ‖z‖ ^ 2 + (-2 * π * I * y) * z
      + (-2 * π * I * conj y) * conj z) = (-I) ^ k.natAbs * ((c ^ 2)⁻¹ : ℝ) * (conj (y * (c⁻¹ : ℝ)) ^ k.natAbs *
       cexp ((-2 * π * I * y) * (-2 * π * I * conj y) / ((2 * π * c ^ 2 : ℝ) : ℂ))) * 2⁻¹ := by
    simp_rw [mul_pow _ (c : ℂ), mul_comm _ ((c : ℂ) ^ k.natAbs), mul_assoc ((c : ℂ) ^ k.natAbs)]
    rw [integral_const_mul, integral_pow_mul_complexGaussian ha, map_mul, conj_ofReal]
    generalize cexp _ = E
    have : (-2 * π * I * conj y) / ((2 * π * c ^ 2 : ℝ) : ℂ) = c⁻¹ * (-I) * (conj y * (c⁻¹ : ℝ)) := by
      push_cast; field_simp
    rw [this, mul_pow, mul_pow, ofReal_inv, inv_pow]
    generalize (_ * (c : ℂ)⁻¹) ^ k.natAbs = F
    push_cast
    field_simp
  have key2 : ∫ z : ℂ, conj (z * c) ^ k.natAbs * cexp (-((2 * π * c ^ 2 : ℝ) : ℂ) * ‖z‖ ^ 2 + (-2 * π * I * y) * z
      + (-2 * π * I * conj y) * conj z) = (-I) ^ k.natAbs * ((c ^ 2)⁻¹ : ℝ) * ((y * (c⁻¹ : ℝ)) ^ k.natAbs *
       cexp ((-2 * π * I * y) * (-2 * π * I * conj y) / ((2 * π * c ^ 2 : ℝ) : ℂ))) * 2⁻¹ := by
    simp_rw [map_mul _ _ (c : ℂ), conj_ofReal, mul_pow _ (c : ℂ), mul_comm _ ((c : ℂ) ^ k.natAbs),
      mul_assoc ((c : ℂ) ^ k.natAbs)]
    rw [integral_const_mul, integral_conj_pow_mul_complexGaussian ha]
    generalize cexp _ = E
    have : (-2 * π * I * y) / ((2 * π * c ^ 2 : ℝ) : ℂ) = c⁻¹ * (-I) * (y * (c⁻¹ : ℝ)) := by
      push_cast; field_simp
    rw [this, mul_pow, mul_pow, ofReal_inv, inv_pow]
    generalize (_ * (c : ℂ)⁻¹) ^ k.natAbs = F
    push_cast
    field_simp
  rcases lt_trichotomy k 0 with h | h | h
  · simp only [if_neg (not_le.2 h), if_pos (show 0 ≤ -k by omega)]
    exact key2
  · subst h
    simpa using key1
  · simp only [if_pos h.le, if_neg (show ¬ 0 ≤ -k by omega)]
    exact key1

def mixedKernelProd (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (x : mixedSpace K) : ℂ :=
  (∏ w : {w : InfinitePlace K // IsReal w}, localKernel w.1 (k w) (u w) (x.1 w)) *
    ∏ w : {w : InfinitePlace K // IsComplex w}, localKernel w.1 (k w) (u w) (x.2 w)

def euclideanKernel (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (v : euclidean.mixedSpace K) : ℂ :=
  mixedKernelProd k u (toMixed K v)

theorem mixedKernelProd_mixedEmbedding (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (x : K) :
    mixedKernelProd k u (mixedEmbedding K x) = gaussianKernel k u x := by
  rw [mixedKernelProd, gaussianKernel_eq_prod_localKernel, prod_eq_prod_mul_prod]
  simp only [mixedEmbedding_apply_isReal, mixedEmbedding_apply_isComplex, embedding_of_isReal_apply]

theorem euclideanKernel_euclideanEmbedding (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (x : K) :
    euclideanKernel k u (euclideanEmbedding K x) = gaussianKernel k u x := by
  rw [euclideanKernel, toMixed_euclideanEmbedding, mixedKernelProd_mixedEmbedding]

theorem continuous_euclideanKernel (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) : Continuous (euclideanKernel k u) := by
  have : Continuous (mixedKernelProd k u) := by
    unfold mixedKernelProd
    refine (continuous_finsetProd _ fun w _ => (continuous_localKernel _ _ _).comp ?_).mul
      (continuous_finsetProd _ fun w _ => (continuous_localKernel _ _ _).comp ?_) <;> fun_prop
  exact this.comp (toMixed K).continuous

theorem one_add_sum_le_prod_one_add {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ => hf i
    have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + f a by linarith [hf a])
    nlinarith [mul_nonneg (hf a) h1]

theorem norm_prod_mul_one_add_sum_pow_le {ι : Type} [Fintype ι] (f : ι → ℂ) (z : ι → ℂ) (C : ι → ℝ) (N : ℕ)
    (h : ∀ i, ‖f i‖ * (1 + ‖z i‖ ^ 2) ^ N ≤ C i) :
    ‖∏ i, f i‖ * (1 + ∑ i, ‖z i‖ ^ 2) ^ N ≤ ∏ i, C i := by
  calc _ ≤ ‖∏ i, f i‖ * (∏ i, (1 + ‖z i‖ ^ 2)) ^ N := by
        gcongr; exact one_add_sum_le_prod_one_add _ _ fun i => by positivity
    _ = ∏ i, ‖f i‖ * (1 + ‖z i‖ ^ 2) ^ N := by
        rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    _ ≤ _ := prod_le_prod_of_nonneg (fun i _ => by positivity) fun i _ => h i

theorem euclideanKernel_decay (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (N : ℕ) :
    ∃ C : ℝ, ∀ v, ‖euclideanKernel k u v‖ ≤ C * (1 + ‖v‖) ^ (-(N : ℝ)) := by
  choose C C0 hC using fun w => exists_norm_localKernel_mul_pow_le w (k w) (u w) N
  refine ⟨2 ^ N * ((∏ w : {w : InfinitePlace K // IsReal w}, C w) *
    ∏ w : {w : InfinitePlace K // IsComplex w}, C w), fun v => ?_⟩
  have h1 := norm_prod_mul_one_add_sum_pow_le (fun w : {w : InfinitePlace K // IsReal w} => localKernel w.1 (k w) (u w) ((toMixed K v).1 w))
    (fun w => (toMixed K v).1 w) (fun w => C w) N fun w => hC _ _
  have h2 := norm_prod_mul_one_add_sum_pow_le (fun w : {w : InfinitePlace K // IsComplex w} => localKernel w.1 (k w) (u w) ((toMixed K v).2 w))
    (fun w => (toMixed K v).2 w) (fun w => C w) N fun w => hC _ _
  have h3 := norm_sq_euclideanMixedSpace v
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    euclideanKernel, mixedKernelProd, norm_mul]
  have hA : 0 ≤ ∑ w, ‖(((toMixed K v).1 w : ℝ) : ℂ)‖ ^ 2 := by positivity
  have hB : 0 ≤ ∑ w, ‖(toMixed K v).2 w‖ ^ 2 := by positivity
  generalize ∑ w, ‖(((toMixed K v).1 w : ℝ) : ℂ)‖ ^ 2 = A at *
  generalize ∑ w, ‖(toMixed K v).2 w‖ ^ 2 = B at *
  have h4 : 1 + ‖v‖ ≤ 2 * ((1 + A) * (1 + B)) := by
    nlinarith [sq_nonneg (‖v‖ - 1), mul_nonneg hA hB]
  have h5 := mul_le_mul h1 h2 (by positivity) (Finset.prod_nonneg fun w _ => C0 _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 N) (by positivity))
    (le_of_eq ?_)
  rw [mul_pow, mul_pow]; ring

theorem fourier_euclideanKernel (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (y : K) :
    FourierTransform.fourier (euclideanKernel k u) (dualEuclideanEmbedding K y) =
      (-I) ^ (∑ w : InfinitePlace K, (⟨k, 0⟩ : InfinityType K).degree w) *
        (Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * u w) : ℝ) * 2⁻¹ ^ nrComplexPlaces K *
        gaussianKernel (-k) (-u) y := by
  let f1 : (w : {w : InfinitePlace K // IsReal w}) → ℝ → ℂ := fun w x =>
    cexp (((-2 * π * (x * (mixedEmbedding K y).1 w) : ℝ) : ℂ) * I) * localKernel w.1 (k w) (u w) x
  let f2 : (w : {w : InfinitePlace K // IsComplex w}) → ℂ → ℂ := fun w z =>
    cexp (((-2 * π * (2 * (z * (mixedEmbedding K y).2 w).re) : ℝ) : ℂ) * I) * localKernel w.1 (k w) (u w) z
  let G : mixedSpace K → ℂ := fun x => (∏ w, f1 w (x.1 w)) * ∏ w, f2 w (x.2 w)
  have h1 : ∀ v, cexp (((-2 * π * inner ℝ v (dualEuclideanEmbedding K y) : ℝ) : ℂ) * I) • euclideanKernel k u v = G (toMixed K v) := by
    intro v
    simp only [G, f1, f2, euclideanKernel, mixedKernelProd, inner_dualEuclideanEmbedding, Finset.prod_mul_distrib, ← Complex.exp_sum, smul_eq_mul]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← ofReal_sum, ← ofReal_sum, ← ofReal_add,
      ← Finset.mul_sum _ _ (-2 * π), ← Finset.mul_sum _ _ (-2 * π), mul_add]
  rw [Real.fourier_eq']
  simp_rw [h1]
  rw [(volumePreserving_toMixed K).integral_comp (toMixed K).toHomeomorph.measurableEmbedding G]
  simp only [G]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : _ → ℝ => ∏ w, f1 w (x w))
    (fun x : _ → ℂ => ∏ w, f2 w (x w)), integral_fintype_prod_volume_eq_prod,
    integral_fintype_prod_volume_eq_prod]
  have e1 : ∀ w, ∫ x, f1 w x = (-I) ^ ((⟨k, 0⟩ : InfinityType K).degree w) * (Real.exp (-(w.1.mult * u w)) : ℝ) *
      localKernel w.1 ((-k) w) ((-u) w) ((mixedEmbedding K y).1 w) := fun w => by
    rw [InfinityType.degree, if_pos w.2]; exact fourier_localKernel_of_isReal w.1 w.2 _ _ _
  have e2 : ∀ w, ∫ x, f2 w x = (-I) ^ ((⟨k, 0⟩ : InfinityType K).degree w) * (Real.exp (-(w.1.mult * u w)) : ℝ) *
      localKernel w.1 ((-k) w) ((-u) w) ((mixedEmbedding K y).2 w) * 2⁻¹ := fun w => by
    rw [InfinityType.degree, if_neg (not_isReal_iff_isComplex.2 w.2)]; exact fourier_localKernel_of_isComplex w.1 w.2 _ _ _
  rw [← mixedKernelProd_mixedEmbedding, mixedKernelProd, ← Finset.sum_neg_distrib, Real.exp_sum, ofReal_prod, ← Finset.prod_pow_eq_pow_sum,
    prod_eq_prod_mul_prod, prod_eq_prod_mul_prod]
  simp only [e1, e2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, nrComplexPlaces]
  ring

theorem summable_gaussianKernel (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (J : FractionalIdeal (𝓞 K)⁰ K) (x₀ : K) :
    Summable fun a : J => gaussianKernel k u (x₀ + a) := by
  by_cases hJ : J = 0
  · subst hJ
    have : Subsingleton (0 : FractionalIdeal (𝓞 K)⁰ K) :=
      ⟨fun a b => Subtype.ext (((FractionalIdeal.mem_zero_iff _).1 a.2).trans
        ((FractionalIdeal.mem_zero_iff _).1 b.2).symm)⟩
    exact Summable.of_finite
  let I := Units.mk0 J hJ
  obtain ⟨e, he⟩ := exists_equiv_int_coords (basisOfFractionalIdeal K I) J
    fun x => (mem_span_basisOfFractionalIdeal K (I := I)).symm
  obtain ⟨C, hC⟩ := euclideanKernel_decay k u (Fintype.card (Module.Free.ChooseBasisIndex ℤ I) + 1)
  have h := summable_lattice_of_decay (euclideanIdealBasis I) _ C _ (by push_cast; linarith) hC (euclideanEmbedding K x₀)
  refine e.summable_iff.1 (h.congr fun n => ?_)
  simp only [Function.comp_apply, he, euclideanIdealBasis_apply]
  rw [← map_sum_zsmul_eq_sum_cast_smul, ← map_add, euclideanKernel_euclideanEmbedding]

theorem summable_norm_gaussianKernel_ideal (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (J : Ideal (𝓞 K)) :
    Summable fun x : J => ‖gaussianKernel k u ((x : 𝓞 K) : K)‖ := by
  simpa [Function.comp_def, idealEquivCoeIdeal_apply] using
    (idealEquivCoeIdeal J).summable_iff.2 (summable_gaussianKernel k u (J : FractionalIdeal (𝓞 K)⁰ K) 0).norm

theorem tsum_gaussianKernel_eq (k : InfinitePlace K → ℤ) (u : InfinitePlace K → ℝ) (J : FractionalIdeal (𝓞 K)⁰ K) (hJ : J ≠ 0) (x₀ : K) :
    ∑' a : J, gaussianKernel k u (x₀ + a) =
      (-I) ^ (∑ w : InfinitePlace K, (⟨k, 0⟩ : InfinityType K).degree w) *
      ((Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * u w) / (√|(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm J : ℚ)) : ℝ) : ℂ) *
      ∑' y : FractionalIdeal.dual ℤ ℚ J, gaussianKernel (-k) (-u) y * expTwoPiI ((Algebra.trace ℚ K (x₀ * y) : ℚ) : ℂ) := by
  let U := Units.mk0 J hJ
  obtain ⟨e, he⟩ := exists_equiv_int_coords (basisOfFractionalIdeal K U) J
    fun x => (mem_span_basisOfFractionalIdeal K (I := U)).symm
  obtain ⟨e', he'⟩ := exists_equiv_int_coords (basisOfFractionalIdeal K U).traceDual
    (FractionalIdeal.dual ℤ ℚ J) (mem_dual_iff_mem_span_traceDual U)
  obtain ⟨b', hb'⟩ := exists_basis_eq_dualEuclideanEmbedding U
  obtain ⟨C, hC⟩ := euclideanKernel_decay k u (Fintype.card (Module.Free.ChooseBasisIndex ℤ U) + 1)
  have h1 : ∀ n, ∑ i, (n i : ℝ) • euclideanIdealBasis U i = euclideanEmbedding K (e n) := fun n => by
    simp only [he, euclideanIdealBasis_apply, map_sum_zsmul_eq_sum_cast_smul]
  have h2 : ∀ n, ∑ i, (n i : ℝ) • b' i = dualEuclideanEmbedding K (e' n) := fun n => by
    simp only [he', hb', map_sum_zsmul_eq_sum_cast_smul]
  have hs := summable_gaussianKernel (-k) (-u) (FractionalIdeal.dual ℤ ℚ J) 0
  simp only [zero_add] at hs
  have h := tsum_lattice_eq_tsum_fourier (euclideanIdealBasis U) b' (fun i j => by rw [hb', inner_euclideanIdealBasis_traceDual]) _ (continuous_euclideanKernel k u) C _
    (by push_cast; linarith) hC (by
      simp only [h2, fourier_euclideanKernel]
      exact (e'.summable_iff.2 hs).mul_left _) (euclideanEmbedding K x₀)
  simp only [h1, h2, fourier_euclideanKernel, ← map_add, euclideanKernel_euclideanEmbedding, inner_euclideanEmbedding_dual, volume_fundamentalDomain_euclideanIdealBasis,
    mul_assoc, tsum_mul_left, ofReal_ratCast] at h
  rw [← e.tsum_eq, h, ← e'.tsum_eq]
  generalize (∑' y, gaussianKernel (-k) (-u) (e' y) * _) = S
  change (((FractionalIdeal.absNorm J : ℚ) * _ : ℝ) : ℂ)⁻¹ * _ = _
  push_cast
  have : (2⁻¹ : ℂ) ^ InfinitePlace.nrComplexPlaces K ≠ 0 := by simp
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

end HeckeLFunction
