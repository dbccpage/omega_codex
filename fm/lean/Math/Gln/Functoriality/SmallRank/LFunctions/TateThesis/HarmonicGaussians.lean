import Gln.Functoriality.SmallRank.LFunctions.Hecke.PoissonSummation
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.ThetaIntegral
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.LFunctions.Hecke.FunctionalEquation
section
open MeasureTheory Set Complex
open scoped Real ComplexConjugate
noncomputable section
namespace BaseChangeAndInduction.TateHarmonicGaussians
open ClassFieldsTheory.Th
def HarmonicMonomial (m : ℤ) (z : ℂ) : ℂ := if 0 ≤ m then z ^ m.toNat else conj z ^ (-m).toNat
def cu (m : ℤ) (z : ℂ) : ℂ := (z / ‖z‖) ^ m
lemma harmonicMonomial_zero₂ (z : ℂ) : HarmonicMonomial 0 z = 1 := by simp [HarmonicMonomial]
lemma harmonicMonomial_zero {m : ℤ} (h : m ≠ 0) : HarmonicMonomial m 0 = 0 := by
  unfold HarmonicMonomial; split_ifs with c
  · rw [zero_pow (by omega)]
  · rw [map_zero, zero_pow (by omega)]
lemma harmonicMonomial_mul (m : ℤ) (a b : ℂ) : HarmonicMonomial m (a * b) = HarmonicMonomial m a * HarmonicMonomial m b := by
  unfold HarmonicMonomial; split_ifs <;> simp [mul_pow]
lemma harmonicMonomial_ofReal (m : ℤ) {r : ℝ} (h : 0 ≤ r) : HarmonicMonomial m r = (r : ℂ) ^ m.natAbs := by
  unfold HarmonicMonomial; split_ifs with c
  · congr 1; omega
  · rw [conj_ofReal]; congr 1; omega
lemma continuous_harmonicMonomial (m : ℤ) : Continuous (HarmonicMonomial m) := by
  unfold HarmonicMonomial; split_ifs <;> fun_prop
lemma norm_harmonicMonomial (m : ℤ) (z : ℂ) : ‖HarmonicMonomial m z‖ = ‖z‖ ^ m.natAbs := by
  unfold HarmonicMonomial; split_ifs with c
  · rw [norm_pow]; congr 1; omega
  · rw [norm_pow, RCLike.norm_conj]; congr 1; omega
lemma harmonicMonomial_polar (m : ℤ) {z : ℂ} (hz : z ≠ 0) : HarmonicMonomial m z = cu m z * (‖z‖ : ℂ) ^ m.natAbs := by
  have n : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  have c : conj z = (‖z‖ : ℂ) ^ 2 * z⁻¹ := by
    rw [← mul_conj', mul_comm z, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  unfold HarmonicMonomial cu; split_ifs with h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp only [Int.toNat_natCast, zpow_natCast, Int.natAbs_natCast, div_pow]
    field_simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    simp only [neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, div_pow, c, mul_pow, inv_pow]
    field_simp
    ring
lemma angularChar_mul (m : ℤ) (a b : ℂ) : cu m (a * b) = cu m a * cu m b := by
  simp only [cu, norm_mul, ofReal_mul]
  rw [mul_div_mul_comm, mul_zpow]
lemma angularChar_neg (m : ℤ) (z : ℂ) : cu (-m) z = (cu m z)⁻¹ := by simp [cu]
lemma norm_angularChar (m : ℤ) {z : ℂ} (hz : z ≠ 0) : ‖cu m z‖ = 1 := by
  have : ‖z / ‖z‖‖ = 1 := by simp [hz]
  rw [cu, norm_zpow, this, one_zpow]
def gW (m : ℤ) (u : ℝ) (z : ℂ) : ℂ := HarmonicMonomial m ((Real.exp u : ℝ) * z) * gC u z
lemma harmonicGaussian_zero (u : ℝ) (z : ℂ) : gW 0 u z = gC u z := by simp [gW, harmonicMonomial_zero₂]
lemma pow_exp_le (n : ℕ) (y : ℝ) (hy : 0 ≤ y) : y ^ n ≤ n.factorial * Real.exp 1 * Real.exp (y ^ 2) := by
  have h := Real.pow_div_factorial_le_exp y hy n
  have f : (0 : ℝ) < n.factorial := by positivity
  rw [div_le_iff₀ f] at h
  calc y ^ n ≤ Real.exp y * n.factorial := h
    _ ≤ Real.exp (1 + y ^ 2) * n.factorial := by
        gcongr; nlinarith [sq_nonneg (y - 1)]
    _ = _ := by rw [Real.exp_add]; ring
lemma norm_harmonicGaussian_le (m : ℤ) (u : ℝ) (x : ℂ) : ‖gW m u x‖ ≤ (m.natAbs.factorial * Real.exp 1) * Real.exp (-(Real.exp u * ‖x‖) ^ 2) := by
  have p3 := Real.pi_gt_three
  have e0 := Real.exp_pos u
  rw [gW, norm_mul, norm_harmonicMonomial, norm_mul, norm_real, Real.norm_of_nonneg e0.le, gC, ← ofReal_neg, ← ofReal_exp, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  set y := Real.exp u * ‖x‖ with hy
  have y0 : 0 ≤ y := by positivity
  have := pow_exp_le m.natAbs y y0
  calc _ ≤ (m.natAbs.factorial * Real.exp 1 * Real.exp (y ^ 2)) * Real.exp (-(2 * π * ‖x‖ ^ 2 * Real.exp u ^ 2)) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      rw [hy]; nlinarith [sq_nonneg (Real.exp u * ‖x‖)]
lemma continuous_harmonicGaussian (m : ℤ) : Continuous fun z : ℝ × ℂ => gW m z.1 z.2 := by
  unfold gW gC
  exact ((continuous_harmonicMonomial m).comp (by fun_prop)).mul (by fun_prop)
lemma harmonicGaussian_mul (m : ℤ) (u : ℝ) {e : ℂ} (he : e ≠ 0) (x : ℂ) :
    gW m u (e * x) = cu m e * gW m (u + Real.log ‖e‖) x := by
  have n := norm_pos_iff.2 he
  have h : Real.exp (u + Real.log ‖e‖) = Real.exp u * ‖e‖ := by rw [Real.exp_add, Real.exp_log n]
  have a : ((Real.exp u : ℝ) : ℂ) * (e * x) = e * ((Real.exp u : ℝ) * x) := by ring
  have b : HarmonicMonomial m e = cu m e * HarmonicMonomial m (‖e‖ : ℝ) := by rw [harmonicMonomial_polar m he, harmonicMonomial_ofReal m (norm_nonneg _)]
  have c : ((Real.exp (u + Real.log ‖e‖) : ℝ) : ℂ) * x = ((‖e‖ : ℝ) : ℂ) * ((Real.exp u : ℝ) * x) := by
    rw [h]; push_cast; ring
  have g : gC u (e * x) = gC (u + Real.log ‖e‖) x := by
    simp only [gC, h, norm_mul]; congr 3; ring
  rw [gW, gW, a, harmonicMonomial_mul, b, c, g]; simp only [harmonicMonomial_mul]; ring
lemma mellin_harmonicGaussian (m : ℤ) {z : ℂ} (hz : z ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ u : ℝ, gW m u z * cexp (s * (2 * u : ℝ)) =
      1 / 4 * Gammaℂ (s + (m.natAbs : ℂ) / 2) * (cu m z * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s)) := by
  have n : 0 < ‖z‖ := norm_pos_iff.2 hz
  have n' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n.ne'
  have hs' : 0 < (s + (m.natAbs : ℂ) / 2).re := by
    have e : (s + (m.natAbs : ℂ) / 2).re = s.re + (m.natAbs : ℝ) / 2 := by simp
    rw [e]; positivity
  have := mellin_complexGaussian_eq_complexGammaFactor hz hs'
  have e : ∀ u : ℝ, gW m u z * cexp (s * (2 * u : ℝ)) = (cu m z * (‖z‖ : ℂ) ^ m.natAbs) *
      (gC u z * cexp ((s + (m.natAbs : ℂ) / 2) * (2 * u : ℝ))) := fun u => by
    have a : HarmonicMonomial m ((Real.exp u : ℝ) * z) = ((Real.exp u : ℝ) : ℂ) ^ m.natAbs * (cu m z * (‖z‖ : ℂ) ^ m.natAbs) := by
      rw [harmonicMonomial_mul, harmonicMonomial_ofReal m (Real.exp_pos u).le, harmonicMonomial_polar m hz]
    have b : cexp ((s + (m.natAbs : ℂ) / 2) * (2 * u : ℝ)) = cexp (s * (2 * u : ℝ)) * ((Real.exp u : ℝ) : ℂ) ^ m.natAbs := by
      rw [ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [gW, a, b]; ring
  simp only [e]
  rw [integral_const_mul, this]
  have c : (‖z‖ : ℂ) ^ m.natAbs * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (-(s + (m.natAbs : ℂ) / 2)) = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s) := by
    have h2 : (((‖z‖ ^ 2 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos n 2).ne'
    rw [neg_add, cpow_add _ _ h2]
    have : (((‖z‖ ^ 2 : ℝ)) : ℂ) ^ (-((m.natAbs : ℂ) / 2)) = ((‖z‖ : ℂ) ^ m.natAbs)⁻¹ := by
      have h (c : ℝ) (hc : 0 < c) (w : ℂ) : (c : ℂ) ^ w = cexp (Real.log c * w) := by
        rw [cpow_def_of_ne_zero (by exact_mod_cast hc.ne'), ofReal_log hc.le]
      rw [h _ (pow_pos n 2), Real.log_pow, ← cpow_natCast, h _ n, ← Complex.exp_neg]
      congr 1; push_cast; ring
    rw [this]; field_simp
  linear_combination (1 / 4 * Gammaℂ (s + (m.natAbs : ℂ) / 2) * cu m z) * c
end BaseChangeAndInduction.TateHarmonicGaussians
end
end
section
open MeasureTheory Set Complex
open scoped Real ComplexConjugate
noncomputable section
namespace BaseChangeAndInduction.TateHarmonicGaussians
open ClassFieldsTheory.Th
def ModulatedComplexGaussian (y z : ℂ) : ℂ := cexp (-(2 * π) * (z * conj z) + 2 * π * I * (z * y + conj z * conj y))
lemma modulatedComplexGaussian_eq (y z : ℂ) : ModulatedComplexGaussian y z = gC 0 z * cexp (2 * π * I * (2 * (z * y).re : ℝ)) := by
  rw [ModulatedComplexGaussian, gC, ← Complex.exp_add]; congr 1
  have a : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj']; push_cast; rfl
  have b : z * y + conj z * conj y = ((2 * (z * y).re : ℝ) : ℂ) := by
    rw [← map_mul, add_conj]
  rw [a, b]; simp
lemma norm_Bq_eq_exp (y z : ℂ) : ‖ModulatedComplexGaussian y z‖ = Real.exp (-(2 * π * ‖z‖ ^ 2)) := by
  rw [modulatedComplexGaussian_eq, norm_mul, gC, ← ofReal_neg, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [show (2 * π * I * (2 * (z * y).re : ℝ) : ℂ) = ((2 * π * (2 * (z * y).re) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  simp
lemma continuous_Bq (y : ℂ) : Continuous (ModulatedComplexGaussian y) := by unfold ModulatedComplexGaussian; fun_prop
lemma int_pow (k : ℕ) : Integrable fun z : ℂ => ‖z‖ ^ k * Real.exp (-(2 * π * ‖z‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := 1) (by simp) 0 0
  have h' : Integrable fun z : ℂ => Real.exp (-‖z‖ ^ 2) := by
    refine h.norm.congr (.of_forall fun z => ?_)
    simp only [inner_zero_left]
    rw [show (-(1 : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * ((0 : ℝ) : ℂ)) = ((-‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (h'.const_mul (k.factorial * Real.exp 1)).mono' (by fun_prop) (.of_forall fun z => ?_)
  have p3 := Real.pi_gt_three
  have := pow_exp_le k ‖z‖ (norm_nonneg _)
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (k.factorial * Real.exp 1 * Real.exp (‖z‖ ^ 2)) * Real.exp (-(2 * π * ‖z‖ ^ 2)) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      nlinarith [sq_nonneg ‖z‖]
lemma int_of {F : ℂ → ℂ} (y : ℂ) (hF : Continuous F) {C : ℝ} {k : ℕ} (h : ∀ z, ‖F z‖ ≤ C * (‖z‖ ^ k + ‖z‖ ^ (k + 1))) :
    Integrable fun z => F z * ModulatedComplexGaussian y z := by
  refine (((int_pow k).add (int_pow (k + 1))).const_mul C).mono' ((hF.mul (continuous_Bq y)).aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [norm_mul, norm_Bq_eq_exp]
  have := h z
  calc _ ≤ C * (‖z‖ ^ k + ‖z‖ ^ (k + 1)) * Real.exp (-(2 * π * ‖z‖ ^ 2)) := by gcongr
    _ = _ := by simp only [Pi.add_apply]; ring
def qd (y z v : ℂ) : ℂ := -(2 * π) * (v * conj z + z * conj v) + 2 * π * I * (v * y + conj v * conj y)
lemma fderiv_Bq (y z v : ℂ) : fderiv ℝ (ModulatedComplexGaussian y) z v = qd y z v * ModulatedComplexGaussian y z := by
  have c : HasFDerivAt (fun z : ℂ => conj z) (conjCLE : ℂ →L[ℝ] ℂ) z := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  have i : HasFDerivAt (fun z : ℂ => z) (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_id z
  have h := ((((i.mul c).const_mul (-(2 * π : ℂ))).add (((i.mul_const y).add (c.mul_const (conj y))).const_mul (2 * π * I : ℂ)))).cexp
  have := (show HasFDerivAt (ModulatedComplexGaussian y) _ z from h).fderiv
  have t : fderiv ℝ (ModulatedComplexGaussian y) z = ModulatedComplexGaussian y z • (-(2 * (π : ℂ)) • (z • (conjCLE : ℂ →L[ℝ] ℂ) + conj z • ContinuousLinearMap.id ℝ ℂ) +
        (2 * π * I) • (y • ContinuousLinearMap.id ℝ ℂ + conj y • (conjCLE : ℂ →L[ℝ] ℂ))) := this
  rw [t]
  generalize ModulatedComplexGaussian y z = B
  simp [qd]
  ring
lemma pow_fd (n : ℕ) (z v : ℂ) : fderiv ℝ (fun z : ℂ => z ^ n) z v = n * z ^ (n - 1) * v := by
  have := ((hasDerivAt_pow n z).hasFDerivAt.restrictScalars ℝ).fderiv
  rw [this]; simp; ring
lemma differentiable_Bq₂ (y : ℂ) : Differentiable ℝ (ModulatedComplexGaussian y) := by
  unfold ModulatedComplexGaussian; fun_prop
lemma i_pow (n : ℕ) (y : ℂ) : Integrable fun z => z ^ n * ModulatedComplexGaussian y z :=
  int_of (C := 1) (k := n) y (by fun_prop) fun z => by
    rw [norm_pow, one_mul]; have : 0 ≤ ‖z‖ ^ (n + 1) := by positivity
    linarith
lemma norm_qd_le (y z v : ℂ) : ‖qd y z v‖ ≤ (4 * π * ‖v‖ + 4 * π * ‖v‖ * ‖y‖) * (1 + ‖z‖) := by
  have p := Real.pi_pos
  have c : ‖2 * (π : ℂ)‖ = 2 * π := by simp [abs_of_pos p]
  have a1 := norm_add_le (v * conj z) (z * conj v)
  have a2 := norm_add_le (v * y) (conj v * conj y)
  simp only [norm_mul, RCLike.norm_conj] at a1 a2
  have h1 : ‖-(2 * (π : ℂ)) * (v * conj z + z * conj v)‖ ≤ 2 * π * (‖v‖ * ‖z‖ + ‖z‖ * ‖v‖) := by
    rw [norm_mul, norm_neg, c]; gcongr
  have h2 : ‖2 * (π : ℂ) * I * (v * y + conj v * conj y)‖ ≤ 2 * π * (‖v‖ * ‖y‖ + ‖v‖ * ‖y‖) := by
    rw [norm_mul, norm_mul, c, norm_I, mul_one]; gcongr
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have : 0 ≤ π * ‖v‖ * ‖y‖ * ‖z‖ := by positivity
  have : 0 ≤ π * ‖v‖ := by positivity
  nlinarith
lemma T_succ (n : ℕ) (y : ℂ) : ∫ z, z ^ (n + 1) * ModulatedComplexGaussian y z = I * conj y * ∫ z, z ^ n * ModulatedComplexGaussian y z := by
  have hA : Differentiable ℝ fun z : ℂ => z ^ n := by fun_prop
  have pb (v : ℂ) : Integrable fun z => z ^ n * (qd y z v * ModulatedComplexGaussian y z) := by
    have := int_of (F := fun z => z ^ n * qd y z v) y (by unfold qd; fun_prop) (C := 4 * π * ‖v‖ + 4 * π * ‖v‖ * ‖y‖) (k := n) fun z => by
      rw [norm_mul, norm_pow]
      have := norm_qd_le y z v
      calc _ ≤ ‖z‖ ^ n * ((4 * π * ‖v‖ + 4 * π * ‖v‖ * ‖y‖) * (1 + ‖z‖)) := by gcongr
        _ = _ := by ring
    exact this.congr (.of_forall fun z => by simp only [mul_assoc])
  have qb (v : ℂ) : Integrable fun z => (n * z ^ (n - 1) * v) * ModulatedComplexGaussian y z := by
    have := ((i_pow (n - 1) y).const_mul ((n : ℂ) * v))
    exact this.congr (.of_forall fun z => by simp only; ring)
  have ibp (v : ℂ) : ∫ z, z ^ n * (qd y z v * ModulatedComplexGaussian y z) = -∫ z, (n * z ^ (n - 1) * v) * ModulatedComplexGaussian y z := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ)) (v := v) (f := fun z : ℂ => z ^ n) (g := ModulatedComplexGaussian y)
      (by simpa only [pow_fd] using qb v) (by simpa only [fderiv_Bq] using pb v) (i_pow n y) (fun x _ => hA x) (fun x _ => differentiable_Bq₂ y x)
    simpa only [pow_fd, fderiv_Bq] using this
  have e : ∫ z, (n * z ^ (n - 1) * I) * ModulatedComplexGaussian y z = I * ∫ z, (n * z ^ (n - 1) * 1) * ModulatedComplexGaussian y z := by
    rw [← integral_const_mul]; congr 1; ext z; ring
  have h : (∫ z, z ^ n * (qd y z 1 * ModulatedComplexGaussian y z)) + I * ∫ z, z ^ n * (qd y z I * ModulatedComplexGaussian y z) = 0 := by
    rw [ibp, ibp, e]; linear_combination (-(∫ z, (n * z ^ (n - 1) * 1) * ModulatedComplexGaussian y z)) * I_sq
  have e2 : (∫ z, z ^ n * (qd y z 1 * ModulatedComplexGaussian y z)) + I * ∫ z, z ^ n * (qd y z I * ModulatedComplexGaussian y z) =
      -(4 * π) * (∫ z, z ^ (n + 1) * ModulatedComplexGaussian y z) + 4 * π * I * conj y * ∫ z, z ^ n * ModulatedComplexGaussian y z := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add (pb 1) ((pb I).const_mul _),
      ← integral_add ((i_pow (n + 1) y).const_mul _) ((i_pow n y).const_mul _)]
    congr 1; ext z
    simp only [qd, map_one, conj_I]
    linear_combination (2 * π * z ^ n * ModulatedComplexGaussian y z * (z - conj z + I * y - I * conj y)) * I_sq
  rw [e2] at h
  have p : (4 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  apply mul_left_cancel₀ p
  linear_combination -h
lemma T_pow (n : ℕ) (y : ℂ) : ∫ z, z ^ n * ModulatedComplexGaussian y z = (I * conj y) ^ n * ∫ z, ModulatedComplexGaussian y z := by
  induction n with
  | zero => simp
  | succ n ih => rw [T_succ, ih]; ring
lemma T_zero (y : ℂ) : ∫ z, ModulatedComplexGaussian y z = 1 / 2 * gC 0 y := by
  simp only [modulatedComplexGaussian_eq]
  have := fourier_complexGaussian₂ 0 y
  simpa using this
lemma four_nat (m : ℤ) (y : ℂ) : ∫ z, HarmonicMonomial m z * ModulatedComplexGaussian y z = I ^ m.natAbs * HarmonicMonomial (-m) y * (1 / 2 * gC 0 y) := by
  have key (n : ℕ) (y : ℂ) : ∫ z, z ^ n * ModulatedComplexGaussian y z = I ^ n * conj y ^ n * (1 / 2 * gC 0 y) := by
    rw [T_pow, T_zero, mul_pow]
  by_cases h : 0 ≤ m
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rcases k with _ | k
    · simp [HarmonicMonomial, T_zero]
    · have : ¬ (0 ≤ -((k + 1 : ℕ) : ℤ)) := by omega
      simp only [HarmonicMonomial, h, if_true, this, if_false, Int.toNat_natCast, neg_neg, Int.natAbs_natCast, key]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    have e : ∀ z : ℂ, HarmonicMonomial (-(k : ℤ)) z * ModulatedComplexGaussian y z = (fun w => w ^ k * ModulatedComplexGaussian (conj y) w) (conj z) := fun z => by
      simp only [HarmonicMonomial, h, if_false, neg_neg, Int.toNat_natCast]
      congr 1
      simp only [ModulatedComplexGaussian, Complex.conj_conj]
      congr 1; ring
    simp only [e]
    have mp := conjLIE.measurePreserving.integral_comp conjLIE.toHomeomorph.measurableEmbedding (fun w => w ^ k * ModulatedComplexGaussian (conj y) w)
    have mp' : ∫ z, (fun w => w ^ k * ModulatedComplexGaussian (conj y) w) (conj z) = ∫ w, w ^ k * ModulatedComplexGaussian (conj y) w := mp
    rw [mp', key]
    simp only [neg_neg, Int.natAbs_neg, Int.natAbs_natCast, HarmonicMonomial, Nat.cast_nonneg, Int.natCast_nonneg, if_true, Int.toNat_natCast, Complex.conj_conj]
    simp [gC]
lemma fourier_harmonicGaussian (m : ℤ) (u : ℝ) (y : ℂ) : ∫ z : ℂ, gW m u z * cexp (2 * π * I * (2 * (z * y).re : ℝ)) =
    I ^ m.natAbs * (1 / 2 * (Real.exp (-(2 * u)) : ℝ)) * gW (-m) (-u) y := by
  set t := Real.exp u with ht
  have t0 : 0 < t := Real.exp_pos u
  have t' : (t : ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  have e : ∀ z : ℂ, gW m u z * cexp (2 * π * I * (2 * (z * y).re : ℝ)) = (fun w => HarmonicMonomial m w * ModulatedComplexGaussian (y / t) w) (t • z) := fun z => by
    have : ((t • z) * (y / t)) = z * y := by
      rw [Complex.real_smul]; field_simp
    simp only [modulatedComplexGaussian_eq, this, gW, ← ht]
    rw [Complex.real_smul, mul_assoc]
    congr 2
    simp only [gC, norm_smul, Real.exp_zero, ← ht, norm_mul, norm_real, Real.norm_of_nonneg t0.le]
    congr 3; ring
  simp only [e]
  rw [show (∫ z, HarmonicMonomial m (t • z) * ModulatedComplexGaussian (y / t) (t • z)) = _ from Measure.integral_comp_smul volume (fun w => HarmonicMonomial m w * ModulatedComplexGaussian (y / t) w) t, four_nat]
  have r : (Module.finrank ℝ ℂ : ℕ) = 2 := Complex.finrank_real_complex
  have a : Real.exp (-(2 * u)) = (t ^ 2)⁻¹ := by rw [Real.exp_neg, two_mul, Real.exp_add, sq]
  have b1 : ((Real.exp (-u) : ℝ) : ℂ) * y = y / t := by rw [Real.exp_neg, ← ht]; push_cast; field_simp
  have b2 : gC (-u) y = gC 0 (y / t) := by
    simp only [gC, Real.exp_neg, ← ht, Real.exp_zero, norm_div, norm_real, Real.norm_of_nonneg t0.le]
    congr 3; field_simp
  rw [r, gW, b1, b2, a, abs_of_pos (by positivity), Complex.real_smul]
  push_cast; ring
end BaseChangeAndInduction.TateHarmonicGaussians
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Real Classical
noncomputable section
namespace BaseChangeAndInduction.TateHarmonicGaussians
open ClassFieldsTheory ClassFieldsTheory.Th
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
abbrev ArchimedeanSignWeight (K : Type) [Field K] [NumberField K] : Type := Finset (RealInfinitePlace₂ K) × (ComplexPlace₃ K → ℤ)
def ArchimedeanSignWeight.inv (p : ArchimedeanSignWeight K) : ArchimedeanSignWeight K := (p.1, fun w => -p.2 w)
def ArchimedeanSignWeight.eps (p : ArchimedeanSignWeight K) : ℂ := I ^ p.1.card * ∏ w, I ^ (p.2 w).natAbs
def ArchimedeanSignWeight.z (p : ArchimedeanSignWeight K) : ℂ := if p.1 = ∅ ∧ p.2 = 0 then 1 else 0
def ArchimedeanSignWeight.C (p : ArchimedeanSignWeight K) : ℝ := ∏ w, ((p.2 w).natAbs.factorial * Real.exp 1)
lemma ArchimedeanSignWeight.C_pos (p : ArchimedeanSignWeight K) : 0 < p.C := Finset.prod_pos fun w _ => by positivity
lemma ArchimedeanSignWeight.eps_inv (p : ArchimedeanSignWeight K) : p.inv.eps = p.eps := by simp [ArchimedeanSignWeight.eps, ArchimedeanSignWeight.inv]
lemma ArchimedeanSignWeight.eps_ne (p : ArchimedeanSignWeight K) : p.eps ≠ 0 := by simp [ArchimedeanSignWeight.eps, Finset.prod_eq_zero_iff]
lemma ArchimedeanSignWeight.inv_inv (p : ArchimedeanSignWeight K) : p.inv.inv = p := by simp [ArchimedeanSignWeight.inv]
def GG (p : ArchimedeanSignWeight K) (u : InfinitePlace K → ℝ) (x : mixedSpace K) : ℂ :=
  (∏ w : RealInfinitePlace₂ K, gR (w ∈ p.1) (u w) (x.1 w)) * ∏ w : ComplexPlace₃ K, gW (p.2 w) (u w) (x.2 w)
def sgn (p : ArchimedeanSignWeight K) (x : K) : ℂ := ClassFieldsTheory.sgn p.1 x * ∏ w : ComplexPlace₃ K, cu (p.2 w) (w.1.embedding x)
lemma G_four (p : ArchimedeanSignWeight K) (u) (y : mixedSpace K) :
    ∫ x, GG p u x * cexp (2 * π * I * tr (x * y)) =
      p.eps * (2⁻¹ ^ nrComplexPlaces K) * Real.exp (-nu u) * GG p.inv (-u) y := by
  have e (x : mixedSpace K) : GG p u x * cexp (2 * π * I * tr (x * y)) =
      (∏ w : RealInfinitePlace₂ K, gR (w ∈ p.1) (u w) (x.1 w) * cexp (2 * π * I * (x.1 w * y.1 w : ℝ))) *
      ∏ w : ComplexPlace₃ K, gW (p.2 w) (u w) (x.2 w) * cexp (2 * π * I * (2 * (x.2 w * y.2 w).re : ℝ)) := by
    simp only [GG, tr, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, ← ofReal_sum, ofReal_add, mul_add,
      Complex.exp_add, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
    ring
  simp only [e]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : RealInfinitePlace₂ K → ℝ => ∏ w : RealInfinitePlace₂ K, gR (w ∈ p.1) (u w) (x w) *
    cexp (2 * π * I * (x w * y.1 w : ℝ))) (fun x : ComplexPlace₃ K → ℂ => ∏ w : ComplexPlace₃ K, gW (p.2 w) (u w) (x w) *
    cexp (2 * π * I * (2 * (x w * y.2 w).re : ℝ))),
    integral_fintype_prod_volume_eq_prod (fun (w : RealInfinitePlace₂ K) (x : ℝ) => gR (w ∈ p.1) (u w) x * cexp (2 * π * I * (x * y.1 w : ℝ))),
    integral_fintype_prod_volume_eq_prod (fun (w : ComplexPlace₃ K) (x : ℂ) => gW (p.2 w) (u w) x * cexp (2 * π * I * (2 * (x * y.2 w).re : ℝ)))]
  have hI : GG p.inv (-u) y = (∏ w : RealInfinitePlace₂ K, gR (w ∈ p.1) ((-u) w) (y.1 w)) * ∏ w : ComplexPlace₃ K, gW (-p.2 w) ((-u) w) (y.2 w) := rfl
  rw [hI]
  simp only [fourier_realGaussian₂, fourier_harmonicGaussian]
  simp only [Finset.prod_mul_distrib, prod_ite_p, Finset.prod_const, nu, ← ofReal_prod, ← Real.exp_sum,
    neg_add, Real.exp_add, Finset.sum_neg_distrib, Pi.neg_apply, ofReal_mul, one_div, Finset.card_univ, ArchimedeanSignWeight.eps]
  ring
lemma G_unit (p : ArchimedeanSignWeight K) (u) {e : K} (he : e ≠ 0) (x : mixedSpace K) :
    GG p u (mixedEmbedding K e * x) = sgn p e * GG p (u + lg e) x := by
  have h (w : InfinitePlace K) : Real.exp ((u + lg e) w) = Real.exp (u w) * w e := by
    simp [lg, Real.exp_add, Real.exp_log (pos_iff.2 he)]
  have hR : (∏ w : RealInfinitePlace₂ K, gR (w ∈ p.1) (u w) ((mixedEmbedding K e * x).1 w)) =
      ClassFieldsTheory.sgn p.1 e * ∏ w : RealInfinitePlace₂ K, gR (w ∈ p.1) ((u + lg e) w) (x.1 w) := by
    rw [ClassFieldsTheory.sgn, ← prod_ite_p p.1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    have : w.1 e = |embedding_of_isReal w.2 e| := by rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
    simp only [gR, h, this, Prod.fst_mul, Pi.mul_apply, mixedEmbedding_apply_isReal, mul_pow, sq_abs]
    have h0 : embedding_of_isReal w.2 e ≠ 0 := (map_ne_zero _).2 he
    generalize embedding_of_isReal w.2 e = y at *
    rw [← mul_assoc (ite _ _ _)]; congr 1
    · split_ifs
      · rcases lt_or_gt_of_ne h0 with h | h
        · simp [h, abs_of_neg h]; ring
        · simp [h, abs_of_pos h]; ring
      · simp
    · congr 3; ring
  have hC : (∏ w : ComplexPlace₃ K, gW (p.2 w) (u w) ((mixedEmbedding K e * x).2 w)) =
      (∏ w : ComplexPlace₃ K, cu (p.2 w) (w.1.embedding e)) * ∏ w : ComplexPlace₃ K, gW (p.2 w) ((u + lg e) w) (x.2 w) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    have e0 : w.1.embedding e ≠ 0 := (map_ne_zero _).2 he
    simp only [Prod.snd_mul, Pi.mul_apply, mixedEmbedding_apply_isComplex]
    rw [harmonicGaussian_mul _ _ e0, Pi.add_apply, lg, norm_embedding_eq]
  rw [GG, GG, sgn, hR, hC]; ring
lemma G_zero (p : ArchimedeanSignWeight K) (u) : GG p u 0 = p.z := by
  unfold ArchimedeanSignWeight.z
  split_ifs with h
  · obtain ⟨a, b⟩ := h
    simp [GG, gR, gW, gC, a, b, harmonicMonomial_zero₂]
  · unfold GG
    by_cases c : p.1 = ∅
    · have : ∃ w, p.2 w ≠ 0 := by
        by_contra! H; exact h ⟨c, funext H⟩
      obtain ⟨w, hw⟩ := this
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ w) ?_)
      simp [gW, harmonicMonomial_zero hw]
    · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 c
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ w) ?_) _
      simp [gR, hw]
lemma G_cont (p : ArchimedeanSignWeight K) : Continuous fun z : (InfinitePlace K → ℝ) × mixedSpace K => GG p z.1 z.2 := by
  unfold GG
  refine (continuous_finsetProd _ fun w _ => ?_).mul (continuous_finsetProd _ fun w _ => ?_)
  · unfold gR
    split_ifs <;> fun_prop
  · have : Continuous fun z : (InfinitePlace K → ℝ) × mixedSpace K => (z.1 w.1, z.2.2 w) := by fun_prop
    exact (continuous_harmonicGaussian (p.2 w)).comp this
lemma G_le (p : ArchimedeanSignWeight K) {u} {a : ℝ} (ha : 0 ≤ a) (h : ∀ w, a ≤ Real.exp (u w)) (x : mixedSpace K) :
    ‖GG p u x‖ ≤ p.C * Real.exp (-(a * ‖x‖) ^ 2) := by
  have : ‖GG p u x‖ ≤ p.C * Real.exp (-∑ w, (Real.exp (u w) * normAtPlace w x) ^ 2) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, prod_eq_prod_mul_prod, GG, norm_mul, norm_prod, norm_prod, mul_left_comm,
      ArchimedeanSignWeight.C, ← Finset.prod_mul_distrib]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    · refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
      rw [normAtPlace_apply_of_isReal w.2]; exact norm_realGaussian_le₂ _ _ _
    · refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
      rw [normAtPlace_apply_of_isComplex w.2]; exact norm_harmonicGaussian_le _ _ _
  refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) p.C_pos.le)
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun w => normAtPlace w x
  rw [norm_eq_sup'_normAtPlace, hw]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ w))
  have := normAtPlace_nonneg w x
  gcongr; exact h w
end BaseChangeAndInduction.TateHarmonicGaussians
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilDeligneTheory.F
open scoped Real Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.TateHarmonicGaussians
open ClassFieldsTheory ClassFieldsTheory.Th LocalCoefficients.GlobalHeckeLFunctions
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem Filter Asymptotics
def el (t : InfinitePlace K → ℝ) (u : InfinitePlace K → ℝ) : ℂ := cexp (I * (∑ w, t w * u w : ℝ))
lemma expLinearChar_add (t : InfinitePlace K → ℝ) (u v) : el t (u + v) = el t u * el t v := by
  simp only [el, Pi.add_apply, mul_add, Finset.sum_add_distrib, ofReal_add, Complex.exp_add]
lemma expLinearChar_neg (t : InfinitePlace K → ℝ) (u) : el (-t) u = el t (-u) := by simp [el]
lemma norm_expLinearChar (t : InfinitePlace K → ℝ) (u) : ‖el t u‖ = 1 := by rw [el, norm_exp]; simp [-ofReal_sum]
lemma expLinearChar_zero (t : InfinitePlace K → ℝ) : el t 0 = 1 := by simp [el]
lemma continuous_expLinearChar (t : InfinitePlace K → ℝ) : Continuous (el t) := by unfold el; fun_prop
lemma expLinearChar_eq_of_sum_eq_zero {t : InfinitePlace K → ℝ} (h : ∑ w, t w = 0) (z) : el t (AA K z) = el t (AA K (0, z.2)) := by
  have : AA K z = AA K (z.1, 0) + AA K (0, z.2) := by rw [← map_add]; simp
  rw [this, expLinearChar_add, splittingInverse_const, el, ← Finset.sum_mul, h]; simp
def ArchimedeanGammaProduct (p : ArchimedeanSignWeight K) (t : InfinitePlace K → ℝ) (s : ℂ) : ℂ :=
  (∏ w : ComplexPlace₃ K, Gammaℂ (s + t w * I / 2 + ((p.2 w).natAbs : ℂ) / 2)) * ∏ w : RealInfinitePlace₂ K, Gammaℝ (s + t w * I + if w ∈ p.1 then 1 else 0)
def sg (p : ArchimedeanSignWeight K) (t : InfinitePlace K → ℝ) (x : K) : ℂ := sgn p x * el (-t) (lg x)
def DtT (p : ArchimedeanSignWeight K) (t : InfinitePlace K → ℝ) (Φ : K → ℂ) (s : ℂ) (q : Kˣ ⧸ IntegerUnitsSubgroup K) : ℂ :=
  Φ (q.out : Kˣ) * sg p t ((q.out : Kˣ) : K) * ((|(Algebra.norm ℚ ((q.out : Kˣ) : K) : ℚ)| : ℝ) : ℂ) ^ (-s)
lemma mellin_gaussian_eq_archimedeanGammaProduct (p : ArchimedeanSignWeight K) (t : InfinitePlace K → ℝ) {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ u, GG p u (mixedEmbedding K x) * (cexp (s * nu u) * el t u) =
      c0 K * ArchimedeanGammaProduct p t s * (sg p t x * ((|(Algebra.norm ℚ x : ℚ)| : ℝ) : ℂ) ^ (-s)) := by
  let f : InfinitePlace K → ℝ → ℂ := fun w y => if h : w.IsReal then
    gR (⟨w, h⟩ ∈ p.1) y (embedding_of_isReal h x) * cexp ((s + t w * I) * y) else
      gW (p.2 ⟨w, not_isReal_iff_isComplex.1 h⟩) y (w.embedding x) * cexp ((s + t w * I / 2) * (2 * y : ℝ))
  have f1 (w : RealInfinitePlace₂ K) : f w = fun y => gR (w ∈ p.1) y (embedding_of_isReal w.2 x) * cexp ((s + t w * I) * y) := by
    ext t; simp only [f, dif_pos w.2]
  have f2 (w : ComplexPlace₃ K) : f w = fun y => gW (p.2 w) y (w.1.embedding x) * cexp ((s + t w * I / 2) * (2 * y : ℝ)) := by
    ext t; simp only [f, dif_neg (not_isReal_iff_isComplex.2 w.2)]
  have e (u) : GG p u (mixedEmbedding K x) * (cexp (s * nu u) * el t u) = ∏ w, f w (u w) := by
    rw [prod_eq_prod_mul_prod]
    have a1 : ∀ w : RealInfinitePlace₂ K, (s + t w * I) * u w = s * u w + I * (t w * u w : ℝ) := fun w => by push_cast; ring
    have a2 : ∀ w : ComplexPlace₃ K, (s + t w * I / 2) * (2 * u w : ℝ) = s * (2 * u w : ℝ) + I * (t w * u w : ℝ) := fun w => by push_cast; ring
    simp only [f1, f2, a1, a2, GG, nu, el, sum_eq_sum_add_sum, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, ← ofReal_sum,
      ofReal_add, mul_add, Complex.exp_add, mixedEmbedding_apply_isReal, mixedEmbedding_apply_isComplex]
    ring
  simp only [e]
  rw [integral_fintype_prod_volume_eq_prod f, prod_eq_prod_mul_prod]
  have n : (|(Algebra.norm ℚ x : ℚ)| : ℝ) = (∏ w : RealInfinitePlace₂ K, |embedding_of_isReal w.2 x|) * ∏ w : ComplexPlace₃ K, ‖w.1.embedding x‖ ^ 2 := by
    have := prod_eq_abs_norm x
    rw [prod_eq_prod_mul_prod, Rat.cast_abs] at this
    rw [← this]; simp only [← Real.norm_eq_abs, norm_embedding_of_isReal, norm_embedding_eq]; simp
  have hs' (w : RealInfinitePlace₂ K) : 0 < (s + t w * I).re := by simpa using hs
  have hs2 (w : ComplexPlace₃ K) : 0 < (s + t w * I / 2).re := by simpa using hs
  have pw (w : RealInfinitePlace₂ K) : ((|embedding_of_isReal w.2 x| : ℝ) : ℂ) ^ (-(s + t w * I)) =
      ((|embedding_of_isReal w.2 x| : ℝ) : ℂ) ^ (-s) * cexp (I * ((-t) w * lg x w : ℝ)) := by
    have h0 : 0 < |embedding_of_isReal w.2 x| := abs_pos.2 ((map_ne_zero _).2 hx)
    have : w.1 x = |embedding_of_isReal w.2 x| := by rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
    rw [neg_add, cpow_add _ _ (by exact_mod_cast h0.ne'), cpow_def_of_ne_zero (by exact_mod_cast h0.ne') (-(_ * I)),
      ← ofReal_log h0.le, lg, this]
    congr 2; simp; ring
  have pc (w : ComplexPlace₃ K) : ((‖w.1.embedding x‖ ^ 2 : ℝ) : ℂ) ^ (-(s + t w * I / 2)) =
      ((‖w.1.embedding x‖ ^ 2 : ℝ) : ℂ) ^ (-s) * cexp (I * ((-t) w * lg x w : ℝ)) := by
    have h0 : 0 < ‖w.1.embedding x‖ := norm_pos_iff.2 ((map_ne_zero _).2 hx)
    have h1 : 0 < ‖w.1.embedding x‖ ^ 2 := by positivity
    rw [neg_add, cpow_add _ _ (by exact_mod_cast h1.ne'), cpow_def_of_ne_zero (by exact_mod_cast h1.ne') (-(_ * I / 2)),
      ← ofReal_log h1.le, lg, ← norm_embedding_eq, Real.log_pow]
    congr 2; simp; ring
  simp only [f1, f2, mellin_realGaussian_eq_realGammaFactor _ ((map_ne_zero _).2 hx) (hs' _), mellin_harmonicGaussian _ ((map_ne_zero _).2 hx) (hs2 _), pw, pc, Finset.prod_mul_distrib,
    prod_ite_p, Finset.prod_const, Finset.card_univ, c0, ArchimedeanGammaProduct, sgn, ClassFieldsTheory.sgn, sg, el, sum_eq_sum_add_sum, ← Complex.exp_sum, ← Finset.mul_sum, ← ofReal_sum,
    ofReal_add, mul_add, Complex.exp_add]
  rw [n, ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) (by positivity), prod_cpow _ _ (fun _ => by positivity),
    prod_cpow _ _ (fun _ => by positivity)]
  ring
end BaseChangeAndInduction.TateHarmonicGaussians
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilDeligneTheory.F
open scoped Real Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.TateHarmonicGaussians
open ClassFieldsTheory ClassFieldsTheory.Th LocalCoefficients.GlobalHeckeLFunctions
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem Filter Asymptotics
lemma summable_mul_gaussian {Φ : K → ℂ} (h : Good Φ) (p : ArchimedeanSignWeight K) (u) : Summable fun x : K => Φ x * GG p u (mixedEmbedding K x) :=
  .of_norm_bounded ((h.summable_norm_mul_exp_neg_sq (Real.exp_pos (-‖u‖))).mul_left p.C) fun x => by
    rw [norm_mul, mul_left_comm p.C]; gcongr; exact G_le p (Real.exp_pos _).le (exp_norm u) _
lemma harmonicGaussian_one_ne_zero (m : ℤ) (u : ℝ) : gW m u 1 ≠ 0 := by
  refine mul_ne_zero (norm_ne_zero_iff.1 ?_) (by simp [gC, Complex.exp_ne_zero])
  rw [norm_harmonicMonomial]; simp
lemma gaussian_one_ne_zero (p : ArchimedeanSignWeight K) (u) : GG p u 1 ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => ?_) (Finset.prod_ne_zero_iff.2 fun w _ => harmonicGaussian_one_ne_zero _ _)
  simp only [gR, Prod.fst_one, Pi.one_apply]
  split_ifs <;> simp [Complex.exp_ne_zero]
lemma G_int (p : ArchimedeanSignWeight K) (u) : Integrable (GG p u) := by
  have h := G_four p u 1
  have : Integrable fun x => GG p u x * cexp (2 * π * I * tr (x * 1)) := .of_integral_ne_zero (by
    rw [h]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero p.eps_ne (by simp)) (by exact_mod_cast (Real.exp_pos _).ne')) (gaussian_one_ne_zero _ _))
  have c : Continuous (fun x => GG p u x) := (G_cont p).comp₂ continuous_const continuous_id
  refine this.mono c.aestronglyMeasurable (.of_forall fun x => ?_)
  simp [norm_exp]
lemma four_shift (p : ArchimedeanSignWeight K) (u) {N : ℕ} (N0 : 0 < N) (z y : K) :
    ∫ x, GG p u (mixedEmbedding K z + (N : ℝ) • x) * cexp (2 * π * I * tr (x * mixedEmbedding K (N * y))) =
      ((N : ℝ) ^ Module.finrank ℚ K)⁻¹ * (eT (z * y) : ℂ) *
      (p.eps * (2⁻¹ ^ nrComplexPlaces K) * Real.exp (-nu u) * GG p.inv (-u) (mixedEmbedding K y)) := by
  let F : mixedSpace K → ℂ := fun x => GG p u x * cexp (2 * π * I * tr (x * mixedEmbedding K y))
  have e (x) : GG p u (mixedEmbedding K z + (N : ℝ) • x) * cexp (2 * π * I * tr (x * mixedEmbedding K (N * y))) =
      (eT (z * y) : ℂ) * F (mixedEmbedding K z + (N : ℝ) • x) := by
    have : tr ((mixedEmbedding K z + (N : ℝ) • x) * mixedEmbedding K y) =
        (Algebra.trace ℚ K (z * y) : ℚ) + tr (x * mixedEmbedding K (N * y)) := by
      rw [add_mul, ← map_mul, ← tr_emb, emb_nat, smul_mul_assoc, mul_smul_comm]; exact trL.map_add _ _
    simp only [F, this, eT, AddChar.coe_mk, Circle.coe_exp]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun x => F (mixedEmbedding K z + x)),
    integral_add_left_eq_self, G_four, mixedEmbedding.finrank, abs_of_pos (by positivity), real_smul]
  push_cast; ring
theorem coset (p : ArchimedeanSignWeight K) (u) {N : ℕ} (N0 : 0 < N) (z : K) :
    (Summable fun k => (eT (z * (dl k / N)) : ℂ) * GG p.inv (-u) (mixedEmbedding K (dl k / N))) ∧
    ∑' a : 𝓞 K, GG p u (mixedEmbedding K (z + N * a)) = p.eps * Real.exp (-nu u) *
      ((√|(discr K : ℝ)| * (N : ℝ) ^ Module.finrank ℚ K)⁻¹ : ℝ) *
      ∑' k, (eT (z * (dl k / N)) : ℂ) * GG p.inv (-u) (mixedEmbedding K (dl k / N)) := by
  have N1 : (N : K) ≠ 0 := by exact_mod_cast N0.ne'
  obtain ⟨D, D0, hD⟩ := exists_denominator_dualLatticeElement (K := K)
  have S : Summable fun k => (eT (z * (dl k / N)) : ℂ) * GG p.inv (-u) (mixedEmbedding K (dl k / N)) := by
    refine .of_norm_bounded ((sum_inj (φ := fun k => dl k / (N : K)) (fun k l e => dualLatticeElement_injective ((div_left_inj' N1).1 e))
      (mul_pos D0 N0) (fun k => ?_) (Real.exp_pos (-‖-u‖))).mul_left p.inv.C) fun k => ?_
    · obtain ⟨a, ha⟩ := hD k; exact ⟨a, by rw [ha]; push_cast; field_simp⟩
    · rw [norm_mul, Circle.norm_coe, one_mul]; exact G_le p.inv (Real.exp_pos _).le (exp_norm _) _
  refine ⟨S, ?_⟩
  have hc (k) : ∫ x, GG p u (mixedEmbedding K z + (N : ℝ) • x) * ch k ((latticeBasis K).equivFun x) =
      (((N : ℝ) ^ Module.finrank ℚ K)⁻¹ * (p.eps * (2⁻¹ ^ nrComplexPlaces K) * Real.exp (-nu u))) *
      ((eT (z * (dl k / N)) : ℂ) * GG p.inv (-u) (mixedEmbedding K (dl k / N))) := by
    have := four_shift p u N0 z (dl k / N)
    rw [mul_div_cancel₀ _ N1] at this
    simp only [torusChar_eq_exp_trace_dualLatticeElement, this]; ring
  have P := poisson (latticeBasis K) volume (f := fun x => GG p u (mixedEmbedding K z + (N : ℝ) • x))
    ((G_cont p).comp₂ continuous_const (by fun_prop))
    (((G_int p u).comp_add_left _).comp_smul (by exact_mod_cast N0.ne')) (fun C hC => ?_)
    (by simp only [hc]; exact S.mul_left _)
  · simp only [hc, latticeBasis_symm_intCast_eq_mixedEmbedding₂, ← emb_nat, ← map_add] at P
    rw [tsum_mul_left, Measure.real, volume_fundamentalDomain_latticeBasis] at P
    rw [← (RingOfIntegers.basis K).equivFun.symm.toEquiv.tsum_eq]
    have d0 : (√|(discr K : ℝ)| : ℂ) ≠ 0 := by
      have : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
      exact_mod_cast (show 0 < √|(discr K : ℝ)| by positivity).ne'
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (nrComplexPlaces K) (inv_ne_zero two_ne_zero)) d0)
    convert P using 1
    · simp [oz, Int.norm_eq_abs]
    · push_cast; field_simp
  · obtain ⟨R, hR⟩ := (hC.image (f := fun x => mixedEmbedding K z + (N : ℝ) • x) (by fun_prop)).isBounded.exists_norm_le
    set a := Real.exp (-‖u‖)
    have a0 : 0 < a := Real.exp_pos _
    refine ⟨_, (sum_inj (φ := fun k => (N : K) * (oz (K := K) k : K)) (fun k l e => ?_) one_pos (fun k => ⟨(N : 𝓞 K) * oz k, by simp⟩)
      (half_pos a0)).mul_left (p.C * Real.exp ((a * R) ^ 2)), fun x hx k => ?_⟩
    · exact (RingOfIntegers.basis K).equivFun.symm.injective (RingOfIntegers.ext (mul_left_cancel₀ N1 e))
    · refine (G_le p a0.le (exp_norm u) _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ p.C_pos.le
      rw [latticeBasis_symm_intCast_eq_mixedEmbedding₂, smul_add, ← emb_nat, ← add_assoc, ← Real.exp_add, Real.exp_le_exp]
      have h1 := hR _ ⟨x, hx, rfl⟩
      simp only at h1
      generalize mixedEmbedding K z + (N : ℝ) • x = v at *
      generalize mixedEmbedding K (N * oz k) = l
      have h2 : ‖l‖ ≤ ‖v + l‖ + R := (norm_le_add_norm_add' v l).trans (by linarith)
      have h3 : a * ‖l‖ ≤ a * ‖v + l‖ + a * R := by nlinarith
      have h4 : (a * ‖l‖) ^ 2 ≤ (a * ‖v + l‖ + a * R) ^ 2 := by gcongr
      nlinarith [sq_nonneg (a * ‖v + l‖ - a * R), sq_nonneg (a * ‖v + l‖), sq_nonneg (a * R)]
def th (p : ArchimedeanSignWeight K) (Φ : K → ℂ) (u : InfinitePlace K → ℝ) : ℂ := ∑' x : K, Φ x * GG p u (mixedEmbedding K x)
theorem theta_functional_equation₂ {N : ℕ} {Φ : K → ℂ} (h : Lev N Φ) (p u) :
    th p Φ u = p.eps * Real.exp (-nu u) * th p.inv (FT N Φ) (-u) := by
  have := finite_integersModSquare₂ (K := K) h.1
  have := Fintype.ofFinite (IntegersModSquare₂ K N)
  have N1 : (N : K) ≠ 0 := by exact_mod_cast h.1.ne'
  let r : IntegersModSquare₂ K N → K := fun j => ((Quotient.out j : 𝓞 K) : K) / N
  let ψ : IntegersModSquare₂ K N × 𝓞 K → K := fun z => r z.1 + N * z.2
  have inj : Function.Injective ψ := by
    rintro ⟨j, a⟩ ⟨j', a'⟩ e
    have e' : Quotient.out j + (N : 𝓞 K) ^ 2 * a = Quotient.out j' + (N : 𝓞 K) ^ 2 * a' := RingOfIntegers.ext (by
      simp only [ψ, r] at e; push_cast; field_simp at e; exact e)
    have z : Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K) ^ 2}) ((N : 𝓞 K) ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have := congrArg (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K) ^ 2})) e'
    simp only [map_add, map_mul, z, Ideal.Quotient.mk_out, zero_mul, add_zero] at this
    subst this
    exact Prod.ext rfl (RingOfIntegers.ext (mul_left_cancel₀ N1 (add_left_cancel e)))
  have inj2 : Function.Injective fun k => dl k / (N : K) := fun k l e => dualLatticeElement_injective ((div_left_inj' N1).1 e)
  rw [th, th, ← inj.tsum_eq, ← inj2.tsum_eq, Summable.tsum_prod (by exact (summable_mul_gaussian (HasLevel₃.good h) p u).comp_injective inj), tsum_fintype]
  · simp only [ψ, h.2.2, tsum_mul_left, (coset p u h.1 _).2]
    have this (k) : FT N Φ (dl k / N) * GG p.inv (-u) (mixedEmbedding K (dl k / N)) =
        ((√|(discr K : ℝ)| * (N : ℝ) ^ Module.finrank ℚ K)⁻¹ : ℝ) * ∑ j, Φ (r j) *
          ((eT (r j * (dl k / N)) : ℂ) * GG p.inv (-u) (mixedEmbedding K (dl k / N))) := by
      rw [FT, if_pos ((traceChar_eq_one_iff_mem_dualLattice_div h.1 _).2 ⟨k, rfl⟩), finsum_eq_sum_of_fintype, mul_assoc, Finset.sum_mul]
      simp only [mul_assoc, r]
    simp only [this]
    rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ => (coset p u h.1 _).1.mul_left _]
    simp only [tsum_mul_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro y hy
    exact (traceChar_eq_one_iff_mem_dualLattice_div h.1 y).1 (by by_contra h'; exact hy (by simp only [FT, if_neg h', zero_mul]))
  · intro x hx
    obtain ⟨a, ha⟩ := h.2.1 x (left_ne_zero_of_mul hx)
    obtain ⟨c, hc⟩ := red h.1 a
    exact ⟨(Ideal.Quotient.mk _ a, -c), by simp only [ψ, r, hc, ha]; push_cast; field_simp; ring⟩
end BaseChangeAndInduction.TateHarmonicGaussians
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilDeligneTheory.F
open scoped Real Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.TateHarmonicGaussians
open ClassFieldsTheory ClassFieldsTheory.Th LocalCoefficients.GlobalHeckeLFunctions
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem Filter Asymptotics
variable {Φ : K → ℂ} {V : Subgroup Kˣ} {β : logSpace K → ℝ} {t : InfinitePlace K → ℝ}
def thetaSubConstantTerm (p : ArchimedeanSignWeight K) (Φ : K → ℂ) (u : InfinitePlace K → ℝ) : ℂ := th p Φ u - Φ 0 * p.z
lemma hasSum_thetaUnits (h : Good Φ) (p u) : HasSum (fun x : Kˣ => Φ x * GG p u (mixedEmbedding K x)) (thetaSubConstantTerm p Φ u) := by
  have := hasSum_ite_sub_hasSum (summable_mul_gaussian h p u).hasSum 0
  rw [map_zero, G_zero, ← Units.val_injective.hasSum_iff (fun x hx => if_pos (by
    by_contra h; exact hx ⟨Units.mk0 x h, rfl⟩))] at this
  exact this.congr_fun fun x => (if_neg x.ne_zero).symm
lemma continuous_thetaUnits (h : Good Φ) (p) : Continuous (thetaSubConstantTerm p Φ) := by
  refine Continuous.sub (continuous_iff_continuousAt.2 fun u => ?_) continuous_const
  refine (continuousOn_tsum (s := Metric.ball 0 (‖u‖ + 1)) (fun x => (continuous_const.mul
    ((G_cont p).comp₂ continuous_id continuous_const)).continuousOn) ((h.summable_norm_mul_exp_neg_sq (Real.exp_pos (-(‖u‖ + 1)))).mul_left p.C)
    fun x v hv => ?_).continuousAt (Metric.isOpen_ball.mem_nhds (by simp))
  rw [mul_left_comm]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact G_le p (Real.exp_pos _).le (fun w => (Real.exp_le_exp.2 (neg_le_neg (mem_ball_zero_iff.1 hv).le)).trans
    (exp_norm v w)) _
lemma term_le (h : Good Φ) (H : Wt V β) (p) {σ : ℝ} (hσ : 1 < σ) : ∃ ρ : Kˣ → ℝ, Summable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
    ∀ (x : Kˣ) z, ‖β z.2 * (Φ x * GG p (AA K z) (mixedEmbedding K x))‖ ≤ ρ x * (Real.exp (-σ * z.1) * |β z.2|) := by
  have n : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  obtain ⟨ρ, h1, h2, h3⟩ := h.rho (b := Module.finrank ℚ K * σ) (by nlinarith)
  obtain ⟨R, hR⟩ := H.2.2.1
  obtain ⟨C, hC⟩ := exp_splittingInverse_lower_bound (K := K) R
  refine ⟨fun x => p.C * (ρ x * Real.exp (Module.finrank ℚ K * σ * C)), ((h1.comp_injective Units.val_injective).mul_right _).mul_left _,
    fun x => mul_nonneg p.C_pos.le (mul_nonneg (h2 _) (Real.exp_pos _).le), fun x z => ?_⟩
  by_cases b0 : β z.2 = 0
  · simp [b0]
  have := h3 x x.ne_zero _ (Real.exp_pos (z.1 / Module.finrank ℚ K - C))
  rw [← Real.exp_mul, show (z.1 / Module.finrank ℚ K - C) * -(Module.finrank ℚ K * σ) =
    Module.finrank ℚ K * σ * C + -σ * z.1 by field_simp; ring, Real.exp_add] at this
  have g : ‖GG p (AA K z) (mixedEmbedding K (x : K))‖ ≤ p.C * Real.exp (-(Real.exp (z.1 / Module.finrank ℚ K - C) * ‖mixedEmbedding K (x : K)‖) ^ 2) :=
    G_le p (Real.exp_pos _).le (hC z.1 z.2 (hR _ b0)) (mixedEmbedding K (x : K))
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
  have C0 := p.C_pos
  calc _ ≤ |β z.2| * (‖Φ x‖ * (p.C * Real.exp (-(Real.exp (z.1 / Module.finrank ℚ K - C) * ‖mixedEmbedding K (x : K)‖) ^ 2))) := by gcongr
    _ = p.C * (‖Φ x‖ * Real.exp (-(Real.exp (z.1 / Module.finrank ℚ K - C) * ‖mixedEmbedding K (x : K)‖) ^ 2)) * |β z.2| := by ring
    _ ≤ p.C * (ρ x * (Real.exp (Module.finrank ℚ K * σ * C) * Real.exp (-σ * z.1))) * |β z.2| := by gcongr
    _ = _ := by ring
lemma norm_thetaUnits_le (h : Good Φ) (H : Wt V β) (p) {σ : ℝ} (hσ : 1 < σ) : ∃ C, 0 ≤ C ∧
    ∀ z, ‖β z.2 * thetaSubConstantTerm p Φ (AA K z)‖ ≤ C * (Real.exp (-σ * z.1) * |β z.2|) := by
  obtain ⟨ρ, h1, h2, h3⟩ := term_le h H p hσ
  exact ⟨∑' x, ρ x, tsum_nonneg h2, fun z => ((hasSum_thetaUnits h p _).mul_left _).norm_le_of_bounded
    (h1.hasSum.mul_right _) fun x => h3 x z⟩
lemma meas_aux (h : Good Φ) (H : Wt V β) (p) (τ : ℝ) :
    AEStronglyMeasurable (fun h => β h * thetaSubConstantTerm p Φ (AA K (τ, h))) volume :=
  ((measurable_ofReal.comp H.1).mul ((continuous_thetaUnits h p).comp (by fun_prop)).measurable).aestronglyMeasurable
lemma integrable_weight_mul_thetaUnits (h : Good Φ) (H : Wt V β) (p) (τ : ℝ) : Integrable fun h => β h * thetaSubConstantTerm p Φ (AA K (τ, h)) := by
  obtain ⟨C, -, hC⟩ := norm_thetaUnits_le h H p one_lt_two
  exact ((H.int.abs.const_mul (Real.exp (-2 * τ))).const_mul C).mono' (meas_aux h H p τ) (.of_forall fun h => hC (τ, h))
def cc (t : InfinitePlace K → ℝ) (h : logSpace K) : ℂ := el t (AA K (0, h))
lemma cc_cont : Continuous (cc t) := (continuous_expLinearChar t).comp (by fun_prop)
lemma cc_mul (h) (z : ℂ) : ‖cc t h * z‖ = ‖z‖ := by rw [norm_mul, cc, norm_expLinearChar, one_mul]
lemma cc_add (a b) : cc t (a + b) = cc t a * cc t b := by rw [cc, cc, cc, ← expLinearChar_add, ← map_add]; simp
lemma cc_neg (a) : cc (-t) a = cc t (-a) := by rw [cc, cc, expLinearChar_neg, ← map_neg]; simp
def GsT (p : ArchimedeanSignWeight K) (t : InfinitePlace K → ℝ) (Φ : K → ℂ) (β : logSpace K → ℝ) (τ : ℝ) : ℂ :=
  ∫ h, cc t h * (β h * thetaSubConstantTerm p Φ (AA K (τ, h)))
lemma aestronglyMeasurable_twisted_thetaUnits (h : Good Φ) (H : Wt V β) (p) (τ : ℝ) :
    AEStronglyMeasurable (fun h => cc t h * (β h * thetaSubConstantTerm p Φ (AA K (τ, h)))) volume :=
  cc_cont.aestronglyMeasurable.mul (meas_aux h H p τ)
lemma integrable_twisted_thetaUnits (h : Good Φ) (H : Wt V β) (p) (τ : ℝ) : Integrable fun h => cc t h * (β h * thetaSubConstantTerm p Φ (AA K (τ, h))) :=
  (integrable_weight_mul_thetaUnits h H p τ).mono (aestronglyMeasurable_twisted_thetaUnits h H p τ) (.of_forall fun _ => (cc_mul _ _).le)
lemma continuous_twistedThetaIntegral (h : Good Φ) (H : Wt V β) (p) : Continuous (GsT p t Φ β) := by
  obtain ⟨C, C0, hC⟩ := norm_thetaUnits_le h H p one_lt_two
  refine continuous_iff_continuousAt.2 fun τ => continuousAt_of_dominated (.of_forall (aestronglyMeasurable_twisted_thetaUnits h H p)) ?_
    ((H.int.abs.const_mul (Real.exp (-2 * (τ - 1)))).const_mul C) (.of_forall fun a =>
      (continuous_const.mul (continuous_const.mul ((continuous_thetaUnits h p).comp (by fun_prop)))).continuousAt)
  filter_upwards [Ioi_mem_nhds (sub_one_lt τ)] with t ht
  refine .of_forall fun a => (cc_mul _ _).le.trans ((hC (t, a)).trans ?_)
  have : τ - 1 < t := ht
  gcongr C * (Real.exp ?_ * _); linarith
lemma twistedThetaIntegral_isBigO (h : Good Φ) (H : Wt V β) (p) (r : ℝ) : (fun x => GsT p t Φ β (Real.log x)) =O[atTop] (· ^ r) := by
  obtain ⟨C, C0, hC⟩ := norm_thetaUnits_le h H p (lt_max_of_lt_left one_lt_two : 1 < max 2 (-r))
  refine .of_bound (C * ∫ h, |β h|) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  refine (norm_integral_le_of_norm_le ((H.int.abs.const_mul (Real.exp (-max 2 (-r) * Real.log x))).const_mul C)
    (.of_forall fun h => (cc_mul _ _).le.trans (hC (Real.log x, h)))).trans ?_
  rw [integral_const_mul, integral_const_mul, mul_comm (Real.exp _), ← mul_assoc, Real.norm_of_nonneg (by positivity),
    Real.rpow_def_of_pos (by linarith), mul_comm _ r]
  have : 0 ≤ ∫ h, |β h| := integral_nonneg fun _ => abs_nonneg _
  have := Real.log_nonneg hx
  gcongr; linarith [le_max_right 2 (-r)]
set_option maxHeartbeats 800000 in
theorem unfoldT (h : Good Φ) (H : Wt (IntegerUnitsSubgroup K) β) (p) (ht : ∑ w, t w = 0)
    (hi : ∀ e ∈ IntegerUnitsSubgroup K, ∀ x, Φ (e * x) * sg p t (e : K) = Φ x)
    {J : ℝ} (hJ : ∀ F : (InfinitePlace K → ℝ) → ℂ, ∫ z, F (AA K z) = J * ∫ u, F u) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun q => wK K * J * c0 K * ArchimedeanGammaProduct p t s * DtT p t Φ s q) (∫ τ : ℝ, cexp (s * τ) * GsT p t Φ β τ) := by
  have : Countable Kˣ := Units.val_injective.countable
  have : (volume : Measure (ℝ × logSpace K)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set δ := (s.re - 1) / 2 with hδ
  have δ0 : 0 < δ := by linarith
  obtain ⟨ρ1, a1, b1, c1⟩ := term_le h H p (σ := s.re - δ) (by linarith)
  obtain ⟨ρ2, a2, b2, c2⟩ := term_le h H p (σ := s.re + δ) (by linarith)
  let B : ℝ × logSpace K → ℝ := fun z => Real.exp (-δ * |z.1|) * |β z.2|
  have Bi : Integrable B := (int_abs δ0).mul_prod H.int.abs
  let T : Kˣ → ℝ × logSpace K → ℂ := fun x z =>
    cexp (s * z.1) * (cc t z.2 * (β z.2 * (Φ x * GG p (AA K z) (mixedEmbedding K x))))
  have Tb (x z) : ‖T x z‖ ≤ (ρ1 x + ρ2 x) * B z := by
    have := b1 x; have := b2 x
    simp only [T, B]; rw [norm_mul, cc_mul, norm_exp, re_mul_ofReal]
    rcases le_total 0 z.1 with hz | hz
    · refine (mul_le_mul_of_nonneg_left (c2 x z) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add, abs_of_nonneg hz,
        show s.re * z.1 + -(s.re + δ) * z.1 = -δ * z.1 by ring]
      gcongr; linarith
    · refine (mul_le_mul_of_nonneg_left (c1 x z) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add, abs_of_nonpos hz,
        show s.re * z.1 + -(s.re - δ) * z.1 = -δ * -z.1 by ring]
      gcongr; linarith
  have mb : Measurable fun z : ℝ × logSpace K => (β z.2 : ℂ) := measurable_ofReal.comp (H.1.comp measurable_snd)
  have mc : Measurable fun z : ℝ × logSpace K => cc t z.2 := (cc_cont.comp continuous_snd).measurable
  have me : Measurable fun z : ℝ × logSpace K => cexp (s * z.1) := by fun_prop
  have Tm (x) : AEStronglyMeasurable (T x) volume := (me.mul (mc.mul (mb.mul (continuous_const.mul
    ((G_cont p).comp₂ (AA K).continuous continuous_const)).measurable))).aestronglyMeasurable
  have Ti (x) : Integrable (T x) := (Bi.const_mul _).mono' (Tm x) (.of_forall (Tb x))
  have Ts (z : ℝ × logSpace K) : HasSum (fun x => T x z) (cexp (s * z.1) * (cc t z.2 * (β z.2 * thetaSubConstantTerm p Φ (AA K z)))) :=
    (((hasSum_thetaUnits h p _).mul_left _).mul_left _).mul_left _
  have a := a1.add a2
  have S := hasSum_integral_of_dominated_convergence (fun x z => (ρ1 x + ρ2 x) * B z) Tm (fun x => .of_forall (Tb x))
    (.of_forall fun z => a.mul_right _) (by simp only [tsum_mul_right]; exact Bi.const_mul _) (.of_forall Ts)
  have Si : Integrable fun z : ℝ × logSpace K => cexp (s * z.1) * (cc t z.2 * (β z.2 * thetaSubConstantTerm p Φ (AA K z))) :=
    (Bi.const_mul _).mono' (me.mul (mc.mul (mb.mul ((continuous_thetaUnits h p).comp (AA K).continuous).measurable))).aestronglyMeasurable
      (.of_forall fun z => (Ts z).norm_le_of_bounded (a.hasSum.mul_right _) fun x => Tb x z)
  rw [Measure.volume_eq_prod, integral_prod _ Si, ← Measure.volume_eq_prod] at S
  simp only [integral_const_mul] at S
  refine ((qe (IntegerUnitsSubgroup K)).hasSum_iff.2 S).prod_fiberwise fun q => ?_
  let φ : ℝ × logSpace K → ℂ := fun z => Φ (q.out : Kˣ) *
    (GG p (AA K z) (mixedEmbedding K (q.out : Kˣ)) * (cexp (s * nu (AA K z)) * el t (AA K z)))
  let U : IntegerUnitsSubgroup K → ℝ × logSpace K → ℂ := fun e z => β (z.2 - lam ((e : Kˣ) : K)) * φ z
  have TU (e : IntegerUnitsSubgroup K) (z) : U e z = T (qe (IntegerUnitsSubgroup K) (q, e)) (z - (0, lam ((e : Kˣ) : K))) := by
    obtain ⟨e, he⟩ := e
    have := hi e he (q.out : Kˣ)
    obtain ⟨ε, rfl⟩ := he
    have e1 : AA K (0, lam ((Units.map (algebraMap (𝓞 K) K).toMonoidHom ε : Kˣ) : K)) =
        lg ((Units.map (algebraMap (𝓞 K) K).toMonoidHom ε : Kˣ) : K) := splittingInverse_unit ε
    have e3 : ∀ l, cc t (z.2 - l) = el t (AA K z) * el (-t) (AA K (0, l)) := fun l => by
      rw [sub_eq_add_neg, cc_add, ← cc_neg, expLinearChar_eq_of_sum_eq_zero ht z]; rfl
    change _ = T (q.out * _) _
    simp only [T, U, φ, Units.val_mul, mul_comm (q.out : Kˣ).1, map_mul, G_unit p _ (Units.ne_zero _), map_sub, e1,
      logNorm_splittingInverse₂, Prod.fst_sub, Prod.snd_sub, sub_zero, e3]
    erw [sub_add_cancel]
    rw [← this, sg]; ring
  have Ui (e) : Integrable (U e) := by rw [funext (TU e)]; exact (Ti _).comp_sub_right _
  have := hasSum_integral_of_summable_integral_norm Ui (by
    have e (x c) : ∫ z, ‖T x (z - c)‖ = ∫ z, ‖T x z‖ := integral_sub_right_eq_self (fun z => ‖T x z‖) c
    simp only [TU, e]
    refine .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun e => ?_)
      ((a.comp_injective ((qe (IntegerUnitsSubgroup K)).injective.comp (Prod.mk_right_injective q))).mul_right (∫ z, B z))
    rw [← integral_const_mul]
    exact integral_mono (Ti _).norm (Bi.const_mul _) (Tb _))
  have e2 (z) : ∑' e, U e z = wK K * φ z := ((hasSum_ofReal.2 (H.2.2.2 z.2)).mul_right (φ z)).tsum_eq
  simp only [e2] at this
  simp only [TU, integral_sub_right_eq_self, φ, integral_const_mul] at this
  rw [hJ fun u => GG p u (mixedEmbedding K (q.out : Kˣ)) * (cexp (s * nu u) * el t u),
    mellin_gaussian_eq_archimedeanGammaProduct p t (Units.ne_zero _) (by linarith)] at this
  convert this using 1
  · rfl
  · rw [DtT]; ring
end BaseChangeAndInduction.TateHarmonicGaussians
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilDeligneTheory.F
open scoped Real Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.TateHarmonicGaussians
open ClassFieldsTheory ClassFieldsTheory.Th LocalCoefficients.GlobalHeckeLFunctions
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem Filter Asymptotics
variable {Φ : K → ℂ} {V : Subgroup Kˣ} {β : logSpace K → ℝ} {t : InfinitePlace K → ℝ}
lemma sgn_sq (p : ArchimedeanSignWeight K) {e : K} (he : e ≠ 0) : sgn p e * sgn p.inv e = 1 := by
  have a : ClassFieldsTheory.sgn p.1 e * ClassFieldsTheory.sgn p.1 e = 1 := ClassFieldsTheory.Th.sgn_sq p.1 he
  have b : (∏ w : ComplexPlace₃ K, cu (p.2 w) (w.1.embedding e)) * ∏ w : ComplexPlace₃ K, cu (-p.2 w) (w.1.embedding e) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ => ?_
    have : cu (p.2 w) (w.1.embedding e) ≠ 0 := by
      intro c; have := norm_angularChar (p.2 w) ((map_ne_zero w.1.embedding).2 he); simp [c] at this
    rw [angularChar_neg, mul_inv_cancel₀ this]
  rw [sgn, sgn, mul_mul_mul_comm]
  exact (congrArg₂ (· * ·) a b).trans (by simp)
lemma archimedeanSign_mul_inv (p : ArchimedeanSignWeight K) {e : K} (he : e ≠ 0) : sg p t e * sg p.inv (-t) e = 1 := by
  rw [sg, sg, mul_mul_mul_comm, sgn_sq p he, neg_neg, expLinearChar_neg, ← expLinearChar_add, neg_add_cancel, expLinearChar_zero, mul_one]
def F0T (p : ArchimedeanSignWeight K) (t : InfinitePlace K → ℝ) (Φ : K → ℂ) (β : logSpace K → ℝ) : ℂ :=
  (∫ h, cc t h * β h) * (Φ 0 * p.z)
def ThetaSeriesWithZeroTerm (p : ArchimedeanSignWeight K) (t : InfinitePlace K → ℝ) (Φ : K → ℂ) (β : logSpace K → ℝ) (r : ℝ) : ℂ :=
  GsT p t Φ β (Real.log r) + F0T p t Φ β
lemma thetaSeriesWithZeroTerm_eq_integral (h : Good Φ) (H : Wt V β) (p r) : ThetaSeriesWithZeroTerm p t Φ β r = ∫ h, cc t h * (β h * th p Φ (AA K (Real.log r, h))) := by
  have i : Integrable fun h => cc t h * (β h : ℂ) := H.int.ofReal.mono
    (cc_cont.aestronglyMeasurable.mul (measurable_ofReal.comp H.1).aestronglyMeasurable) (.of_forall fun _ => (cc_mul _ _).le)
  rw [ThetaSeriesWithZeroTerm, F0T, GsT, ← integral_mul_const, ← integral_add (integrable_twisted_thetaUnits h H p _) (i.mul_const _)]
  congr 1; ext a; simp only [thetaSubConstantTerm]; ring
lemma locallyIntegrableOn_thetaSeriesWithZeroTerm (h : Good Φ) (H : Wt V β) (p) : LocallyIntegrableOn (ThetaSeriesWithZeroTerm p t Φ β) (Ioi 0) :=
  ContinuousOn.locallyIntegrableOn (((continuous_twistedThetaIntegral h H p).comp_continuousOn
    (Real.continuousOn_log.mono fun _ hx => ne_of_gt hx)).add continuousOn_const) measurableSet_Ioi
def thetaWeakFEPair {N : ℕ} (h : Lev N Φ) (H : Wt V β) (p : ArchimedeanSignWeight K) (t : InfinitePlace K → ℝ) : WeakFEPair ℂ where
  f := ThetaSeriesWithZeroTerm p t Φ β
  g := ThetaSeriesWithZeroTerm p.inv (-t) (FT N Φ) fun h => β (-h)
  k := 1
  ε := p.eps
  f₀ := F0T p t Φ β
  g₀ := F0T p.inv (-t) (FT N Φ) fun h => β (-h)
  hf_int := locallyIntegrableOn_thetaSeriesWithZeroTerm (HasLevel₃.good h) H p
  hg_int := locallyIntegrableOn_thetaSeriesWithZeroTerm (HasLevel₃.good_fourierTransform h) H.neg p.inv
  hk := one_pos
  hε := p.eps_ne
  h_feq x hx := by
    rw [thetaSeriesWithZeroTerm_eq_integral (HasLevel₃.good h) H, thetaSeriesWithZeroTerm_eq_integral (HasLevel₃.good_fourierTransform h) H.neg, smul_eq_mul, ← integral_const_mul, ← integral_neg_eq_self]
    congr 1; ext a
    rw [theta_functional_equation₂ h, logNorm_splittingInverse₂, ← map_neg, one_div, Real.log_inv, Prod.neg_mk, neg_neg, neg_neg, Real.exp_log hx, Real.rpow_one,
      cc_neg]
    ring
  hf_top r := by simpa [ThetaSeriesWithZeroTerm] using twistedThetaIntegral_isBigO (HasLevel₃.good h) H p r
  hg_top r := by simpa [ThetaSeriesWithZeroTerm] using twistedThetaIntegral_isBigO (HasLevel₃.good_fourierTransform h) H.neg p.inv r
lemma archimedeanGammaProduct_ne_zero (p : ArchimedeanSignWeight K) {s : ℂ} (hs : 0 < s.re) : ArchimedeanGammaProduct p t s ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => ?_) (Finset.prod_ne_zero_iff.2 fun w _ => Gammaℝ_ne_zero_of_re_pos ?_)
  · have hn : (0 : ℝ) ≤ ((p.2 w).natAbs : ℝ) := by positivity
    have hz : 0 < (s + t w * I / 2 + ((p.2 w).natAbs : ℂ) / 2).re := by
      have : (s + t w * I / 2 + ((p.2 w).natAbs : ℂ) / 2).re = s.re + ((p.2 w).natAbs : ℝ) / 2 := by simp
      rw [this]; positivity
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hz) (Gammaℝ_ne_zero_of_re_pos (by simp at hz ⊢; linarith))
  · split_ifs <;> simp <;> linarith
lemma wt_ind : Wt (IntegerUnitsSubgroup K) ind := LocalCoefficients.GlobalHeckeLFunctions.wt_ind
theorem thetaT (K : Type) [Field K] [NumberField K] :
  ∀ (N : ℕ) (Φ : K → ℂ) (p : ArchimedeanSignWeight K) (t : InfinitePlace K → ℝ), Lev N Φ → ∑ w, t w = 0 →
  (∀ e ∈ IntegerUnitsSubgroup K, ∀ x, Φ (e * x) * sg p t (e : K) = Φ x) → ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * ArchimedeanGammaProduct p t s * ∑' q, DtT p t Φ s q ∧
      g s = s * (1 - s) * ArchimedeanGammaProduct p.inv (-t) s * ∑' q, DtT p.inv (-t) (FT N Φ) s q) ∧
    (∀ s, f s = p.eps * g (1 - s)) := by
  obtain ⟨J, J0, hJ⟩ := integral_comp_splittingInverse (K := K)
  set κ : ℂ := wK K * J * c0 K with hκ
  have κ0 : κ ≠ 0 := mul_ne_zero (mul_ne_zero (by exact_mod_cast torsionCount_pos.ne') (by exact_mod_cast J0.ne')) c0_ne
  refine fun N Φ p t h ht hi => ?_
  have H := wt_ind (K := K)
  have hi' : ∀ e ∈ IntegerUnitsSubgroup K, ∀ x, FT N Φ (e * x) * sg p.inv (-t) (e : K) = FT N Φ x := fun e he => by
    have := hi e he
    obtain ⟨ε, rfl⟩ := he
    exact FT_unit_mul_mul_inv_eq h (archimedeanSign_mul_inv p (Units.ne_zero _)) ε this
  have key {q : ArchimedeanSignWeight K} {Ψ : K → ℂ} {γ} {t} (ht : ∑ w, t w = 0) (g : Good Ψ) (Hγ : Wt (IntegerUnitsSubgroup K) γ)
      (i : ∀ e ∈ IntegerUnitsSubgroup K, ∀ x, Ψ (e * x) * sg q t (e : K) = Ψ x) {s : ℂ} (hs : 1 < s.re) :
      κ⁻¹ * (s * (1 - s) * (∫ τ : ℝ, cexp (s * τ) * GsT q t Ψ γ τ)) =
        s * (1 - s) * ArchimedeanGammaProduct q t s * ∑' q', DtT q t Ψ s q' := by
    have := unfoldT g Hγ q ht i hJ hs
    rw [← this.tsum_eq, tsum_mul_left, ← hκ]; field_simp
  refine ⟨fun s => κ⁻¹ * ent (thetaWeakFEPair h H p t) s, fun s => κ⁻¹ * ent (thetaWeakFEPair h H p t).symm s, (ent_diff _).const_mul _,
    (ent_diff _).const_mul _, fun s hs => ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [← key ht (HasLevel₃.good h) H hi hs, ← ent_eq (thetaWeakFEPair h H p t) rfl (fun r => add_sub_cancel_right _ _) hs]
  · rw [← key (t := -t) (by simp [ht]) (HasLevel₃.good_fourierTransform h) H.neg hi' hs,
      ← ent_eq (thetaWeakFEPair h H p t).symm rfl (fun r => add_sub_cancel_right _ _) hs]
  · simp only [entireCompletion_functional_equation (thetaWeakFEPair h H p t) rfl s, mul_left_comm κ⁻¹]; rfl
end BaseChangeAndInduction.TateHarmonicGaussians
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.TateHarmonicGaussians
open ClassFieldsTheory ClassFieldsTheory.H LocalCoefficients.GlobalHeckeLFunctions
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {k : Fld} [NumberField k] {ω : IdeleGroup₄ k →* ℂˣ} {p : ArchimedeanSignWeight k} {t : InfinitePlace k → ℝ}
def Sg (p : ArchimedeanSignWeight k) (a : IdeleGroup₄ k) : ℂ := (∏ w ∈ p.1, (SignType.sign (a.1.1 w : ℝ) : ℂ)) * ∏ w : ClassFieldsTheory.Th.ComplexPlace₃ k, cu (-p.2 w) (a.1.2 w : ℂ)
def ArchimedeanLogPositivePart (t : InfinitePlace k → ℝ) (a : IdeleGroup₄ k) : ℝ := (∑ w : RealInfinitePlace₂ k, t w * Real.log |(a.1.1 w : ℝ)|) + ∑ w : ClassFieldsTheory.Th.ComplexPlace₃ k, t w * Real.log ‖(a.1.2 w : ℂ)‖
structure HasInfinityType (ω : IdeleGroup₄ k →* ℂˣ) (p : ArchimedeanSignWeight k) (t : InfinitePlace k → ℝ) : Prop where
  cont : Continuous ω
  triv : ∀ u, ω (principalIdele₄ k u) = 1
  un : ∀ a, ‖(ω a : ℂ)‖ = 1
  sum : ∑ w, t w = 0
  split : ∀ a, (ω a : ℂ) = Sg p a * Complex.exp (Complex.I * (ArchimedeanLogPositivePart t a : ℝ)) * wf ω a
lemma sg2 (p : ArchimedeanSignWeight k) (a : IdeleGroup₄ k) : Sg p a * Sg p.inv a = 1 := by
  have a1 : (∏ w ∈ p.1, (SignType.sign (a.1.1 w : ℝ) : ℂ)) * (∏ w ∈ p.1, (SignType.sign (a.1.1 w : ℝ) : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ => ?_
    rcases (a.1.1 w).ne_zero.lt_or_gt with l | l
    · simp [sign_neg l]
    · simp [sign_pos l]
  have a2 : (∏ w : ClassFieldsTheory.Th.ComplexPlace₃ k, cu (-p.2 w) (a.1.2 w : ℂ)) * ∏ w : ClassFieldsTheory.Th.ComplexPlace₃ k, cu (- -p.2 w) (a.1.2 w : ℂ) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ => ?_
    have : cu (-p.2 w) (a.1.2 w : ℂ) ≠ 0 := by
      intro c; have := norm_angularChar (-p.2 w) (a.1.2 w).ne_zero; rw [c] at this; simp at this
    rw [angularChar_neg (- p.2 w), mul_inv_cancel₀ this]
  rw [Sg, Sg, mul_mul_mul_comm]
  exact (congrArg₂ (· * ·) a1 a2).trans (by simp)
lemma Lg_neg_left (t : InfinitePlace k → ℝ) (a : IdeleGroup₄ k) : ArchimedeanLogPositivePart (-t) a = -ArchimedeanLogPositivePart t a := by
  simp [ArchimedeanLogPositivePart]; ring
lemma Lg_principal_idele (t : InfinitePlace k → ℝ) (u : kˣ) : ArchimedeanLogPositivePart t (principalIdele₄ k u) = ∑ w, t w * Th.lg (u : k) w := by
  rw [InfinitePlace.sum_eq_sum_add_sum, ArchimedeanLogPositivePart]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Th.lg, ← InfinitePlace.norm_embedding_of_isReal w.2]; rfl
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Th.lg, ← InfinitePlace.norm_embedding_eq]; rfl
variable (h : HasInfinityType ω p t)
include h
lemma HasInfinityType.inv : HasInfinityType ω⁻¹ p.inv (-t) := ⟨h.cont.inv, by simp [h.triv], by simp [h.un], by simp [h.sum], fun a => by
  have s := sg2 p a
  have s0 : Sg p a ≠ 0 := left_ne_zero_of_mul_eq_one s
  rw [wf_inv, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, h.split, mul_inv, mul_inv, ← Complex.exp_neg, Lg_neg_left,
    eq_inv_of_mul_eq_one_right s]
  simp⟩
lemma continuous_localComponent₇ (v) : Continuous (lc ω v) := h.cont.comp (B.continuous_localIdele₄ v)
lemma hasProd_localComponent (a : IdeleGroup₄ k) : HasProd (fun v => (lc ω v (ec v a) : ℂ)) (wf ω a) :=
  ((Units.continuous_val.comp h.cont).tendsto _).comp (tends_prod a) |>.congr fun S => by
    simp only [Function.comp, map_prod, Units.coe_prod]; rfl
lemma conductor_localComponent_eq_zero_iff {v} : cond (ptV k v) (lc ω v) = 0 ↔ UnrAt ω v := cond_zero (continuous_localComponent₇ h v)
lemma eventually_conductor_localComponent_eq_zero : ∀ᶠ v in cofinite, cond (ptV k v) (lc ω v) = 0 := by
  have : ∀ v : ClassFieldsTheory.Pl k, ∃ u ∈ CompletionUnits v, ‖(ω (atI v u) : ℂ) - 1‖ < 1 / 2 → UnrAt ω v := fun v => by
    by_cases c : UnrAt ω v
    · exact ⟨1, one_mem _, fun _ => c⟩
    · by_contra! H
      exact c fun u hu => Units.ext (no_small fun n => by simpa using (H _ (pow_mem hu n)).1)
  choose u hu hu' using this
  have T := tendsto_idele_one₂ (l := cofinite) (f := fun v : ClassFieldsTheory.Pl k => atI v (u v)) (fun v => (isLocalIdeleAtFinitePlace_localIdele v _).1) (.of_forall fun v w => by
    by_cases e : w = v
    · rw [e, (isLocalIdeleAtFinitePlace_localIdele v _).self]; exact mem_completionUnits_iff_valued.1 (hu v)
    · rw [(isLocalIdeleAtFinitePlace_localIdele v _).ne e]; simp) fun w => (Set.finite_singleton w).eventually_cofinite_notMem.mono
      fun v hv => (isLocalIdeleAtFinitePlace_localIdele v (u v)).ne fun e => hv e.symm
  have := ((Units.continuous_val.comp h.cont).tendsto' 1 1 (by simp)).comp T
    (Metric.ball_mem_nhds (1 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [this] with v hv
  exact (conductor_localComponent_eq_zero_iff h).2 (hu' v (by simpa [dist_eq_norm] using hv))
lemma wf_principal (u : kˣ) : wf ω (principalIdele₄ k u) = sg p t (u : k) := by
  have e := h.inv.split (principalIdele₄ k u)
  rw [h.inv.triv, wf_inv, Units.val_one, eq_mul_inv_iff_mul_eq₀ (wf_ne _), one_mul] at e
  rw [e, sg, el]
  congr 1
  · simp only [Sg, ArchimedeanSignWeight.inv, neg_neg, sgn, ClassFieldsTheory.sgn]; rfl
  · rw [Lg_principal_idele]
lemma norm_heckeCoefficient_le_one (v) : ‖hc ω v‖ ≤ 1 := by
  unfold hc; split_ifs
  · exact (h.un _).le
  · simp
lemma localTestFamily_almost_everywhere (a : IdeleGroup₄ k) : IsIntegerIndicatorAlmostEverywhere (fm ω a) := ((eventually_conductor_localComponent_eq_zero h).and (order_component_eventually_eq_zero a)).mono fun v e => by
  funext y
  simp only [fm, phi, if_pos e.1, ind_mul, e.2, add_zero]
lemma exists_level_localTestFamily (a : IdeleGroup₄ k) (v) : ∃ m, HasSupportAndPeriodLevel m (fm ω a v) := ⟨_, (hasSupportAndPeriodLevel_characterTestFunction (continuous_localComponent₇ h v)).scale _⟩
lemma exists_gamma_factor : ∃ γ, HasConductorOrder ω γ := by
  obtain ⟨γ, e⟩ := ideleDivisor_surjective (k := k) (Finsupp.ofSupportFinite
    (fun v => (cond (ptV k v) (lc ω v) + nPsi (ptV k v) (ps v) : ℤ))
    (eventually_cofinite.1 (((eventually_conductor_localComponent_eq_zero h).and (psi'.ae k)).mono fun v e => by simp [e.1, e.2])))
  exact ⟨γ, fun v => DFunLike.congr_fun e v⟩
lemma eventually_localConstant_eq_one : ∀ᶠ v in cofinite, tl ω v = 1 ∧ cond (ptV k v) (lc ω v) = 0 ∧ nPsi (ptV k v) (ps v) = 0 :=
  ((eventually_conductor_localComponent_eq_zero h).and (psi'.ae k)).mono fun v e => ⟨by
    rw [tl, tate_unr (continuous_localComponent₇ h v) e.1 (γ := 1) (by rw [e.2]; simp [od]), e.2, ← vol, vol_one e.2]; simp, e⟩
lemma hasProd_localConstant : HasProd (tl ω) (∏' v, tl ω v) ∧ ∏' v, tl ω v ≠ 0 := by
  obtain ⟨T, hT⟩ := ex_fin (eventually_localConstant_eq_one h)
  have := hasProd_prod_of_ne_finset_one (L := .unconditional _) fun v hv => (hT v hv).1
  rw [this.tprod_eq]
  exact ⟨this, Finset.prod_ne_zero_iff.2 fun v _ => tateNe _ _ _ _ (psi_good _) inferInstance (continuous_localComponent₇ h v)⟩
lemma eventually_prod_epsilon_eq {γ} (hγ : HasConductorOrder ω γ) : ∀ᶠ S : Finset (ClassFieldsTheory.Pl k) in atTop, ∀ s,
    ∏ v ∈ S, ClassFieldsTheory.heckeLocalEpsilon k ω s v = (∏' v, tl ω v) * ab γ s := by
  obtain ⟨T, hT⟩ := ex_fin (eventually_localConstant_eq_one h)
  have e : ∀ s v, ClassFieldsTheory.heckeLocalEpsilon k ω s v = tl ω v * ((ptV k v).q : ℂ) ^ (-(od (ec v γ) : ℂ) * s) := fun s v => by
    rw [ClassFieldsTheory.heckeLocalEpsilon, E.tate_mul_normQuasicharacter, hγ, ← Real.rpow_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_intCast,
      ← Complex.ofReal_neg, Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _), Int.cast_neg]; rfl
  filter_upwards [eventually_ge_atTop T] with S hS s
  refine (hasProd_prod_of_ne_finset_one (L := .unconditional _) fun v hv => ?_).unique
    (((hasProd_localConstant h).1.mul (ab_has γ s)).congr_fun (e s))
  have := hT v fun e => hv (hS e)
  rw [e, hγ, this.1, this.2.1, this.2.2]; simp
lemma localTestFamily_local_fourier {γ} (hγ : HasConductorOrder ω γ) (a : IdeleGroup₄ k) (y : k) : LocalFunctionProduct₂ (hat (fm ω a)) y =
    ab a (-1) * (ab γ 1 * wf ω⁻¹ γ * (∏' v, tl ω v) * LocalFunctionProduct₂ (fm ω⁻¹ (γ / a)) y) := by
  refine (hasProd_localFunctionProduct₂ (localTestFamily_almost_everywhere h a).hat y).unique (((ab_has a (-1)).mul ((((ab_has γ 1).mul
    (hasProd_localComponent (h.inv) γ)).mul (hasProd_localConstant h).1).mul (hasProd_localFunctionProduct₂ (localTestFamily_almost_everywhere (h.inv) _) y))).congr_fun fun v => ?_)
  have e := int_mul (dx := mu v) (ec v a) fun z => phi (lc ω v) z * ps v (z * ((ec v a : (ptV k v).K)⁻¹ * al v y))
  simp only [mul_assoc, mul_left_comm (ec v a : (ptV k v).K), inv_mul_cancel_left₀ (ec v a).ne_zero] at e
  simp only [hat, fm]
  rw [e, phi_hat (psi_good _) (continuous_localComponent₇ h v) (hγ v), lc_inv, map_div, ← Complex.cpow_intCast, ← Complex.cpow_intCast]
  simp [tl, div_eq_mul_inv, mul_assoc]
lemma localTestFamily_fourier_transform {γ} (hγ : HasConductorOrder ω γ) (a : IdeleGroup₄ k) : ∃ N, Lev N (LocalFunctionProduct₂ (fm ω a)) ∧ FT N (LocalFunctionProduct₂ (fm ω a)) = fun y =>
    (Cst k * ab a (-1) * (ab γ 1 * wf ω⁻¹ γ * ∏' v, tl ω v)) * LocalFunctionProduct₂ (fm ω⁻¹ (γ / a)) y := by
  obtain ⟨N, h1, h2⟩ := fourierTransform_localFunctionProduct (localTestFamily_almost_everywhere h a) (exists_level_localTestFamily h a)
  exact ⟨N, h1, h2.trans (funext fun y => by rw [localTestFamily_local_fourier h hγ]; ring)⟩
lemma localTestFamily_unit_invariant (a : IdeleGroup₄ k) : ∀ e ∈ IntegerUnitsSubgroup k, ∀ y, LocalFunctionProduct₂ (fm ω a) (e * y) * sg p t (e : k) = LocalFunctionProduct₂ (fm ω a) y := by
  intro e he y
  rw [← wf_principal h]
  refine ((hasProd_localFunctionProduct₂ (localTestFamily_almost_everywhere h a) _).mul (hasProd_localComponent h _)).unique ((hasProd_localFunctionProduct₂ (localTestFamily_almost_everywhere h a) _).congr_fun fun v => ?_)
  simp only [fm]
  rw [map_mul, ← coe_localUnit_eq_toCompletion, mul_left_comm, ← component_principal_eq_localUnit, phi_unit (continuous_localComponent₇ h v) (mem_unitIdeles_iff_order_eq_zero.1 (mem_integerUnitsSubgroup_iff.1 he) v)]
  field_simp
lemma localTestFamily_dirichlet_term (a : IdeleGroup₄ k) (s : ℂ) (q : kˣ ⧸ IntegerUnitsSubgroup k) : wf ω a * ab a s * DtT p t (LocalFunctionProduct₂ (fm ω a)) s q =
    nonnegMonomial (eulerFactorTerm (hc ω) s) (dv (a * principalIdele₄ k q.out)) := by
  have e : wf ω a * ab a s * DtT p t (LocalFunctionProduct₂ (fm ω a)) s q =
      LocalFunctionProduct₂ (fm ω a) (q.out : kˣ) * wf ω (a * principalIdele₄ k q.out) * ab (a * principalIdele₄ k q.out) s := by
    rw [DtT, ← wf_principal h, ← ideleAbsPow_principalIdele, wf_mul]
    simp only [ab, ideleLog_mul₂]; push_cast
    rw [neg_add, add_mul, Complex.exp_add]; ring
  rw [e]
  refine (((hasProd_localFunctionProduct₂ (localTestFamily_almost_everywhere h a) _).mul (hasProd_localComponent h _)).mul (ab_has _ s)).unique
    ((hasProd_prod_of_ne_finset_one (f := fun v => if 0 ≤ dv (a * principalIdele₄ k q.out) v then
      eulerFactorTerm (hc ω) s v ^ (dv (a * principalIdele₄ k q.out) v).toNat else 0) fun v hv => by
        simp [Finsupp.notMem_support_iff.1 hv]).congr_fun fun v => ?_)
  simp only [fm]
  rw [← coe_localUnit_eq_toCompletion, ← component_principal_eq_localUnit, ← Units.val_mul, ← map_mul, phi_val (continuous_localComponent₇ h v) (ex_pi v).choose_spec, ideleDivisor_apply₂]
  simp only [conductor_localComponent_eq_zero_iff h]
  split_ifs with l c
  · rw [eulerFactorTerm, hc, if_pos c, mul_pow, ← Complex.cpow_nat_mul, q_eq]
    congr 2
    rw [← Int.cast_natCast, Int.toNat_of_nonneg l]; ring
  · rw [eulerFactorTerm, hc, if_neg c, zero_mul]
    by_cases z : od (ec v (a * principalIdele₄ k q.out)) = 0
    · rw [z]; simp
    · rw [zero_pow (by omega), zero_mul]
  · simp
lemma lSeries_eq_sum_over_classes {I : Type} [Fintype I] (a : I → IdeleGroup₄ k) (ha : Function.Bijective fun i => (a i : IdeleGroup₄ k ⧸ ZZ k))
    {s : ℂ} (hs : 1 < s.re) :
    EulerProductLFunction (hc ω) s = ∑ i, wf ω (a i) * ab (a i) s * ∑' q, DtT p t (LocalFunctionProduct₂ (fm ω (a i))) s q := by
  have H := (Equiv.ofBijective _ (cls_bij a ha)).hasSum_iff.2 (hasSum_nonnegMonomial_lFunction (norm_heckeCoefficient_le_one h) hs)
  rw [← H.tsum_eq, H.summable.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun q => (localTestFamily_dirichlet_term h _ s q).symm
end BaseChangeAndInduction.TateHarmonicGaussians
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.TateHarmonicGaussians
open ClassFieldsTheory ClassFieldsTheory.H LocalCoefficients.GlobalHeckeLFunctions
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {k : Fld} [NumberField k] {ω : IdeleGroup₄ k →* ℂˣ} {p : ArchimedeanSignWeight k} {τ : InfinitePlace k → ℝ}
lemma hecke_functionalEquation_entire (h : HasInfinityType ω p τ) {γ} (hγ : HasConductorOrder ω γ) : ∃ f g : ℂ → ℂ,
    Differentiable ℂ f ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * ArchimedeanGammaProduct p τ s * EulerProductLFunction (hc ω) s ∧
      g s = s * (1 - s) * ArchimedeanGammaProduct p.inv (-τ) s * EulerProductLFunction (hc ω⁻¹) s) ∧
    (∀ s, f s = Cst k * (p.eps * ((∏' v, tl ω v) * ab γ s) * g (1 - s))) := by
  have H := thetaT k
  have := Fintype.ofFinite (IdeleGroup₄ k ⧸ ZZ k)
  let a : IdeleGroup₄ k ⧸ ZZ k → IdeleGroup₄ k := Quotient.out
  have ha : ∀ i, (a i : IdeleGroup₄ k ⧸ ZZ k) = i := QuotientGroup.out_eq'
  choose N hN hF using localTestFamily_fourier_transform h hγ
  choose F G dF dG h1 h2 using fun i => H (N (a i)) _ p τ (hN (a i)) h.sum (localTestFamily_unit_invariant h (a i))
  simp only [hF] at h1
  have t0 := (hasProd_localConstant h).2
  have C0 : (Cst k : ℂ) ≠ 0 := by exact_mod_cast cst_pos.ne'
  set t := ∏' v, tl ω v
  set K : IdeleGroup₄ k → ℂ := fun b => Cst k * ab b (-1) * (ab γ 1 * wf ω⁻¹ γ * t) with hK
  have K0 : ∀ b, K b ≠ 0 := fun b => by simp [hK, C0, ab_ne, wf_ne, t0]
  have da : ∀ b : IdeleGroup₄ k, Differentiable ℂ (ab b) := fun b => by unfold ab; fun_prop
  refine ⟨fun s => ∑ i, wf ω (a i) * ab (a i) s * F i s,
    fun s => ∑ i, wf ω⁻¹ (γ / a i) * ab (γ / a i) s * ((K (a i))⁻¹ * G i s), by fun_prop, by fun_prop,
    fun s hs => ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [lSeries_eq_sum_over_classes h a (by simp only [ha]; exact Function.bijective_id) hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(h1 i s hs).1]; ring
  · rw [lSeries_eq_sum_over_classes (h.inv) (fun i => γ / a i) (by
      simp only [QuotientGroup.mk_div, ha]; exact (Equiv.divLeft (γ : IdeleGroup₄ k ⧸ ZZ k)).bijective) hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ q, DtT p.inv (-τ) (fun y => K (a i) * LocalFunctionProduct₂ (fm ω⁻¹ (γ / a i)) y) s q =
      K (a i) * DtT p.inv (-τ) (LocalFunctionProduct₂ (fm ω⁻¹ (γ / a i))) s q := fun q => by simp only [DtT, mul_assoc]
    rw [(h1 i s hs).2, funext this, tsum_mul_left]
    have := K0 (a i)
    field_simp
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : wf ω (γ / a i) * wf ω (a i) = wf ω γ := by rw [← wf_mul, div_mul_cancel]
    have e2 : ab (a i) s * (ab (a i) (-1) * ab γ 1) = ab γ s * ab (γ / a i) (1 - s) := by
      simp only [ab, ideleLog_div₂, ← Complex.exp_add]; congr 1; push_cast; ring
    have := wf_ne (ω := ω) (γ / a i)
    have := wf_ne (ω := ω) (a i)
    have := ab_ne (a i) (-1)
    have := ab_ne γ 1
    rw [h2, hK, wf_inv, wf_inv, ← e1, mul_assoc, eq_div_of_mul_eq (mul_ne_zero (ab_ne _ _) (ab_ne _ _)) e2]
    field_simp
theorem hfe (h : HasInfinityType ω p τ) : ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * ArchimedeanGammaProduct p τ s * EulerProductLFunction (hc ω) s ∧
      g s = s * (1 - s) * ArchimedeanGammaProduct p.inv (-τ) s * EulerProductLFunction (hc ω⁻¹) s) ∧
    (∀ s, f s = (∏ᶠ v, ClassFieldsTheory.heckeLocalEpsilon k ω s v) * p.eps * g (1 - s)) ∧ ∀ s, ∏ᶠ v, ClassFieldsTheory.heckeLocalEpsilon k ω s v ≠ 0 := by
  obtain ⟨γ, hγ⟩ := exists_gamma_factor h
  obtain ⟨f, g, df, dg, h1, h2⟩ := hecke_functionalEquation_entire h hγ
  simp only [cst_one theta k, one_mul] at h2
  obtain ⟨T, hT⟩ := ex_fin (eventually_localConstant_eq_one h)
  obtain ⟨S, hS, hS'⟩ := ((eventually_prod_epsilon_eq h hγ).and (eventually_ge_atTop T)).exists
  have key (s : ℂ) : ∏ᶠ v, ClassFieldsTheory.heckeLocalEpsilon k ω s v = (∏' v, tl ω v) * ab γ s := by
    rw [← hS, finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by_contra fun c => hv ?_]
    have := hT v fun e => c (hS' e)
    rw [ClassFieldsTheory.heckeLocalEpsilon, E.tate_mul_normQuasicharacter]
    change tl ω v * (((_ : ℝ) ^ (-((cond (ptV k v) (lc ω v) : ℤ) + nPsi (ptV k v) (ps v))) : ℝ) : ℂ) ^ s = 1
    rw [this.1, this.2.1, this.2.2]; simp
  refine ⟨f, g, df, dg, h1, fun s => ?_, fun s => ?_⟩
  · rw [h2, key]; ring
  · rw [key]; exact mul_ne_zero (hasProd_localConstant h).2 (ab_ne _ _)
end BaseChangeAndInduction.TateHarmonicGaussians
end
end
