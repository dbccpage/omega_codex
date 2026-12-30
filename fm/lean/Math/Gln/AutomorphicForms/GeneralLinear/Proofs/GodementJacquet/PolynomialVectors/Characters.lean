import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OrthogonalGroupPolynomialExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem sign_eq (t : ℝˣ) : ((SignType.sign t.val : SignType) : ℝ) = t.val / |t.val| := by
  have h := sign_mul_abs t.val
  have h0 : |t.val| ≠ 0 := abs_ne_zero.2 t.ne_zero
  field_simp; exact h

theorem realUnitCharacter_mul (c : ℕ × ℂ) (a b : ℝˣ) : realQuasiCharacter₂ c (a * b) = realQuasiCharacter₂ c a * realQuasiCharacter₂ c b := by
  unfold realQuasiCharacter₂
  rw [Units.val_mul, sign_mul, SignType.coe_mul, abs_mul,
    Real.log_mul (abs_ne_zero.2 a.ne_zero) (abs_ne_zero.2 b.ne_zero)]
  push_cast
  rw [mul_pow, mul_add, Complex.exp_add]; ring

theorem realUnitCharacter_one (c : ℕ × ℂ) : realQuasiCharacter₂ c 1 = 1 := by
  simp [realQuasiCharacter₂]

theorem realUnitCharacter_of_pos (c : ℕ × ℂ) (t : ℝˣ) (h : 0 < t.val) : realQuasiCharacter₂ c t = cexp (c.2 * Real.log t.val) := by
  unfold realQuasiCharacter₂
  rw [sign_pos h, abs_of_pos h]; simp

theorem realUnitCharacter_of_norm_eq_one (c : ℕ × ℂ) (t : ℝˣ) (h : ‖t.val‖ = 1) : realQuasiCharacter₂ c t = ((t.val : ℝ) : ℂ) ^ c.1 := by
  unfold realQuasiCharacter₂
  rw [Real.norm_eq_abs] at h
  rw [sign_eq, h, div_one, Real.log_one]; simp

theorem continuous_realUnitCharacter (c : ℕ × ℂ) : Continuous (realQuasiCharacter₂ c) := by
  have e : realQuasiCharacter₂ c = fun t : ℝˣ => ((t.val / |t.val| : ℝ) : ℂ) ^ c.1 * cexp (c.2 * (Real.log |t.val| : ℂ)) := by
    funext t; unfold realQuasiCharacter₂; rw [sign_eq]
  rw [e]
  have h1 : Continuous fun t : ℝˣ => t.val := Units.continuous_val
  have h2 : Continuous fun t : ℝˣ => |t.val| := continuous_abs.comp h1
  have hne : ∀ t : ℝˣ, |t.val| ≠ 0 := fun t => abs_ne_zero.2 t.ne_zero
  exact ((Complex.continuous_ofReal.comp (h1.div h2 hne)).pow c.1).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (h2.log hne))))

theorem norm_realUnitCharacter_le (c : ℕ × ℂ) (C : ℕ) (hC : |c.2.re| ≤ C) (t : ℝˣ) :
    ‖realQuasiCharacter₂ c t‖ ≤ max ‖t.val‖ ‖t.val‖⁻¹ ^ C := by
  have ht : 0 < |t.val| := abs_pos.2 t.ne_zero
  have hs : ‖((SignType.sign t.val : SignType) : ℝ)‖ = 1 := by
    rw [sign_eq, Real.norm_eq_abs, abs_div, abs_abs, div_self ht.ne']
  unfold realQuasiCharacter₂
  rw [norm_mul, norm_pow, Complex.norm_real, hs, one_pow, one_mul, Complex.norm_exp]
  rw [Real.norm_eq_abs]
  set M := max |t.val| |t.val|⁻¹ with hM
  have hM1 : 1 ≤ M := by
    rcases le_total 1 |t.val| with h | h
    · exact le_trans h (le_max_left _ _)
    · exact le_trans (one_le_inv₀ ht |>.2 h) (le_max_right _ _)
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hl1 : Real.log |t.val| ≤ Real.log M := Real.log_le_log ht (le_max_left _ _)
  have hl2 : -Real.log |t.val| ≤ Real.log M := by
    rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.2 ht) (le_max_right _ _)
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hre : (c.2 * (Real.log |t.val| : ℂ)).re = c.2.re * Real.log |t.val| := by
    simp [Complex.mul_re]
  rw [hre]
  have hb : c.2.re * Real.log |t.val| ≤ C * Real.log M := by
    have : abs (c.2.re * Real.log |t.val|) ≤ C * Real.log M := by
      rw [abs_mul]
      exact mul_le_mul hC (abs_le.2 ⟨by linarith, hl1⟩) (abs_nonneg _) (Nat.cast_nonneg _)
    exact le_trans (le_abs_self _) this
  calc Real.exp (c.2.re * Real.log |t.val|) ≤ Real.exp (C * Real.log M) := Real.exp_le_exp.2 hb
    _ = M ^ C := by rw [Real.exp_nat_mul, Real.exp_log hM0]

theorem isModerateCharacterFamily_realQuasiCharacter (c : ℕ → ℕ × ℂ) (hc : Bd c) : IsModerateCharacterFamily fun i => realQuasiCharacter₂ (c i) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨⟨⌈C⌉₊, fun i t => norm_realUnitCharacter_le (c i) _ ((hC i).trans (Nat.le_ceil C)) t⟩, fun i => ⟨continuous_realUnitCharacter _, realUnitCharacter_one _, realUnitCharacter_mul _⟩⟩

variable {n : ℕ}

def hh (c : ℕ → ℕ × ℂ) (t : Fin n → ℝˣ) : ℂ :=
  ∏ i : Fin n, realQuasiCharacter₂ (c i.val) (t i) * ((‖((t i : ℝˣ) : ℝ)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)

theorem torusCharacter_mul₂ (c : ℕ → ℕ × ℂ) (t t' : Fin n → ℝˣ) : hh c (t * t') = hh c t * hh c t' := by
  unfold hh
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, realUnitCharacter_mul, Units.val_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  push_cast; ring

theorem hh_eq_prod_pow_of_norm_eq_one (c : ℕ → ℕ × ℂ) (t : Fin n → ℝˣ) (h : ∀ i, ‖(t i).val‖ = 1) :
    hh c t = ∏ i : Fin n, (((t i).val : ℝ) : ℂ) ^ (c i.val).1 := by
  unfold hh
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [realUnitCharacter_of_norm_eq_one _ _ (h i), h i, Real.one_rpow]; simp

theorem torusCharacter_one₂ (c : ℕ → ℕ × ℂ) : hh c (1 : Fin n → ℝˣ) = 1 := by
  rw [hh_eq_prod_pow_of_norm_eq_one c 1 (fun i => by simp)]; simp

theorem torusCharacter_of_pos (c : ℕ → ℕ × ℂ) (t : Fin n → ℝˣ) (h : ∀ i, 0 < (t i).val) :
    hh c t = cexp (∑ i : Fin n, ((c i.val).2 + ((((n : ℝ) - 1) / 2 - i.val : ℝ) : ℂ)) * (Real.log (t i).val : ℂ)) := by
  unfold hh
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [realUnitCharacter_of_pos _ _ (h i), Real.norm_of_nonneg (h i).le, Real.rpow_def_of_pos (h i), Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem smooth_mul_fun {f g : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (hg : IsSmoothOnRealGroup g) : IsSmoothOnRealGroup fun x => f x * g x := fun g0 => by
  obtain ⟨Φ, h1, h2⟩ := hf g0
  obtain ⟨Ψ, h3, h4⟩ := hg g0
  exact ⟨fun x => Φ x * Ψ x, h1.mul h3, fun h => congrArg₂ (· * ·) (h2 h) (h4 h)⟩

theorem smo_comp_cexp {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) : IsSmoothOnRealGroup fun x => cexp (f x) := fun g0 => by
  obtain ⟨Φ, h1, h2⟩ := hf g0
  exact ⟨fun x => cexp (Φ x), h1.cexp, fun h => congrArg cexp (h2 h)⟩

theorem smooth_sum_fun {ι : Type} (s : Finset ι) {F : ι → GL (Fin n) ℝ → ℂ} (hF : ∀ i, IsSmoothOnRealGroup (F i)) :
    IsSmoothOnRealGroup fun x => ∑ i ∈ s, F i x := fun g0 => by
  choose Φ hΦ using fun i => hF i g0
  exact ⟨fun x => ∑ i ∈ s, Φ i x, ContDiffOn.sum fun i _ => (hΦ i).1,
    fun h => Finset.sum_congr rfl fun i _ => (hΦ i).2 h⟩

theorem smo_const_mul (a : ℂ) {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) : IsSmoothOnRealGroup fun x => a * f x := fun g0 => by
  obtain ⟨Φ, h1, h2⟩ := hf g0
  exact ⟨fun x => a * Φ x, contDiffOn_const.mul h1, fun h => congrArg (a * ·) (h2 h)⟩

theorem contDiffOn_mvPolynomial_eval₂ {ι : Type} {m : ℕ} {N : WithTop ℕ∞} {S : Set (Fin m → Fin m → ℝ)} (Φ : ι → (Fin m → Fin m → ℝ) → ℂ)
    (hΦ : ∀ i, ContDiffOn ℝ N (Φ i) S) (P : MvPolynomial ι ℂ) :
    ContDiffOn ℝ N (fun x => MvPolynomial.eval (fun i => Φ i x) P) S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiffOn_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hΦ i)

theorem smo_mvPolynomial_eval {ι : Type} (P : MvPolynomial ι ℂ) {F : ι → GL (Fin n) ℝ → ℂ} (hF : ∀ i, IsSmoothOnRealGroup (F i)) :
    IsSmoothOnRealGroup fun x => MvPolynomial.eval (fun i => F i x) P := fun g0 => by
  choose Φ hΦ using fun i => hF i g0
  exact ⟨fun x => MvPolynomial.eval (fun i => Φ i x) P, contDiffOn_mvPolynomial_eval₂ Φ (fun i => (hΦ i).1) P,
    fun h => congrArg (fun f => MvPolynomial.eval f P) (funext fun i => (hΦ i).2 h)⟩

end GeneralLinearForms.GodementJacquet.OrthogonalGroupPolynomialExtension
