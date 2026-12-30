import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Sorting.BruhatDecay
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.IntertwiningConstant.Cancellation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.EntireFunctions.AffineSubstitution

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.BolDifferentialConstant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.Proofs₂.BolIdentity GeneralLinearForms.Proofs₂.InducedFunctionDecay

theorem iterate_db_comp_add {F : ℂ → ℂ} (hF : SO Set.univ F) (a : ℂ) (k : ℕ) : db^[k] (fun w => F (a + w)) = fun w => db^[k] F (a + w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext w
    rw [Function.iterate_succ_apply']
    have := db_comp_holomorphic (F := db^[k] F) (m := fun w => a + w) (m' := 1) (w := w) ((hasDerivAt_id w).const_add a) ((hF.it k).diff trivial)
    simpa using this

theorem iterate_db_const_mul {F : ℂ → ℂ} (hF : SO Set.univ F) (a : ℂ) (k : ℕ) : db^[k] (fun w => a * F w) = fun w => a * db^[k] F w :=
  funext fun w => iterate_dbar_holomorphic_mul_eqOn isOpen_univ (SO.const a) (fun w _ => dbar_const₂ a w) hF k (Set.mem_univ w)

def ee (c : ℂ) (τ : ℂ) : ℂ := ek (-(c * τ))
def h1 (c : ℂ) (τ : ℂ) : ℂ := exp (-(2 * Real.pi * I * c) * τ)
def h2 (c : ℂ) (τ : ℂ) : ℂ := exp ((2 * Real.pi * I * c) * τ)
theorem h1_der (c τ : ℂ) : HasDerivAt (h1 c) (h1 c τ * -(2 * Real.pi * I * c)) τ := by
  unfold h1; simpa using ((hasDerivAt_id τ).const_mul (-(2 * Real.pi * I * c))).cexp
theorem h2_der (c τ : ℂ) : HasDerivAt (h2 c) (h2 c τ * (2 * Real.pi * I * c)) τ := by
  unfold h2; simpa using ((hasDerivAt_id τ).const_mul (2 * Real.pi * I * c)).cexp
theorem exponential_eq_mul_conj (c : ℂ) : ee c = fun τ => h1 c τ * conj (h2 c τ) := by
  funext τ
  unfold ee ek h1 h2
  rw [← Complex.exp_conj, ← Complex.exp_add, dd2]
  congr 1
  have : (((RCLike.re (-(c * τ)) : ℝ)) : ℂ) = (-(c * τ) + conj (-(c * τ))) / 2 := by
    rw [Complex.add_conj]; simp
  rw [this]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring
theorem so_h1 (c : ℂ) : SO Set.univ (h1 c) := so_holo isOpen_univ fun w _ => ⟨_, h1_der c w⟩
theorem so_h2 (c : ℂ) : SO Set.univ (fun w => conj (h2 c w)) := so_anti (so_holo isOpen_univ fun w _ => ⟨_, h2_der c w⟩)
theorem SO_univ_ee (c : ℂ) : SO Set.univ (ee c) := by rw [exponential_eq_mul_conj]; exact (so_h1 c).mul (so_h2 c)
theorem db_ee_eq_conj_mul (c : ℂ) : db (ee c) = fun τ => conj (2 * Real.pi * I * c) * ee c τ := by
  funext τ
  rw [exponential_eq_mul_conj, db_mul_leibniz ((so_h1 c).diff trivial) ((so_h2 c).diff trivial), db_eq_zero_of_hasDerivAt (h1_der c τ), db_conj_of_hasDerivAt (h2_der c τ), map_mul]
  ring
theorem iterate_db_ee (c : ℂ) (k : ℕ) : db^[k] (ee c) = fun τ => conj (2 * Real.pi * I * c) ^ k * ee c τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, db_ee_eq_conj_mul, iterate_db_const_mul (SO_univ_ee c), ih]
    funext τ; ring

theorem int_ne (μ : Measure ℂ) [μ.IsAddHaarMeasure] (c : ℂ) (hc : c ≠ 0) (β : ℂ → ℂ) (hβ : IsSmoothCompactlySupported β) (k : ℕ)
    (h : ∫ τ, β τ * ek (-(c * τ)) ∂μ ≠ 0) : ∫ τ, db^[k] β τ * ek (-(c * τ)) ∂μ ≠ 0 := by
  have so : SO Set.univ β := fun w _ => hβ.1.contDiffAt
  have := integration_by_parts_iterate_dbar μ so hβ.2 k (ee c) (SO_univ_ee c)
  rw [iterate_db_ee] at this
  have e1 : (fun w => conj (2 * Real.pi * I * c) ^ k * ee c w * β w) = fun w => conj (2 * Real.pi * I * c) ^ k * (β w * ek (-(c * w))) := by
    funext w; unfold ee; ring
  have e2 : (fun w => ee c w * db^[k] β w) = fun w => db^[k] β w * ek (-(c * w)) := by funext w; unfold ee; ring
  rw [e1, e2, integral_const_mul] at this
  intro h0
  rw [h0, mul_zero] at this
  refine (mul_ne_zero (pow_ne_zero k ?_) h) this
  simp [Real.pi_ne_zero, hc]

variable {n : ℕ}

theorem permMatrix_mul_exp_single (el : ElementaryMatricesGenerateUnipotent) (π : Equiv.Perm (Fin n)) {a b : Fin n} (hne : a ≠ b) (w : ℂ) :
    pm π * ex (single (π a) (π b) w) = ex (single a b w) * pm π := by
  apply Units.ext; ext i j
  obtain ⟨j, rfl⟩ := π.surjective j
  rw [mul_permMatrix_apply₆, JacquetFunctionalTransitivity.permMatrix_mul_apply₈, val_exp_single_eq_one_add el hne, val_exp_single_eq_one_add el (fun h => hne (π.injective h))]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, π.injective.eq_iff]

theorem exp_single_mul_longWeyl (el : ElementaryMatricesGenerateUnipotent) {q p : Fin n} (hne : q ≠ p) (w : ℂ) :
    ex (single q p w) * wl n = wl n * ex (single (Fin.rev q) (Fin.rev p) w) := by
  have : (wl n : GL (Fin n) ℂ) = pm Fin.revPerm := Units.ext rfl
  rw [this]; exact (permMatrix_mul_exp_single el Fin.revPerm hne w).symm

end GeneralLinearForms.Proofs₂.BolDifferentialConstant
