import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.UniformizerIdele

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def lT (D : G k n) : Module.End ℂ (G k n → ℂ) where
  toFun Θ g := Θ (D * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lT_pow_apply (D : G k n) (j : ℕ) (Θ : G k n → ℂ) : (lT D ^ j) Θ = fun g => Θ (D ^ j * g) := by
  induction j with
  | zero => funext g; simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]; funext g; rw [pow_succ, mul_assoc]; rfl

theorem aeval_apply (D : G k n) (Q : Polynomial ℂ) (Θ : G k n → ℂ) (g : G k n) :
    Polynomial.aeval (lT D) Q Θ g = ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * Θ (D ^ j * g) := by
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, lT_pow_apply]; rfl

theorem pow_mem' (T : Module.End ℂ (G k n → ℂ)) (N : Submodule ℂ (G k n → ℂ)) (hT : ∀ x ∈ N, T x ∈ N) (j : ℕ) :
    ∀ x ∈ N, (T ^ j) x ∈ N := by
  induction j with
  | zero => intro x hx; simpa using hx
  | succ j ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hT _ (ih x hx)

theorem aeval_mem (T : Module.End ℂ (G k n → ℂ)) (N : Submodule ℂ (G k n → ℂ)) (hT : ∀ x ∈ N, T x ∈ N)
    (Q : Polynomial ℂ) {x : G k n → ℂ} (hx : x ∈ N) : Polynomial.aeval T Q x ∈ N := by
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  exact N.sum_mem fun j _ => N.smul_mem _ (pow_mem' T N hT j x hx)

def mgS (r : ℕ) : Submodule ℂ (G k n → ℂ) where
  carrier := {x | HasModerateGrowthOfOrder r x}
  zero_mem' := ⟨continuous_const, 0, fun g => by simp⟩
  add_mem' := fun {x y} hx hy => by
    obtain ⟨c1, C1, h1⟩ := hx; obtain ⟨c2, C2, h2⟩ := hy
    exact ⟨c1.add c2, C1 + C2, fun g => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h1 g) (h2 g))⟩
  smul_mem' := fun c x hx => by
    obtain ⟨c1, C1, h1⟩ := hx
    exact ⟨c1.const_smul c, ‖c‖ * C1, fun g => by
      rw [Pi.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 g) (norm_nonneg c)⟩

theorem MG_left_translate (hH : AdelicHeightRules k n) (D : G k n) {r : ℕ} {x : G k n → ℂ} (hx : HasModerateGrowthOfOrder r x) : HasModerateGrowthOfOrder r (lT D x) := by
  obtain ⟨hc, C, hC⟩ := hx
  refine ⟨hc.comp (continuous_const.mul continuous_id), max C 0 * hh D ^ r, fun g => ?_⟩
  have h1 := (hH.one D).2.2.2 g
  have h2 : 0 ≤ hh g := le_trans zero_le_one (hH.one g).1
  have h3 : 0 ≤ hh (D * g) := le_trans zero_le_one (hH.one _).1
  have h4 : 0 ≤ max C 0 := le_max_right _ _
  calc ‖x (D * g)‖ ≤ C * hh (D * g) ^ r := hC _
    _ ≤ max C 0 * hh (D * g) ^ r := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h3 r)
    _ ≤ max C 0 * (hh D * hh g) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h1 r) h4
    _ = max C 0 * hh D ^ r * hh g ^ r := by rw [mul_pow]; ring

end
end GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
