import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.LeftTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem lT_apply (D : G k n) (x : G k n → ℂ) (g : G k n) : lT D x g = x (D * g) := rfl

theorem hecke_lin (hc : SymmetricFunctions.St_cos) (v : Pl k) (j : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hj : j ≤ n)
    (c : ℂ) (φ φ' : G k n → ℂ) (g : G k n) :
    hecke v (blockScalarDiagonal j ϖ) (c • φ + φ') g = c * hecke v (blockScalarDiagonal j ϖ) φ g + hecke v (blockScalarDiagonal j ϖ) φ' g := by
  have hf := GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace.orb_fin hc v j ϖ hϖ hj
  simp only [hecke]
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf,
    finsum_mem_eq_finite_toFinset_sum _ hf, Finset.mul_sum, ← Finset.sum_add_distrib]
  rfl

theorem sat_lin (hc : SymmetricFunctions.St_cos) {v : Pl k} {φ φ' : G k n → ℂ} {a : Multiset ℂ} (c : ℂ) (h : Sat v φ a) (h' : Sat v φ' a) :
    Sat v (c • φ + φ') a := by
  refine ⟨h.1, fun x hx g => ?_, fun ϖ hϖ j hj g => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, h.2.1 x hx g, h'.2.1 x hx g]
  · rw [hecke_lin hc v j ϖ hϖ hj, h.2.2 ϖ hϖ j hj g, h'.2.2 ϖ hϖ j hj g]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem sat_lT_of_sat (D : G k n) {v : Pl k} {x : G k n → ℂ} {a : Multiset ℂ} (h : Sat v x a) : Sat v (lT D x) a := by
  refine ⟨h.1, fun κ hκ g => ?_, fun ϖ hϖ j hj g => ?_⟩
  · simp only [lT_apply, ← mul_assoc]; exact h.2.1 κ hκ (D * g)
  · have := h.2.2 ϖ hϖ j hj (D * g)
    simp only [hecke, lT_apply, mul_assoc] at this ⊢; exact this

def satakeParameterSubmodule (hc : SymmetricFunctions.St_cos) (S' : Finset (Pl k)) (a : Sys k) (hcard : ∀ v ∉ S', (a v).card = n) :
    Submodule ℂ (G k n → ℂ) where
  carrier := {x | ∀ v ∉ S', Sat v x (a v)}
  zero_mem' := fun v hv => ⟨hcard v hv, fun _ _ _ => rfl, fun ϖ _ j _ g => by simp [hecke]⟩
  add_mem' := fun {x y} hx hy v hv => by simpa using sat_lin hc 1 (hx v hv) (hy v hv)
  smul_mem' := fun c x hx v hv => by
    have h0 : Sat v (0 : G k n → ℂ) (a v) := ⟨hcard v hv, fun _ _ _ => rfl, fun ϖ _ j _ g => by simp [hecke]⟩
    simpa using sat_lin hc c (hx v hv) h0

end
end GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
