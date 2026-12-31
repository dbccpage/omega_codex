import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.RecursiveContinuation

open Complex

namespace GeneralLinearForms.Proofs₂.VanishingOrderLeibniz
open GeneralLinearForms.ArchimedeanModels

theorem cd {F : ℂ → ℂ} (h : Differentiable ℂ F) (n : ℕ) (s : ℂ) : ContDiffAt ℂ n F s := (h.contDiff (n := n)).contDiffAt

theorem leib (φ F : ℂ → ℂ) (s₀ : ℂ) (ν : ℕ) (hφ : Differentiable ℂ φ) (hF : Differentiable ℂ F) (h0 : ∀ m < ν, iteratedDeriv m F s₀ = 0) :
    iteratedDeriv ν (fun s => φ s * F s) s₀ = φ s₀ * iteratedDeriv ν F s₀ := by
  rw [iteratedDeriv_fun_mul (cd hφ ν s₀) (cd hF ν s₀), Finset.sum_eq_single 0]
  · simp
  · intro i hi h
    rw [h0 (ν - i) (by have := Finset.mem_range.1 hi; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos ν)) h

theorem main : LeadingCoefficientLinearRelations := by
  intro V _ _ H s₀ ν ℓ hH hT A S φ w v hφ hv
  obtain ⟨h0, h1, _⟩ := hT
  rw [h1 v]
  have e : H v = fun s => ∑ a ∈ S, φ a s * H (w a) s := funext hv
  rw [e, iteratedDeriv_fun_sum (f := fun a s => φ a s * H (w a) s) fun a ha => cd ((hφ a ha).mul (hH (w a))) ν s₀]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [leib (φ a) (H (w a)) s₀ ν (hφ a ha) (hH _) (h0 _), h1]

end GeneralLinearForms.Proofs₂.VanishingOrderLeibniz
