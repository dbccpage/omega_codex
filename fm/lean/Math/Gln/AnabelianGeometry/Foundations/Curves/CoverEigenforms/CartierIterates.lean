import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem sh_eq_apply_of_fixes_coordinate {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    (γ : C.F ≃ₐ[Ω] C.F) (hγ : γ Δ.t₀ = Δ.t₀) (h : C.F) : Δ.sh γ h = γ h := by
  unfold CoordinateDerivation₂.sh
  rw [hγ, Δ.h₁, mul_one]

theorem cartier_iterate_mem_differentials {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (p : ℕ)
    (hOm : ∀ (D : C.Dv) (h : C.F), h ∈ Δ.FormsWithBoundedPoles (p • D) → Δ.CartierOperator p h ∈ Δ.FormsWithBoundedPoles D) (E : ℕ) :
    ∀ e ≤ E, ∀ (D : C.Dv) (h : C.F), h ∈ Δ.FormsWithBoundedPoles (p ^ E • D) → (Δ.CartierOperator p)^[e] h ∈ Δ.FormsWithBoundedPoles (p ^ (E - e) • D) := by
  intro e
  induction e with
  | zero => intro _ D h hh; simpa using hh
  | succ e ih =>
    intro he D h hh
    rw [Function.iterate_succ_apply']
    have h1 := ih (by omega) D h hh
    have h2 : p ^ (E - e) • D = p • (p ^ (E - (e + 1)) • D) := by
      rw [← mul_smul, show E - e = (E - (e + 1)) + 1 from by omega, pow_succ, mul_comm]
    rw [h2] at h1
    exact hOm _ _ h1

theorem iterate_mem_of_mapsTo {α : Type} (f : α → α) (S : Set α) (hS : ∀ x ∈ S, f x ∈ S) (e : ℕ) :
    ∀ x ∈ S, f^[e] x ∈ S := by
  induction e with
  | zero => intro x hx; simpa using hx
  | succ e ih => intro x hx; rw [Function.iterate_succ_apply']; exact hS _ (ih x hx)

end PadicSections.G.Mv
