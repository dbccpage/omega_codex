import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

section Sub

variable {p : ℕ} [Fact p.Prime] {kk K Om : Type} [Field kk] [Field K] [Field Om] [Algebra K Om]

def resSub (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Om → AlgebraicClosure kk) (y : Om) (S' : Set (ValuationSubring K)) :
    Submodule (ZMod l) ((Om ≃ₐ[K] Om) → ZMod l) where
  carrier := ContinuousModLCharacterSet om io ep y S'
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => by simp, ⟨⊥, inferInstance, fun _ _ => rfl⟩,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ => by simp⟩
  add_mem' := by
    rintro a b ⟨a1, a2, ⟨E1, hE1, a3⟩, a4, a5⟩ ⟨b1, b2, ⟨E2, hE2, b3⟩, b4, b5⟩
    refine ⟨fun g hg => ?_, fun h₁ h₂ h1 h2 => ?_, ⟨E1 ⊔ E2, inferInstance, fun h hh => ?_⟩,
      fun w hw hS h hh => ?_, fun g h hg hh => ?_⟩
    · simp [a1 g hg, b1 g hg]
    · simp only [Pi.add_apply]; rw [a2 _ _ h1 h2, b2 _ _ h1 h2]; ring
    · simp only [Pi.add_apply]
      rw [a3 h (fun x hx => hh x (le_sup_left (a := E1) hx)),
        b3 h (fun x hx => hh x (le_sup_right (a := E1) hx)), add_zero]
    · simp [a4 w hw hS h hh, b4 w hw hS h hh]
    · simp only [Pi.add_apply]; rw [add_mul, a5 g h hg hh, b5 g h hg hh]
  smul_mem' := by
    rintro c a ⟨a1, a2, ⟨E1, hE1, a3⟩, a4, a5⟩
    refine ⟨fun g hg => ?_, fun h₁ h₂ h1 h2 => ?_, ⟨E1, hE1, fun h hh => ?_⟩,
      fun w hw hS h hh => ?_, fun g h hg hh => ?_⟩
    · simp [a1 g hg]
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [a2 _ _ h1 h2]; ring
    · simp [a3 h hh]
    · simp [a4 w hw hS h hh]
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_assoc, a5 g h hg hh]

theorem resSub_coe (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Om → AlgebraicClosure kk) (y : Om) (S' : Set (ValuationSubring K)) :
    ((resSub om io ep y S' : Submodule (ZMod l) _) : Set ((Om ≃ₐ[K] Om) → ZMod l)) =
      ContinuousModLCharacterSet om io ep y S' := rfl

end Sub

end LFunctionModPrime
end G
end PadicSections
