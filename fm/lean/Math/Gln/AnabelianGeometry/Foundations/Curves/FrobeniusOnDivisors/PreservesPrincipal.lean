import Gln.AnabelianGeometry.Foundations.Curves.Divisors.DegreeSubSingle
import Gln.AnabelianGeometry.Foundations.Curves.DivisorDescent.AutomorphismAction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def frobeniusPullbackDivisor {κ F : Type} [Field κ] [Field F] [Algebra κ F] (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F)
    (E : B.HDiv κ F) : B.HDiv κ F := (q : ℤ) • Finsupp.equivMapDomain fr.symm E

theorem frobeniusPullbackDivisor_apply {κ F : Type} [Field κ] [Field F] [Algebra κ F] (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F)
    (E : B.HDiv κ F) (x : B.HPlace κ F) : frobeniusPullbackDivisor q fr E x = q * E (fr x) := by
  simp [frobeniusPullbackDivisor, Finsupp.equivMapDomain_apply]

theorem frobeniusPullbackDivisor_add {κ F : Type} [Field κ] [Field F] [Algebra κ F] (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F)
    (E E' : B.HDiv κ F) : frobeniusPullbackDivisor q fr (E + E') = frobeniusPullbackDivisor q fr E + frobeniusPullbackDivisor q fr E' := by
  ext x; simp [frobeniusPullbackDivisor_apply, mul_add]

theorem frobeniusPullbackDivisor_neg {κ F : Type} [Field κ] [Field F] [Algebra κ F] (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F)
    (E : B.HDiv κ F) : frobeniusPullbackDivisor q fr (-E) = -frobeniusPullbackDivisor q fr E := by
  ext x; simp [frobeniusPullbackDivisor_apply]

theorem frobeniusPullbackDivisor_sub {κ F : Type} [Field κ] [Field F] [Algebra κ F] (q : ℕ) (fr : B.HPlace κ F ≃ B.HPlace κ F)
    (E E' : B.HDiv κ F) : frobeniusPullbackDivisor q fr (E - E') = frobeniusPullbackDivisor q fr E - frobeniusPullbackDivisor q fr E' := by
  ext x; simp [frobeniusPullbackDivisor_apply, mul_sub]

theorem dvF_eq {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    {f : F} {E : B.HDiv κ F} (hf : f ≠ 0) (hE : B.IsDivOf κ F f E) : dvF κ f = E :=
  DivisorAutomorphismAction.isDivOf_unique hF (RiemannRochSpaceMembership.isDivOf_functionDivisor hF hf) hE

theorem frobeniusPullbackDivisor_mem_principal {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    (q : ℕ) (φ : F →ₐ[κ] F) (fr : B.HPlace κ F ≃ B.HPlace κ F)
    (hdv : ∀ (f : F) (x : B.HPlace κ F), f ≠ 0 → dvF κ (φ f) x = q * dvF κ f (fr x))
    {E : B.HDiv κ F} (hE : E ∈ B.Prin κ F) : frobeniusPullbackDivisor q fr E ∈ B.Prin κ F := by
  obtain ⟨f, hf, hfE⟩ := hE
  have h1 : dvF κ f = E := dvF_eq hF hf hfE
  have hφ : φ f ≠ 0 := by
    intro h0; apply hf; exact (injective_iff_map_eq_zero φ).1 φ.toRingHom.injective f h0
  refine ⟨φ f, hφ, ?_⟩
  have h2 : frobeniusPullbackDivisor q fr E = dvF κ (φ f) := by
    ext x; rw [frobeniusPullbackDivisor_apply, hdv f x hf, h1]
  rw [h2]; exact RiemannRochSpaceMembership.isDivOf_functionDivisor hF hφ

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
