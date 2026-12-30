import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.PicardTorsionFinite
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.Divisible

noncomputable section

open Polynomial

namespace PadicSections
namespace K

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem ClTorA_setup (hF : B.IsFunField K F) :
    ∃ (_ : Algebra (RatFunc K) F), IsScalarTower K (RatFunc K) F ∧
      FiniteDimensional (RatFunc K) F := by
  obtain ⟨⟨s, hs⟩, ⟨x, hx, halg⟩, -⟩ := hF
  have hinj : Function.Injective (Polynomial.aeval x : K[X] →ₐ[K] F) :=
    transcendental_iff_injective.mp hx
  have hnz := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj
  let ψ : RatFunc K →ₐ[K] F := RatFunc.liftAlgHom (Polynomial.aeval x) hnz
  have hψX : ψ RatFunc.X = x := by
    have h1 := RatFunc.liftAlgHom_apply_div (Polynomial.aeval x) hnz Polynomial.X 1
    rw [map_one, div_one, map_one, div_one, Polynomial.aeval_X] at h1
    rw [← RatFunc.algebraMap_X]; exact h1
  letI : Algebra (RatFunc K) F := ψ.toRingHom.toAlgebra
  have hT : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := RatFunc K) (A := F)
      fun c => (ψ.commutes c).symm
  have hLe : IntermediateField.adjoin K ({x} : Set F) ≤ ψ.fieldRange := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨RatFunc.X, hψX⟩
  have halg2 : ∀ a : F, IsAlgebraic (RatFunc K) a := fun a =>
    PadicSections.V.PiDFin_ext ψ (fun _ => rfl) _ hLe a (halg.isAlgebraic a)
  have htop : IntermediateField.adjoin (RatFunc K) (s : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin K (s : Set F) ≤
        (IntermediateField.adjoin (RatFunc K) (s : Set F)).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      exact (IntermediateField.mem_restrictScalars K).2 (IntermediateField.subset_adjoin _ _ hw)
    have hz : z ∈ IntermediateField.adjoin K (s : Set F) := by
      rw [hs]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_restrictScalars K).1 (hle hz)
  have hfd : FiniteDimensional (RatFunc K) (IntermediateField.adjoin (RatFunc K) (s : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun a _ => (halg2 a).isIntegral
  have htf : FiniteDimensional (RatFunc K) (⊤ : IntermediateField (RatFunc K) F) := htop ▸ hfd
  exact ⟨_, hT, IntermediateField.topEquiv.toLinearEquiv.finiteDimensional⟩

theorem ClTorA_fin0 [CharZero K] [IsAlgClosed K] (hF : B.IsFunField K F) (N : ℕ) (hN : 1 ≤ N) :
    Finite (B.Pic0Tors K F N) :=
  (PadicSections.V.PiDFin_tors hF N hN).to_subtype

theorem picZero_divisible_of_charZero [CharZero K] [IsAlgClosed K] (hF : B.IsFunField K F) (N : ℕ) (hN : 1 ≤ N) :
    ∀ x : B.PicardZero K F, ∃ y : B.PicardZero K F, N • y = x := by
  obtain ⟨_, hT, hfd⟩ := ClTorA_setup hF
  exact divisible_of_divisible_prime (fun p hp a => exists_prime_smul_eq_pic0 p hp a) N hN

end

end K
end PadicSections
