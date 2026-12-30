import Mathlib

namespace PadicSections
namespace G

variable {R F A : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field F] [Algebra R F]
  [IsFractionRing R F] [Field A] [Algebra F A] [Algebra R A] [IsScalarTower R F A]

theorem exists_integral_polynomial_same_stabilizer [IsAlgClosed A] [Algebra.IsAlgebraic F A] (β : A) (hβ : IsSeparable F β) :
    ∃ (Q : Polynomial R) (β' : A), Q.Monic ∧ (Q.map (algebraMap R A)).Separable ∧
      (Q.map (algebraMap R A)).eval β' = 0 ∧ (∀ σ : A ≃ₐ[F] A, σ β' = β' ↔ σ β = β) ∧
      ∀ α, (Q.map (algebraMap R A)).eval α = 0 → ∃ σ : A ≃ₐ[F] A, σ β' = α := by
  have : IsAlgClosure F A := ⟨inferInstance, inferInstance⟩
  have : Normal F A := IsAlgClosure.normal F A
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (R := R) (Rₘ := F)
    (nonZeroDivisors R) β (Algebra.IsIntegral.isIntegral β)
  set c : F := algebraMap R F (m : R) with hc
  have hβ' : m • β = algebraMap F A c * β := by
    rw [Submonoid.smul_def, Algebra.smul_def, hc, ← IsScalarTower.algebraMap_apply]
  have hc0 : algebraMap F A c ≠ 0 := by
    rw [map_ne_zero, hc]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors m.2
  set b := m • β with hb
  refine ⟨minpoly R b, b, minpoly.monic hm, ?_, ?_, ?_, ?_⟩
  · have hF := minpoly.isIntegrallyClosed_eq_field_fractions' F hm
    have hmap : (minpoly R b).map (algebraMap R A) = (minpoly F b).map (algebraMap F A) := by
      rw [hF, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [hmap]
    apply Polynomial.Separable.map
    have hs : b ∈ separableClosure F A := by
      rw [hβ']
      exact (separableClosure F A).mul_mem
        ((mem_separableClosure_iff).2 (isSeparable_algebraMap (F := F) (K := A) c))
        ((mem_separableClosure_iff).2 hβ)
    exact (mem_separableClosure_iff).1 hs
  · rw [Polynomial.eval_map_algebraMap]
    exact minpoly.aeval R b
  · intro σ
    rw [hβ', map_mul, AlgEquiv.commutes]
    constructor
    · intro h; exact mul_left_cancel₀ hc0 h
    · intro h; rw [h]
  · intro α hα
    have hF := minpoly.isIntegrallyClosed_eq_field_fractions' F hm
    have hmap : (minpoly R b).map (algebraMap R A) = (minpoly F b).map (algebraMap F A) := by
      rw [hF, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [hmap, Polynomial.eval_map_algebraMap] at hα
    have he : minpoly F b = minpoly F α :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (Algebra.IsIntegral.isIntegral b)) hα
        (minpoly.monic (Algebra.IsIntegral.isIntegral b))
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := A)).1 he.symm
    exact ⟨σ, hσ⟩

end G
end PadicSections
