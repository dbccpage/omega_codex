import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_algHom_apply_ne_zero_of_finiteType₂ (k R : Type) [Field k] [IsAlgClosed k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (r : R) (hr : r ≠ 0) :
    ∃ φ : R →ₐ[k] k, φ r ≠ 0 := by
  let S := Localization.Away r
  have hM : Submonoid.powers r ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hr
  haveI : IsDomain S := IsLocalization.isDomain_localization hM
  haveI : Algebra.FiniteType R S := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers r) S
  haveI : Algebra.FiniteType k S := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let Q := S ⧸ m
  letI : Field Q := Ideal.Quotient.field m
  haveI : Algebra.FiniteType k Q := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  haveI : Module.Finite k Q := finite_of_finite_type_of_isJacobsonRing k Q
  haveI : Algebra.IsAlgebraic k Q := Algebra.IsAlgebraic.of_finite k Q
  let ψ : Q →ₐ[k] k := IsAlgClosed.lift
  let φ : R →ₐ[k] k := ψ.comp ((Ideal.Quotient.mkₐ k m).comp (IsScalarTower.toAlgHom k R S))
  refine ⟨φ, ?_⟩
  have hu : IsUnit (algebraMap R S r) := IsLocalization.Away.algebraMap_isUnit r
  have hu' : IsUnit (φ r) := hu.map ((ψ.comp (Ideal.Quotient.mkₐ k m)))
  exact hu'.ne_zero

end G
end PadicSections
