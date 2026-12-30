import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace NonNilpotentPoint

theorem exists_point (k R : Type) [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (r : R) (hr : ¬ IsNilpotent r) :
    ∃ φ : R →ₐ[k] k, φ r ≠ 0 := by
  let Rr := Localization.Away r
  have : Nontrivial Rr := by
    rw [← not_subsingleton_iff_nontrivial,
      IsLocalization.subsingleton_iff (M := Submonoid.powers r) (S := Rr)]
    rintro ⟨n, hn⟩
    exact hr ⟨n, hn⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Rr
  let K := Rr ⧸ m
  let _ : Field K := Ideal.Quotient.field m
  have : Algebra.FiniteType k K := Algebra.FiniteType.trans (S := Rr) inferInstance inferInstance
  have : Module.Finite k K := finite_of_finite_type_of_isJacobsonRing k K
  have : Algebra.IsAlgebraic k K := Algebra.IsIntegral.isAlgebraic
  let ψ : K →ₐ[k] k := IsAlgClosed.lift
  let χ : Rr →ₐ[k] k := ψ.comp (Ideal.Quotient.mkₐ k m)
  refine ⟨χ.comp (IsScalarTower.toAlgHom k R Rr), ?_⟩
  have hu : IsUnit (algebraMap R Rr r) := IsLocalization.Away.algebraMap_isUnit r
  exact (hu.map χ).ne_zero

end NonNilpotentPoint
end G
end PadicSections
