import Mathlib

namespace PadicSections
namespace G

theorem nonempty_algHom_adjoin_finset_of_isAlgClosed (k Om : Type) [Field k] [IsAlgClosed k] [Field Om] [Algebra k Om]
    (s : Finset Om) : Nonempty (Algebra.adjoin k (s : Set Om) →ₐ[k] k) := by
  classical
  set R := Algebra.adjoin k (s : Set Om)
  have : Algebra.FiniteType k R := by
    rw [← Subalgebra.fg_iff_finiteType]; exact Subalgebra.fg_adjoin_finset s
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field M
  have : Module.Finite k (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ M)
  have : Algebra.IsIntegral k (R ⧸ M) := Algebra.IsIntegral.of_finite k (R ⧸ M)
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := R ⧸ M)
  let e : k ≃ₐ[k] (R ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ M)) hb
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M)⟩

end G
end PadicSections
