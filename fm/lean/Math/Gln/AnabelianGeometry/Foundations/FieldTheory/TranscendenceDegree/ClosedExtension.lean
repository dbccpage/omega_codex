import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.Embedding

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem exists_algClosed_algebraic_over_independent (κ₀ : Type) [Field κ₀] (N : ℕ) : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
    (_ : Algebra κ₀ Ω) (t : Fin N → Ω), AlgebraicIndependent κ₀ t ∧
    Algebra.IsAlgebraic (Algebra.adjoin κ₀ (Set.range t)) Ω := by
  let P := MvPolynomial (Fin N) κ₀
  let K := FractionRing P
  let Ω := AlgebraicClosure K
  let t : Fin N → Ω := fun i => algebraMap P Ω (MvPolynomial.X i)
  have hφ : (MvPolynomial.aeval t : P →ₐ[κ₀] Ω) = IsScalarTower.toAlgHom κ₀ P Ω := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    rfl
  have hinjP : Function.Injective (algebraMap P Ω) := by
    rw [IsScalarTower.algebraMap_eq P K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective P K)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, t, ?_, ?_⟩
  · have h := (MvPolynomial.algebraicIndependent_X (Fin N) κ₀).map' (f := IsScalarTower.toAlgHom κ₀ P Ω) hinjP
    exact h
  · have hK : Algebra.IsAlgebraic P K := IsLocalization.isAlgebraic (R := P) (S := K) (M := nonZeroDivisors P)
    refine ⟨fun x => ?_⟩
    have h1 : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
    have h2 : IsAlgebraic P x := IsAlgebraic.restrictScalars (R := P) h1
    let φ : P →ₐ[κ₀] Ω := MvPolynomial.aeval t
    letI : Algebra P φ.range := φ.rangeRestrict.toRingHom.toAlgebra
    have : IsScalarTower P φ.range Ω := IsScalarTower.of_algebraMap_eq fun p => by
      show algebraMap P Ω p = (MvPolynomial.aeval t) p
      rw [hφ]
      rfl
    have hinj : Function.Injective (algebraMap P φ.range) := by
      intro a b hab
      have : (MvPolynomial.aeval t) a = (MvPolynomial.aeval t) b := congrArg Subtype.val hab
      rw [hφ] at this
      exact hinjP this
    have h3 : IsAlgebraic φ.range x := h2.extendScalars hinj
    exact h3.tower_top_of_subalgebra_le (MvPolynomial.aeval_range t).le

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
