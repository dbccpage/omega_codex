import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.EmbeddingStatement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem exists_algHom_map_generator_eq_transcendental {κ₀ L Ω : Type} [Field κ₀] [Field L] [Algebra κ₀ L] [Field Ω] [IsAlgClosed Ω] [Algebra κ₀ Ω]
    (x0 : L) (hx : Transcendental κ₀ x0) (halg : Algebra.IsAlgebraic (IntermediateField.adjoin κ₀ {x0}) L)
    (τ : Ω) (hτ : Transcendental κ₀ τ) : ∃ e : L →ₐ[κ₀] Ω, e x0 = τ := by
  have hi1 : Function.Injective (Polynomial.aeval (R := κ₀) x0) := transcendental_iff_injective.mp hx
  have hi2 : Function.Injective (Polynomial.aeval (R := κ₀) τ) := transcendental_iff_injective.mp hτ
  let l1 : RatFunc κ₀ →ₐ[κ₀] L := RatFunc.liftAlgHom (Polynomial.aeval x0)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hi1)
  let l2 : RatFunc κ₀ →ₐ[κ₀] Ω := RatFunc.liftAlgHom (Polynomial.aeval τ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hi2)
  have hl1 : ∀ p : Polynomial κ₀, l1 (algebraMap _ _ p) = Polynomial.aeval x0 p := by
    intro p
    have := RatFunc.liftAlgHom_apply_div (Polynomial.aeval x0)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hi1) p 1
    simpa using this
  have hl2 : ∀ p : Polynomial κ₀, l2 (algebraMap _ _ p) = Polynomial.aeval τ p := by
    intro p
    have := RatFunc.liftAlgHom_apply_div (Polynomial.aeval τ)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hi2) p 1
    simpa using this
  letI : Algebra (RatFunc κ₀) L := l1.toRingHom.toAlgebra
  letI : Algebra (RatFunc κ₀) Ω := l2.toRingHom.toAlgebra
  have : IsScalarTower κ₀ (RatFunc κ₀) L := IsScalarTower.of_algebraMap_eq fun a => (l1.commutes a).symm
  have : IsScalarTower κ₀ (RatFunc κ₀) Ω := IsScalarTower.of_algebraMap_eq fun a => (l2.commutes a).symm
  have hS : Algebra.IsAlgebraic (Algebra.adjoin κ₀ {x0}) L :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).mp halg
  let eq0 := (AlgEquiv.ofInjective (Polynomial.aeval (R := κ₀) x0) hi1).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval κ₀ x0).symm)
  letI : Algebra (Algebra.adjoin κ₀ {x0}) (RatFunc κ₀) :=
    ((algebraMap (Polynomial κ₀) (RatFunc κ₀)).comp eq0.symm.toRingHom).toAlgebra
  have : IsScalarTower (Algebra.adjoin κ₀ {x0}) (RatFunc κ₀) L := by
    refine IsScalarTower.of_algebraMap_eq fun y => ?_
    show (y : L) = l1 (algebraMap _ _ (eq0.symm y))
    rw [hl1]
    have := eq0.apply_symm_apply y
    exact (congrArg Subtype.val this).symm
  have hinj : Function.Injective (algebraMap (Algebra.adjoin κ₀ {x0}) (RatFunc κ₀)) := by
    intro a b hab
    have h1 := IsFractionRing.injective (Polynomial κ₀) (RatFunc κ₀) hab
    exact eq0.symm.injective h1
  have hAlg : Algebra.IsAlgebraic (RatFunc κ₀) L := hS.extendScalars hinj
  let lf : L →ₐ[RatFunc κ₀] Ω := IsAlgClosed.lift
  refine ⟨lf.restrictScalars κ₀, ?_⟩
  have hx0 : x0 = algebraMap (RatFunc κ₀) L RatFunc.X := by
    show x0 = l1 RatFunc.X
    rw [← RatFunc.algebraMap_X, hl1, Polynomial.aeval_X]
  show lf x0 = τ
  rw [hx0, lf.commutes]
  show l2 RatFunc.X = τ
  rw [← RatFunc.algebraMap_X, hl2, Polynomial.aeval_X]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
