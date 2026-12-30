import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.IntegralElementsStatement

namespace PadicSections
namespace G

open scoped nonZeroDivisors

theorem exists_integral_basis_repr_mem (K K' : Type) [Field K] [Field K'] [Algebra K K']
    (O : ValuationSubring K) [FiniteDimensional K K'] [Algebra.IsSeparable K K']
    [IsDiscreteValuationRing O] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) K K'),
      (∀ i, ∃ p : Polynomial O, p.Monic ∧ p.eval₂ ((algebraMap K K').comp O.subtype) (b i) = 0) ∧
      ∀ x : K', (∃ p : Polynomial O, p.Monic ∧ p.eval₂ ((algebraMap K K').comp O.subtype) x = 0) →
        ∀ i, b.repr x i ∈ O := by
  let _ : Algebra O K' := ((algebraMap K K').comp O.subtype).toAlgebra
  have : IsScalarTower O K K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.IsTorsionFree O K' := .trans_faithfulSMul O K K'
  have : Module.Free O (integralClosure O K') :=
    IsIntegralClosure.module_free O K K' (integralClosure O K')
  have : Module.Finite O (integralClosure O K') :=
    IsIntegralClosure.finite O K K' (integralClosure O K')
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure O K') O⁰) K' :=
    IsIntegralClosure.isLocalization_of_isSeparable O K K' (integralClosure O K')
  let bC := Module.Free.chooseBasis O (integralClosure O K')
  let b0 := bC.localizationLocalization K O⁰ K'
  let e := Fintype.equivFin (Module.Free.ChooseBasisIndex O (integralClosure O K'))
  refine ⟨_, b0.reindex e, fun i => ?_, fun x hx i => ?_⟩
  · rw [Module.Basis.reindex_apply, Module.Basis.localizationLocalization_apply]
    exact (bC (e.symm i)).2
  · have hx' : IsIntegral O x := hx
    have : x = algebraMap (integralClosure O K') K' ⟨x, hx'⟩ := rfl
    rw [Module.Basis.repr_reindex_apply, this, Module.Basis.localizationLocalization_repr_algebraMap]
    exact (bC.repr ⟨x, hx'⟩ (e.symm i)).2

end G
end PadicSections
