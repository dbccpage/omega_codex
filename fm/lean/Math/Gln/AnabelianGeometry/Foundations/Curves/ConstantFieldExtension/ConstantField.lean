import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Irreducibility

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem constantExtension_algebraic_mem_range {ka K ka' K' : Type} [Field ka] [Finite ka] [Field K] [Field ka'] [Field K']
    [Algebra ka K] [Algebra ka' K'] [Algebra ka ka'] [Algebra K K'] [Algebra ka K']
    [IsScalarTower ka K K'] [IsScalarTower ka ka' K'] [FiniteDimensional ka ka']
    [FiniteDimensional K K']
    (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K))
    (hdeg : Module.finrank K K' ≤ Module.finrank ka ka') :
    ∀ a : K', IsAlgebraic ka' a → a ∈ Set.range (algebraMap ka' K') := by
  intro a ha
  let E := IntermediateField.adjoin ka' {a}
  haveI : FiniteDimensional ka' E := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  haveI : FiniteDimensional ka E := Module.Finite.trans ka' E
  haveI : IsScalarTower ka E K' := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply ka ka' K', IsScalarTower.algebraMap_apply ka ka' E]; rfl
  obtain ⟨η, hη⟩ := Field.exists_primitive_element ka E
  have hiη : IsIntegral ka η := IsIntegral.of_finite ka η
  have hfr : Module.finrank ka E = (minpoly ka η).natDegree := by
    rw [← IntermediateField.adjoin.finrank hiη, hη, IntermediateField.finrank_top']
  have hmp : minpoly ka (η : K') = minpoly ka η :=
    minpoly.algebraMap_eq (algebraMap E K').injective η
  have hint : IsIntegral ka (η : K') := hiη.algebraMap
  have hirr := irreducible_map_of_algebraically_closed_in hK (minpoly.monic hint) (minpoly.irreducible hint)
  have hroot : aeval (η : K') ((minpoly ka (η : K')).map (algebraMap ka K)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact minpoly.aeval ka _
  have hmK : minpoly K (η : K') = (minpoly ka (η : K')).map (algebraMap ka K) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot ((minpoly.monic hint).map _)).symm
  have hle : (minpoly K (η : K')).natDegree ≤ Module.finrank K K' := minpoly.natDegree_le _
  rw [hmK, natDegree_map, hmp] at hle
  have htow : Module.finrank ka ka' * Module.finrank ka' E = Module.finrank ka E :=
    Module.finrank_mul_finrank ka ka' E
  have hpos : 0 < Module.finrank ka ka' := Module.finrank_pos
  have hE1 : 0 < Module.finrank ka' E := Module.finrank_pos
  have h1 : Module.finrank ka' E = 1 := by
    have hh : Module.finrank ka ka' * Module.finrank ka' E ≤ Module.finrank ka ka' * 1 := by
      rw [htow, hfr, mul_one]; exact hle.trans hdeg
    have := Nat.le_of_mul_le_mul_left hh hpos
    omega
  have hbot : E = ⊥ := IntermediateField.finrank_eq_one_iff.1 h1
  have hmem : a ∈ E := IntermediateField.mem_adjoin_simple_self ka' a
  rw [hbot] at hmem
  exact IntermediateField.mem_bot.1 hmem

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
