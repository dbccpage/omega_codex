import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FiniteGenerationAscent

open Polynomial

theorem fg_top_of_larger_constants {k k0 E : Type*} [Field k] [Field k0] [Field E] [Algebra k E]
    [Algebra k0 E] (hk : ∀ t : k, algebraMap k E t ∈ Set.range (algebraMap k0 E))
    (hfg : (⊤ : IntermediateField k E).FG) : (⊤ : IntermediateField k0 E).FG := by
  obtain ⟨s, hs⟩ := hfg
  refine ⟨s, eq_top_iff.mpr fun z _ => ?_⟩
  have hle : IntermediateField.adjoin k (s : Set E) ≤
      (IntermediateField.adjoin k0 (s : Set E)).toSubfield.toIntermediateField (K := k)
        (fun t => by
          obtain ⟨c, hc⟩ := hk t
          rw [← hc]
          exact (IntermediateField.adjoin k0 (s : Set E)).algebraMap_mem c) :=
    IntermediateField.adjoin_le_iff.mpr (fun w hw => IntermediateField.subset_adjoin k0 _ hw)
  have hz : z ∈ IntermediateField.adjoin k (s : Set E) := by rw [hs]; exact IntermediateField.mem_top
  exact hle hz

theorem fg_top_of_finite_extension {k M E : Type*} [Field k] [Field M] [Field E] [Algebra k M]
    [Algebra M E] [Algebra k E] [IsScalarTower k M E] [Module.Finite M E]
    (hfg : (⊤ : IntermediateField k M).FG) : (⊤ : IntermediateField k E).FG := by
  have : Algebra.EssFiniteType k M := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.EssFiniteType M E := inferInstance
  have : Algebra.EssFiniteType k E := Algebra.EssFiniteType.comp k M E
  exact IntermediateField.fg_top k E

theorem isAlgebraic_adjoin_algebraMap_simple {k M E K0 F : Type*} [Field k] [Field M] [Field E] [Field K0]
    [Field F] [Algebra k M] [Algebra M E] [Algebra K0 E] [Algebra F M] (y : M)
    (hFy : ∀ c : F, algebraMap F M c ∈ IntermediateField.adjoin k {y})
    (hk : ∀ t : k, algebraMap M E (algebraMap k M t) ∈ Set.range (algebraMap K0 E))
    [Algebra.IsAlgebraic F M] [Algebra.IsAlgebraic M E] :
    Algebra.IsAlgebraic (IntermediateField.adjoin K0 {algebraMap M E y}) E := by
  set A := IntermediateField.adjoin K0 {algebraMap M E y} with hA
  have hmem : ∀ c : F, algebraMap M E (algebraMap F M c) ∈ A := by
    let T : IntermediateField k M := (A.toSubfield.comap (algebraMap M E)).toIntermediateField
      (K := k) (fun t => by
        obtain ⟨s, hs⟩ := hk t
        show algebraMap M E (algebraMap k M t) ∈ A
        rw [← hs]
        exact A.algebraMap_mem s)
    have hFT : IntermediateField.adjoin k {y} ≤ T := IntermediateField.adjoin_le_iff.mpr (by
      rw [Set.singleton_subset_iff]
      show algebraMap M E y ∈ A
      exact IntermediateField.subset_adjoin K0 _ (Set.mem_singleton _))
    intro c
    exact hFT (hFy c)
  letI : Algebra F A := (RingHom.codRestrict ((algebraMap M E).comp (algebraMap F M)) A
    (fun c => hmem c)).toAlgebra
  letI : Algebra F E := ((algebraMap M E).comp (algebraMap F M)).toAlgebra
  have : IsScalarTower F M E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower F A E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.trans (R := F) (S := M) (A := E)
  constructor
  intro z
  exact (Algebra.IsAlgebraic.isAlgebraic (R := F) z).tower_top A

end FiniteGenerationAscent
end G
end PadicSections
