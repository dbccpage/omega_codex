import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

open Polynomial

namespace PadicSections
namespace V

section
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra F F'] [Algebra k F']
  [IsScalarTower k F F']

omit [Algebra k F] [IsScalarTower k F F'] in
theorem mem_range_algebraMap_of_isAlgClosed [IsAlgClosed k] (a : F') (ha : IsAlgebraic k a) :
    a ∈ Set.range (algebraMap k F') := by
  have hi := ha.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  exact minpoly.mem_range_of_degree_eq_one k a hd

theorem fg_top_of_finiteDimensional₂ (hF : (⊤ : IntermediateField k F).FG) [FiniteDimensional F F'] :
    (⊤ : IntermediateField k F').FG := by
  classical
  obtain ⟨s, hs⟩ := hF
  let b := Module.finBasis F F'
  refine ⟨s.image (algebraMap F F') ∪ Finset.univ.image b, ?_⟩
  set T := IntermediateField.adjoin k
    (↑(s.image (algebraMap F F') ∪ Finset.univ.image b) : Set F') with hTdef
  have hF' : ∀ a : F, algebraMap F F' a ∈ T := by
    let S : IntermediateField k F := (T.toSubfield.comap (algebraMap F F')).toIntermediateField
      (fun c => by
        show algebraMap F F' (algebraMap k F c) ∈ T
        rw [← IsScalarTower.algebraMap_apply]
        exact T.algebraMap_mem c)
    have hle : IntermediateField.adjoin k (s : Set F) ≤ S :=
      IntermediateField.adjoin_le_iff.2 (fun a ha =>
        IntermediateField.subset_adjoin k _ (by simp [Finset.mem_coe.1 ha]))
    intro a
    have ha : a ∈ IntermediateField.adjoin k (s : Set F) := by rw [hs]; trivial
    exact hle ha
  have hb : ∀ i, b i ∈ T := fun i => IntermediateField.subset_adjoin k _ (by simp)
  rw [eq_top_iff]
  intro z _
  rw [← b.sum_repr z]
  refine T.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact T.mul_mem (hF' _) (hb i)

theorem isAlgebraic_adjoin_algebraMap_of_finite {x : F} (hx : Algebra.IsAlgebraic (IntermediateField.adjoin k {x}) F)
    [FiniteDimensional F F'] :
    Algebra.IsAlgebraic (IntermediateField.adjoin k {algebraMap F F' x}) F' := by
  set K' := IntermediateField.adjoin k {algebraMap F F' x}
  set A := algebraicClosure K' F'
  have hE : ∀ e ∈ IntermediateField.adjoin k {x}, algebraMap F F' e ∈ K' := by
    let S : IntermediateField k F := (K'.toSubfield.comap (algebraMap F F')).toIntermediateField
      (fun c => by
        show algebraMap F F' (algebraMap k F c) ∈ K'
        rw [← IsScalarTower.algebraMap_apply]
        exact K'.algebraMap_mem c)
    have hle : IntermediateField.adjoin k {x} ≤ S := IntermediateField.adjoin_le_iff.2 (by
      intro a ha
      rw [Set.mem_singleton_iff.1 ha]
      exact IntermediateField.mem_adjoin_simple_self k _)
    intro e he
    exact hle he
  have hFA : ∀ a : F, algebraMap F F' a ∈ A := by
    intro a
    obtain ⟨P, hP, hPa⟩ := hx.isAlgebraic a
    let ρ : IntermediateField.adjoin k {x} →+* K' :=
      ((algebraMap F F').comp (algebraMap (IntermediateField.adjoin k {x}) F)).codRestrict K'
        (fun e => hE e e.2)
    have hQ : P.map ρ ≠ 0 := (Polynomial.map_ne_zero_iff ρ.injective).2 hP
    have hc : (algebraMap K' F').comp ρ =
        (algebraMap F F').comp (algebraMap (IntermediateField.adjoin k {x}) F) := by
      ext e; rfl
    have hA : IsAlgebraic K' (algebraMap F F' a) := ⟨P.map ρ, hQ, by
      rw [aeval_def, eval₂_map, hc, ← hom_eval₂, ← aeval_def, hPa, map_zero]⟩
    exact mem_algebraicClosure_iff.2 hA
  refine ⟨fun z => ?_⟩
  obtain ⟨P, hP, hPz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) z
  let ρ : F →+* A := (algebraMap F F').codRestrict A hFA
  have hQ : P.map ρ ≠ 0 := (Polynomial.map_ne_zero_iff ρ.injective).2 hP
  have hc : (algebraMap A F').comp ρ = algebraMap F F' := by ext e; rfl
  have hA : IsAlgebraic A z := ⟨P.map ρ, hQ, by rw [aeval_def, eval₂_map, hc, ← aeval_def, hPz]⟩
  exact IsAlgebraic.restrictScalars (R := K') hA

theorem isFunField_of_finiteDimensional₇ [IsAlgClosed k] [FiniteDimensional F F'] (hF : B.IsFunField k F) :
    B.IsFunField k F' := by
  obtain ⟨h1, ⟨x, hxt, hxa⟩, -⟩ := hF
  refine ⟨fg_top_of_finiteDimensional₂ h1, ⟨algebraMap F F' x, ?_, isAlgebraic_adjoin_algebraMap_of_finite hxa⟩,
    fun a ha => mem_range_algebraMap_of_isAlgClosed a ha⟩
  exact (transcendental_algebraMap_iff (algebraMap F F').injective).2 hxt

end

end V
end PadicSections
