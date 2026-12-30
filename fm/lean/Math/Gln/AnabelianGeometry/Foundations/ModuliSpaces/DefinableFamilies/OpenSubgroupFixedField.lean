import Mathlib
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.OpenSubgroupMembership

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence

open IntermediateField

variable {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosed A] [Algebra.IsAlgebraic L A]
variable (U : Subgroup (A ≃ₐ[L] A))

theorem fixedField_inf_separableClosure_le (E : IntermediateField L A) (hEU : (E.fixingSubgroup : Set (A ≃ₐ[L] A)) ⊆ U) :
    fixedField U ⊓ separableClosure L A ≤ E := by
  rintro y ⟨hyU, hyS⟩
  haveI : Algebra.IsAlgebraic E A := Algebra.IsAlgebraic.tower_top (K := L) E
  haveI : IsAlgClosure E A := ⟨inferInstance, inferInstance⟩
  haveI : Normal E A := IsAlgClosure.normal E A
  have hsep : IsSeparable E y := IsSeparable.tower_top E (mem_separableClosure_iff.1 hyS)
  have hint : IsIntegral E y := Algebra.IsIntegral.isIntegral y
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := A) hsep (IsAlgClosed.splits _)
  have key : ∀ z ∈ (minpoly E y).rootSet A, z = y := by
    intro z hz
    rw [Polynomial.mem_rootSet] at hz
    have hm : minpoly E z = minpoly E y :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hz.2 (minpoly.monic hint)).symm
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := E) (E := A)).1 hm
    have hτU : τ.restrictScalars L ∈ U :=
      hEU ((mem_fixingSubgroup_iff _ _).2 fun x hx => τ.commutes ⟨x, hx⟩)
    have := (mem_fixedField_iff U y).1 hyU _ hτU
    simp only at hτ
    rw [← hτ]
    exact this
  have hsub : Subsingleton ((minpoly E y).rootSet A) :=
    ⟨fun a b => Subtype.ext ((key a.1 a.2).trans (key b.1 b.2).symm)⟩
  have h1 : (minpoly E y).natDegree = 1 := by
    have h0 := minpoly.natDegree_pos hint
    have h2 : Fintype.card ((minpoly E y).rootSet A) ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 hsub
    omega
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.1 h1
  rw [← hc]
  exact c.2

theorem exists_finite_fixingSubgroup_subset_of_isOpen (hU : IsOpen (U : Set (A ≃ₐ[L] A))) : ∃ E : IntermediateField L A,
    FiniteDimensional L E ∧ (E.fixingSubgroup : Set (A ≃ₐ[L] A)) ⊆ U := by
  haveI : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  haveI : Normal L A := IsAlgClosure.normal L A
  obtain ⟨E, hEf, -, hEU⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal L A (U : Set _)).1 (hU.mem_nhds U.one_mem)
  exact ⟨E, hEf, hEU⟩

theorem finiteDimensional_fixedField_inf_separableClosure (hU : IsOpen (U : Set (A ≃ₐ[L] A))) :
    FiniteDimensional L (fixedField U ⊓ separableClosure L A : IntermediateField L A) := by
  obtain ⟨E, hEf, hEU⟩ := exists_finite_fixingSubgroup_subset_of_isOpen U hU
  have h := fixedField_inf_separableClosure_le U E hEU
  exact FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

end FixedPointSeriesCongruence
end G
end PadicSections
