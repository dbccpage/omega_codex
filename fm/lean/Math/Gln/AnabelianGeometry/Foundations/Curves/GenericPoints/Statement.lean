import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.GenericCase
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.AlgebraicValues
import Gln.AnabelianGeometry.Foundations.FieldTheory.TranscendenceDegree.MaximalIndependentSubset
import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Part01
import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.MultipleOfClass

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def existsGenericPoints : Prop := ∀ (κ₀ L : Type) [Field κ₀] [IsAlgClosed κ₀] [Field L] [Algebra κ₀ L] (g : ℕ),
  B.IsFunField κ₀ L → B.IsGenus κ₀ L (g : ℤ) → 1 ≤ g →
  ∃ (Ω F : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Field F) (_ : Algebra κ₀ Ω) (_ : Algebra Ω F)
    (_ : Algebra L F), IsConstantCompositum κ₀ L Ω F ∧ ∃ (t : Fin (g + 1) → Ω) (x0 : L) (v : Fin g → B.HPlace Ω F),
    AlgebraicIndependent κ₀ t ∧ Algebra.IsAlgebraic (Algebra.adjoin κ₀ (Set.range t)) Ω ∧
    Algebra.IsAlgebraic (IntermediateField.adjoin κ₀ {x0}) L ∧
    (∀ i, algebraMap L F x0 ∈ (v i).1 ∧ vl (v i) (algebraMap L F x0) = t (Fin.castSucc i)) ∧
    Module.finrank Ω (B.LSp (∑ i, Finsupp.single (v i) (1 : ℤ))) = 1

theorem of_Gen (hG : existsGenericPoints) : genericPointsRelation := by
  intro κ₀ L _ _ _ _ n g hL hn hg hg1
  obtain ⟨Ω, F, _, _, _, _, _, _, hF, t, x0, v, ht, htalg, hx0alg, hvx, hh0⟩ := hG κ₀ L g hL hg hg1
  obtain ⟨upL, hupL, -, -⟩ := curveBaseChange_places_holds κ₀ L Ω F hF
  obtain ⟨-, -, -, -, hinfL, -, -⟩ := PadicSections.V.CBaseT_base κ₀ L hL
  have := hinfL
  obtain ⟨z⟩ := (inferInstance : Nonempty (B.HPlace κ₀ L))
  have hgF := curveBaseChange_third_part_holds κ₀ L Ω F hF (g : ℤ) hg
  obtain ⟨-, huF, hdF, -, -, hdegF, -⟩ := PadicSections.V.CBaseT_base Ω F hF.2.1
  obtain ⟨u, hrel⟩ := exists_points_nsmul_class_eq hF.2.1 hgF hdegF huF hdF n (upL z) v
  let j0 : Fin g := ⟨g - 1, by omega⟩
  let T : Set Ω := {a | ∃ i, i ≠ j0 ∧ (∀ f : L, algebraMap L F f ∈ (u i).1) ∧ a = vl (u i) (algebraMap L F x0)}
  obtain ⟨s, hsT, hs, hsalg⟩ := exists_algebraicIndepOn_subset_isAlgebraic (R := κ₀) T
  have hTle : Cardinal.mk T ≤ Cardinal.mk {i : Fin g // i ≠ j0} := by
    have : T ⊆ Set.range (fun i : {i : Fin g // i ≠ j0} => vl (u i) (algebraMap L F x0)) := by
      rintro a ⟨i, hi, -, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    exact (Cardinal.mk_le_mk_of_subset this).trans Cardinal.mk_range_le
  have hcnt : Cardinal.mk {i : Fin g // i ≠ j0} + 1 = (g : Cardinal) := by
    have e1 := Cardinal.mk_sum_compl ({j0} : Set (Fin g))
    rw [Cardinal.mk_fin, Cardinal.mk_singleton] at e1
    have e2 : Cardinal.mk {i : Fin g // i ≠ j0} = Cardinal.mk ↑({j0} : Set (Fin g))ᶜ := rfl
    rw [e2, add_comm]
    exact e1
  have hcs : Cardinal.mk s + 1 ≤ (g : Cardinal) := by
    rw [← hcnt]
    exact add_le_add ((Cardinal.mk_le_mk_of_subset hsT).trans hTle) le_rfl
  obtain ⟨k', hk'c, hk'alg, htr1, htr2, j, hj⟩ := existsClosedIntermediateMissing_holds κ₀ Ω g t s ht htalg hs hcs
  have hvalc : ∀ y : B.HPlace κ₀ L, ∀ f : L, algebraMap L F f ∈ (upL y).1 →
      vl (upL y) (algebraMap L F f) ∈ k' := by
    intro y f hf
    have hfy : f ∈ y.1 := by rw [← hupL y]; exact hf
    rw [value_liftedPlace_algebraMap hF upL hupL y f hfy]
    exact k'.algebraMap_mem _
  have hvalu : ∀ i, i ≠ j0 → ∀ f : L, algebraMap L F f ∈ (u i).1 → vl (u i) (algebraMap L F f) ∈ k' := by
    intro i hi f hf
    rcases place_eq_lift_or_contains_base_field hF upL hupL (u i) with ⟨y, hy⟩ | hoff
    · rw [hy] at hf ⊢
      exact hvalc y f hf
    · have ha : vl (u i) (algebraMap L F x0) ∈ k' :=
        hk'alg _ (hsalg _ ⟨i, hi, hoff, rfl⟩)
      have h1 := place_value_isAlgebraic_adjoin_generator_value hF (u i) hoff x0 hx0alg f
      have hle : Algebra.adjoin κ₀ {vl (u i) (algebraMap L F x0)} ≤ k'.toSubalgebra :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr ha)
      have h2 : IsAlgebraic k'.toSubalgebra (vl (u i) (algebraMap L F f)) := h1.tower_top_of_subalgebra_le hle
      have h3 : IsAlgebraic k' (vl (u i) (algebraMap L F f)) := h2
      haveI := hk'c
      obtain ⟨c, hc⟩ := mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed₂ _ h3
      rw [← hc]
      exact c.2
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    k', g, hF, hk'c, hg1, htr1, htr2, ?_⟩
  haveI := hk'c
  letI := constantCompositumAlgebraConstants (L := L) (F := F) k'
  letI := constantCompositumAlgebraBase (L := L) (F := F) (κ := Ω) k'
  letI := constantCompositumAlgebraTop (L := L) (F := F) k'
  intro up hup
  obtain ⟨x0', hx0'⟩ := place_eq_lift_of_values_mem_intermediate k' hF up hup (upL z) (hvalc z)
  have hu' : ∀ i, i ≠ j0 → ∃ y, u i = up y := fun i hi => place_eq_lift_of_values_mem_intermediate k' hF up hup (u i) (hvalu i hi)
  have hvinj : Function.Injective v := by
    intro i i' hii
    have h1 := (hvx i).2
    rw [hii, (hvx i').2] at h1
    exact Fin.castSucc_injective _ (ht.injective h1.symm)
  obtain ⟨-, h2⟩ := constantCompositumIsFunctionField_holds κ₀ L Ω F hF k' hk'c
  have hvj : ∀ y, v j ≠ up y := by
    apply ne_liftedPlace_of_value_not_constant h2 up hup (v j) (algebraMap L (constantCompositumSubfield (L := L) (F := F) k') x0) (hvx j).1
    rintro ⟨c, hc⟩
    apply hj
    have : vl (v j) (algebraMap L F x0) = (c : Ω) := hc.symm
    rw [(hvx j).2] at this
    rw [this]
    exact c.2
  refine ⟨x0', v, u, j, j0, hvinj, hh0, ?_, hvj, hu'⟩
  rw [← hx0']
  exact hrel

theorem picardDivisibilityImplication_of_existsGenericPoints (hG : existsGenericPoints) : PicardDivisibilityImplication := picZeroDivisibleReduction_of_genericPointsRelation (of_Gen hG)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
