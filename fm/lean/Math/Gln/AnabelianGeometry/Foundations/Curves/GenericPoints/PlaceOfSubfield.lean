import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.ConstantValues
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.PlaceDichotomy
import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.SubfieldFunctionField

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]

theorem exists_generator_value_not_mem_constants (hF : IsConstantCompositum k L κ F) (P : B.HPlace κ F) (hoff : ∀ f : L, algebraMap L F f ∈ P.1)
    (G : Set L) (hG : Subfield.closure (G ∪ Set.range (algebraMap k L)) = ⊤) :
    ∃ f ∈ G, vl P (algebraMap L F f) ∉ Set.range (algebraMap k κ) := by
  by_contra hall
  push Not at hall
  let ev := placeResidueOnSubfield hF.2.1 P hoff
  have hk : ∀ c : k, ev (algebraMap k L c) = algebraMap k κ c := by
    intro c
    show vl P (algebraMap L F (algebraMap k L c)) = _
    rw [hF.2.2.1]
    apply vl_eq_of_isFunField_of_valuation_lt_one hF.2.1
    simp
  have hle : Subfield.closure (G ∪ Set.range (algebraMap k L)) ≤
      Subfield.comap ev (algebraMap k κ).fieldRange := by
    rw [Subfield.closure_le]
    rintro _ (hf | ⟨c, rfl⟩)
    · exact hall _ hf
    · exact ⟨c, (hk c).symm⟩
  rw [hG] at hle
  obtain ⟨x, hx, -⟩ := hF.1.2.1
  obtain ⟨c, hc⟩ := hle (Subfield.mem_top x)
  have h0 : ev (x - algebraMap k L c) = 0 := by
    rw [map_sub, hk]
    show vl P (algebraMap L F x) - algebraMap k κ c = 0
    rw [hc]
    exact sub_self _
  have hx0 : x - algebraMap k L c = 0 := by
    by_contra h
    exact (map_ne_zero ev).mpr h h0
  have : x = algebraMap k L c := sub_eq_zero.mp hx0
  exact hx (this ▸ isAlgebraic_algebraMap c)

end

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F] (k' : IntermediateField k κ) [IsAlgClosed k']

attribute [local instance] constantCompositumAlgebraConstants constantCompositumAlgebraBase constantCompositumAlgebraTop

theorem place_eq_lift_of_values_mem_intermediate (hF : IsConstantCompositum k L κ F)
    (up : B.HPlace k' (constantCompositumSubfield (L := L) (F := F) k') → B.HPlace κ F)
    (hup : ∀ y, (up y).1.comap (algebraMap (constantCompositumSubfield (L := L) (F := F) k') F) = y.1)
    (P : B.HPlace κ F) (hval : ∀ f : L, algebraMap L F f ∈ P.1 → vl P (algebraMap L F f) ∈ k') :
    ∃ y, P = up y := by
  obtain ⟨h1, h2⟩ := constantCompositumIsFunctionField_holds k L κ F hF k' inferInstance
  rcases place_eq_lift_or_contains_base_field h2 up hup P with h | hoff
  · exact h
  · exfalso
    have hG : Subfield.closure (Set.range (algebraMap L (constantCompositumSubfield (L := L) (F := F) k')) ∪
        Set.range (algebraMap k' (constantCompositumSubfield (L := L) (F := F) k'))) = ⊤ := constantCompositum_closure_eq_top_self k'
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := exists_generator_value_not_mem_constants h2 P hoff _ hG
    apply hf
    have hv := hval f (hoff (algebraMap L (constantCompositumSubfield (L := L) (F := F) k') f))
    exact ⟨⟨_, hv⟩, rfl⟩

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
