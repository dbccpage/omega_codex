import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.SplittingOffFiniteSet
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.SpecializationAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.PointFromSolution
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.SeparatingGenerators
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FractionField
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.Zariski
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.Jets
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Differentials.UniformizerAlmostEverywhere
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B MvPolynomial

theorem nonempty_index_of_nonconstant_mem {k F : Type} [Field k] [Field F] [Algebra k F] {q : ℕ} (b : Fin q → F)
    {t : F} (ht : t ∈ GeneratedSubalgebra k b) (htc : t ∉ Set.range (algebraMap k F)) : Nonempty (Fin q) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : Set.range b = ∅ := Set.range_eq_empty b
  have h2 : t ∈ (⊥ : Subalgebra k F) := by
    have e : GeneratedSubalgebra k b = ⊥ := by simp only [GeneratedSubalgebra, this, Algebra.adjoin_empty]
    rw [← e]; exact ht
  exact htc (Algebra.mem_bot.1 h2)

theorem not_isDivOf_zero {k F : Type} [Field k] [Field F] [Algebra k F]
    (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (V : HPlace k F) {D : HDiv k F}
    (h : IsDivOf k F 0 D) : False := by
  obtain ⟨t, ht⟩ := hunif V
  have := h V t ht
  rw [map_zero] at this
  exact zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 (PadicSections.B.Voc_unif_ne_zero V ht |> fun h0 h1 =>
    h0 (by rw [h1, map_zero]))) this.symm

end G
end PadicSections

end
