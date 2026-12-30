import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.AbsoluteGaloisGroup.UnramifiedAlmostEverywhere
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.AbsoluteGaloisGroup.Statement

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open IntermediateField
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Chi)

theorem fixingSubgroup_fixedField_finrank_eq_index {K A : Type} [Field K] [Field A] [Algebra K A] [IsGalois K A] (W : Subgroup (A ≃ₐ[K] A))
    (h : IsOpen (W : Set (A ≃ₐ[K] A))) : (fixedField W).fixingSubgroup = W ∧ FiniteDimensional K (fixedField W) ∧
      Module.finrank K (fixedField W) = W.index := by
  have h1 : (fixedField W).fixingSubgroup = W :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨W, W.isClosed_of_isOpen h⟩
  refine ⟨h1, (InfiniteGalois.isOpen_iff_finite _).1 (by rw [h1]; exact h), ?_⟩
  rw [finrank_eq_fixingSubgroup_index, h1]

theorem branchPointsFinite_holds : RamificationLocusFinite := by
  intro k _ _ W hW
  obtain ⟨h1, h2, -⟩ := fixingSubgroup_fixedField_finrank_eq_index W hW
  obtain ⟨R, hR⟩ := inertia_fixes_finite_galois_of_not_mem k (Kb k) (normalClosure k (fixedField W) (Kb k))
  refine ⟨R, ?_⟩
  rintro σ ⟨p, hp, j, h3, h4⟩
  rw [SetLike.mem_coe, ← h1, IntermediateField.mem_fixingSubgroup_iff]
  exact fun z hz => hR p j σ h3 h4 z (le_normalClosure _ hz)

end AbsoluteGrothendieck.FrobeniusInertiaGalois
