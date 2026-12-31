import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniClosedOpen

open B

theorem isClosed_frattiniSeries (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    ∀ j, IsClosed (FrattiniFrame.frattiniSeries₂ G l j : Set G)
  | 0 => by rw [FrattiniFrame.frattiniSeries₂]; exact isClosed_univ
  | j + 1 => by rw [FrattiniFrame.frattiniSeries₂]; exact Subgroup.isClosed_topologicalClosure _

theorem open_of_fin {F T : Type} [Field F] [Field T] [Algebra F T] [IsGalois F T]
    (H : Subgroup (T ≃ₐ[F] T)) (hH : IsClosed (H : Set (T ≃ₐ[F] T)))
    (hfin : FiniteDimensional F (IntermediateField.fixedField H)) : IsOpen (H : Set (T ≃ₐ[F] T)) := by
  have e := InfiniteGalois.fixingSubgroup_fixedField (k := F) (K := T) ⟨H, hH⟩
  have ho := IntermediateField.fixingSubgroup_isOpen (IntermediateField.fixedField H)
  rw [show (IntermediateField.fixedField H).fixingSubgroup = H from e] at ho
  exact ho

theorem isOpen_frattiniSeries_towerGaloisGroup {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ)
    (S : Set (HPlace K F)) (hG : IsGalois F (twT K F E l S))
    (hfin : ∀ j, FiniteDimensional F (UltralimitFunctionField.FrattiniLayerField K F E l j S)) (j : ℕ) :
    IsOpen (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j : Set (towerGaloisGroup₂ K F E l S)) :=
  open_of_fin _ (isClosed_frattiniSeries _ l j) (hfin j)

end FrattiniClosedOpen
end G
end PadicSections
