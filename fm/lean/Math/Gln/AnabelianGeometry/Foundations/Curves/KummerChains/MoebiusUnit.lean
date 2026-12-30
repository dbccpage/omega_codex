import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.MoebiusLemmas
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.PlacesAbove

noncomputable section

namespace PadicSections
namespace G
namespace MoebiusUnitOffBranchPlaces

open ChainInvariant MoebiusChainField GenusZeroSpecialisation HR ChainInductionGaloisAction MoebiusCoordinateInTower B

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}

theorem off_unit (H : Subgroup (MarkedLineGaloisGroup l a)) (Y : MarkedLineTower l a) (S : Set (Option k)) (hSn : none ∈ S)
    (al be : Option k) (hal : al ∈ S) (hbe : be ∈ S) (hne : al ≠ be)
    (hPy : PlacesOverPointsIffValueMem l a (Y : AlgebraicClosure (RatFunc k)) Y.2 S) (f0 : towerLayerField H)
    (hf0 : (f0 : MarkedLineTower l a) = moebiusInTower al be Y) :
    letI := layerConstantAlgebra H
    ∀ V : HPlace k (towerLayerField H), V ∉ layerPlaces₂ H → V.1.valuation f0 = 1 := by
  letI := layerConstantAlgebra H
  intro V hV
  obtain ⟨W0, hW0⟩ := PadicSections.K.PlaceExtensionExistence.ext_exists (F := towerLayerField H) (K := MarkedLineTower l a) V.1
  have hW0t : W0 ≠ ⊤ := by
    rintro rfl
    apply V.2.2
    exact eq_top_iff.2 fun x _ => (hW0 x).1 trivial
  let W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a) :=
    ⟨W0, hW0t, fun c => (hW0 _).2 (V.2.1 c)⟩
  have hnotover : ¬ ∃ i, Over l a (a i) W := by
    rintro ⟨i, V0, hV0, hWV0⟩
    apply hV
    refine ⟨V0, ⟨i, hV0⟩, ?_⟩
    rw [← hWV0]
    ext x
    exact (hW0 (algebraMap (RatFunc k) (towerLayerField H) x)).symm
  have hnot : ¬ ∃ c ∈ S, TowerPlaceHasValue W Y c := fun h => hnotover ((hPy W).2 h)
  have hu := valuation_moebiusInTower_eq_one W Y S hSn al be hal hbe hne hnot
  rw [← hf0] at hu
  exact val_below V.1 W0 (by ext x; exact hW0 x) f0 hu

end MoebiusUnitOffBranchPlaces
end G
end PadicSections
