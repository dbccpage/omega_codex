import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.PlacesAboveFinite
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer

noncomputable section

namespace PadicSections
namespace G
namespace NormalOpenSubgroupFixedField

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem fd_of {S : Set (HPlace k L)} [IsGalois L (twT k L A l S)] (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hc : IsClosed (H : Set (towerGaloisGroup₂ k L A l S))) (ho : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    FiniteDimensional L (IntermediateField.fixedField H) := by
  have e := InfiniteGalois.fixingSubgroup_fixedField (k := L) (K := twT k L A l S) ⟨H, hc⟩
  apply (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField H)).mp
  show IsOpen (((IntermediateField.fixedField H).fixingSubgroup : Subgroup _) : Set (towerGaloisGroup₂ k L A l S))
  rw [e]; exact ho

theorem gal_of {S : Set (HPlace k L)} [IsGalois L (twT k L A l S)] (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hc : IsClosed (H : Set (towerGaloisGroup₂ k L A l S))) (hn : H.Normal) :
    IsGalois L (IntermediateField.fixedField H) := by
  have e := InfiniteGalois.fixingSubgroup_fixedField (k := L) (K := twT k L A l S) ⟨H, hc⟩
  apply (InfiniteGalois.normal_iff_isGalois (IntermediateField.fixedField H)).mp
  rw [e]; exact hn

theorem sh_fin {S : Set (HPlace k L)} (hS : S.Finite) [IsGalois L (twT k L A l S)]
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hc : IsClosed (H : Set (towerGaloisGroup₂ k L A l S))) (hn : H.Normal)
    (ho : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    (layerPlaces₂ H).Finite := by
  letI := layerConstantAlgebra H
  haveI := fd_of H hc ho
  haveI := gal_of H hc hn
  have hU : (⋃ V₀ ∈ S, {W : ValuationSubring (towerLayerField H) |
      W.comap (algebraMap L (towerLayerField H)) = V₀.1}).Finite :=
    hS.biUnion fun V₀ _ => finite_valuationSubring_comap_eq_of_isGalois L (towerLayerField H) V₀.1
  refine (hU.preimage Subtype.val_injective.injOn).subset ?_
  rintro V ⟨V₀, hV₀, hVV₀⟩
  exact Set.mem_iUnion₂.mpr ⟨V₀, hV₀, hVV₀⟩

end NormalOpenSubgroupFixedField
end G
end PadicSections
