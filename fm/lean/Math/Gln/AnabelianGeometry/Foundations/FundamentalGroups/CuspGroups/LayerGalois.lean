import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.HurwitzStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem fixedLayerGaloisPrimePower_holds : FixedLayerGaloisPrimePower := by
  intro k L A _ _ _ _ _ l S hb H hHo hHn
  obtain ⟨hGal, -, -, hidx⟩ := galois_towerGroup_isProL k L A l S hb
  haveI := hGal
  have hcl : IsClosed (H : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen H hHo
  let Hc : ClosedSubgroup (towerGaloisGroup₂ k L A l S) := ⟨H, hcl⟩
  have hfix : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField Hc
  have hfd : FiniteDimensional L (IntermediateField.fixedField H) :=
    (InfiniteGalois.isOpen_iff_finite _).mp (by rw [hfix]; exact hHo)
  have hgal : IsGalois L (IntermediateField.fixedField H) :=
    (InfiniteGalois.normal_iff_isGalois _).mp (by rw [hfix]; exact hHn)
  refine ⟨hfd, hgal, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hidx H hHn hHo
    refine ⟨a, ?_⟩
    haveI : Hc.Normal := hHn
    rw [← IsGalois.card_aut_eq_finrank,
      ← Nat.card_congr (InfiniteGalois.normalAutEquivQuotient Hc).toEquiv]
    exact ha
  · intro _ x hx h1
    apply hx
    rw [← hfix]
    intro y
    have e := AlgEquiv.restrictNormal_commutes x (IntermediateField.fixedField H) y
    rw [h1] at e
    simpa using e.symm

end G
end PadicSections
