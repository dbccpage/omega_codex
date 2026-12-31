import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.LayerStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.ProperTrace

noncomputable section

namespace PadicSections
namespace G

open B

theorem restriction_to_normal_layer_fixes_place : NormalLayerRestrictionFixesPlace := by
  intro k L A _ _ _ _ _ l S Wp N _ σ hσ
  letI : Algebra k N := (grdOneIota (k₁ := k) N).toAlgebra
  haveI : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  haveI : Algebra.IsAlgebraic L (twT k L A l S) := inferInstance
  refine ⟨⟨Wp.1.comap N.val.toRingHom, fun c => ?_,
    CRdSixC2SecResVal_comap_ne_top N Wp.1 Wp.2.1⟩, fun y => ?_⟩
  · exact Wp.2.2 c
  · change ((σ.restrictNormal N y : N) : twT k L A l S) ∈ Wp.1 ↔ (y : twT k L A l S) ∈ Wp.1
    have e : ((σ.restrictNormal N y : N) : twT k L A l S) = σ y :=
      AlgEquiv.restrictNormal_commutes σ N y
    rw [e]
    exact hσ y

end G
end PadicSections
