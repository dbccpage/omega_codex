import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerMonotoneRestrictionOnto_holds : TowerMonotoneRestrictionOnto := by
  intro k L A _ _ _ _ _ l S S' hb hS
  refine ⟨proLTower_mono_places k L A l S S' hS, fun g => ?_⟩
  have hac : IsAlgClosed A := hb.2.2.1
  have hal : Algebra.IsAlgebraic L A := hb.2.2.2.1
  have : IsAlgClosure L A := ⟨hac, hal⟩
  have : Normal L A := IsAlgClosure.normal L A
  have : IsGalois L (twT k L A l S') := tower_isGalois k L A l S'
  let σ : A ≃ₐ[L] A := g.liftNormal A
  refine ⟨σ.restrictNormal (twT k L A l S'), fun y y' hy => ?_⟩
  have h1 := AlgEquiv.restrictNormal_commutes σ (twT k L A l S') y'
  have h2 := AlgEquiv.liftNormal_commutes g A y
  change ((σ.restrictNormal (twT k L A l S') y' : twT k L A l S') : A) = _
  rw [show ((σ.restrictNormal (twT k L A l S') y' : twT k L A l S') : A) =
    algebraMap (twT k L A l S') A (σ.restrictNormal (twT k L A l S') y') from rfl, h1]
  change σ (y' : A) = _
  rw [hy]
  exact h2

end G
end PadicSections

end
