import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Sections.ExistenceByBaseChange
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerUniqueness
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.PositiveGenusReduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section E0

variable {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))

def TowerAutPairSubgroup : Subgroup (HE.GK K × RingAut (MarkedLineTower l a)) where
  carrier := {x | FixesLineCoordinate l a x.2 ∧ ∀ y : HE.Cl K, x.2 (cM l a y) = cM l a (x.1 y)}
  one_mem' := ⟨rfl, fun _ => rfl⟩
  mul_mem' := fun {x z} hx hz => by
    refine ⟨?_, fun y => ?_⟩
    · show x.2 (z.2 (tM l a)) = tM l a
      rw [hz.1, hx.1]
    · show x.2 (z.2 (cM l a y)) = cM l a (x.1 (z.1 y))
      rw [hz.2, hx.2]
  inv_mem' := fun {x} hx => by
    refine ⟨?_, fun y => ?_⟩
    · show x.2.symm (tM l a) = tM l a
      rw [RingEquiv.symm_apply_eq, hx.1]
    · show x.2.symm (cM l a y) = cM l a (x.1.symm y)
      rw [RingEquiv.symm_apply_eq, hx.2, AlgEquiv.apply_symm_apply]

abbrev TowerAutPairGroup : Type := ↥(TowerAutPairSubgroup l a)

def towerPairEmbedding (e : TowerAutPairGroup l a) : HE.GK K × (MarkedLineTower l a → MarkedLineTower l a) := (e.1.1, fun z => e.1.2 z)

@[reducible] def towerPointwiseTopology : TopologicalSpace (MarkedLineTower l a → MarkedLineTower l a) :=
  @Pi.topologicalSpace (MarkedLineTower l a) (fun _ => MarkedLineTower l a) (fun _ => ⊥)

instance towerPairGroup_topologicalSpace : TopologicalSpace (TowerAutPairGroup l a) :=
  TopologicalSpace.induced (towerPairEmbedding l a) (@instTopologicalSpaceProd _ _ _ (towerPointwiseTopology l a))

def towerPairProj : TowerAutPairGroup l a →* HE.GK K := (MonoidHom.fst _ _).comp (TowerAutPairSubgroup l a).subtype

variable {l a}

def towerPairSection (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) (hm : ∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x))
    (hF : ∀ g, FixesLineCoordinate l a (s g)) (hc : ∀ g (x : HE.Cl K), s g (cM l a x) = cM l a (g x)) :
    HE.GK K →* TowerAutPairGroup l a where
  toFun g := ⟨(g, s g), hF g, hc g⟩
  map_one' := by
    apply Subtype.ext
    refine Prod.ext rfl (RingEquiv.ext fun x => ?_)
    have h := hm 1 1 x
    rw [mul_one] at h
    exact (s 1).injective h.symm
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    exact Prod.ext rfl (RingEquiv.ext fun x => hm g₁ g₂ x)

theorem towerPairSection_pi (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) (hm : ∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x))
    (hF : ∀ g, FixesLineCoordinate l a (s g)) (hc : ∀ g (x : HE.Cl K), s g (cM l a x) = cM l a (g x)) (g : HE.GK K) :
    towerPairProj l a (towerPairSection s hm hF hc g) = g := rfl

end E0

end HR
end G
end PadicSections
