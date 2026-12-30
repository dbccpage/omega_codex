import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Lemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.PlacesFixed

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

theorem galoisLiftsToTower_holds : GaloisLiftsToTower := by
  intro K _ l n a _ hfix g
  let k' := HE.Cl K
  let L := RatFunc k'
  let A := AlgebraicClosure L
  let s : L ≃+* L := ratFuncCoeffEquiv₂ g.toRingEquiv
  let τ : A ≃+* A := IsAlgClosure.equivOfEquiv A A s
  have hτ : ∀ x, τ (algebraMap L A x) = algebraMap L A (s x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap A A s x
  have hτ' : ∀ x, τ.symm (algebraMap L A x) = algebraMap L A (s.symm x) := fun x =>
    IsAlgClosure.equivOfEquiv_symm_algebraMap A A s x
  have sX : s RatFunc.X = RatFunc.X := ratFuncCoeffEquiv_X _
  have sC : ∀ c : k', s (algebraMap k' L c) = algebraMap k' L (g c) := fun c => ratFuncCoeffEquiv_algebraMap _ c
  have sX' : s.symm RatFunc.X = RatFunc.X := by
    rw [RingEquiv.symm_apply_eq, sX]
  have sC' : ∀ c : k', s.symm (algebraMap k' L c) = algebraMap k' L (g.symm c) := by
    intro c; rw [RingEquiv.symm_apply_eq, sC, AlgEquiv.apply_symm_apply]
  have hfix' : ∀ i, Option.map (⇑g.toRingEquiv) (a i) = a i := fun i => hfix g i
  have hfixi : ∀ i, Option.map (⇑g.symm.toRingEquiv) (a i) = a i := by
    intro i
    have h := hfix g⁻¹ i
    exact h
  have hS : ∀ V ∈ ptS a, ∃ V' ∈ ptS a, V'.1 = V.1.comap s.symm.toRingHom :=
    exists_cuspPlace_eq_comap a s.symm g.symm.toRingEquiv sX' sC' hfixi
  have hS' : ∀ V ∈ ptS a, ∃ V' ∈ ptS a, V'.1 = V.1.comap s.symm.symm.toRingHom := by
    rw [RingEquiv.symm_symm]
    exact exists_cuspPlace_eq_comap a s g.toRingEquiv sX sC hfix'
  have m1 := map_mem_tower_of_lies_over l (ptS a) τ s hτ (fun c => ⟨_, sC c⟩) hS
  have m2 := map_mem_tower_of_lies_over l (ptS a) τ.symm s.symm hτ' (fun c => ⟨_, sC' c⟩) hS'
  let gh : MarkedLineTower l a ≃+* MarkedLineTower l a :=
    { toFun := fun x => ⟨τ x, m1 x x.2⟩
      invFun := fun y => ⟨τ.symm y, m2 y y.2⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_mul' := fun x y => by ext; simp
      map_add' := fun x y => by ext; simp }
  have hT : FixesLineCoordinate l a gh := by
    apply Subtype.ext
    change τ (algebraMap L A RatFunc.X) = algebraMap L A RatFunc.X
    rw [hτ, sX]
  have hc : ∀ y : HE.Cl K, gh (cM l a y) = cM l a (g y) := by
    intro y
    apply Subtype.ext
    change τ (algebraMap L A (algebraMap k' L y)) = algebraMap L A (algebraMap k' L (g y))
    rw [hτ, sC]
  exact ⟨⟨(g, gh), hT, hc⟩, rfl⟩

end G
end PadicSections
