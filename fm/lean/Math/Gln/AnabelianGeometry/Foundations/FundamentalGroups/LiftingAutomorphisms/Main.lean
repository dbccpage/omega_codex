import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Lemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.PlacesFixed

namespace PadicSections
namespace G
namespace HR

open B

theorem constantAutLiftsToTower_holds : constantAutLiftsToTower := by
  intro k' _ _ l n a si ha
  let L := RatFunc k'
  let A := AlgebraicClosure L
  let s : L ≃+* L := ratFuncCoeffEquiv₂ si
  let τ : A ≃+* A := IsAlgClosure.equivOfEquiv A A s
  have hτ : ∀ x, τ (algebraMap L A x) = algebraMap L A (s x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap A A s x
  have hτ' : ∀ x, τ.symm (algebraMap L A x) = algebraMap L A (s.symm x) := fun x =>
    IsAlgClosure.equivOfEquiv_symm_algebraMap A A s x
  have hX : s RatFunc.X = RatFunc.X := ratFuncCoeffEquiv_X si
  have hC : ∀ c, s (algebraMap k' L c) = algebraMap k' L (si c) := ratFuncCoeffEquiv_algebraMap si
  have hX' : s.symm RatFunc.X = RatFunc.X := by
    rw [RingEquiv.symm_apply_eq, hX]
  have hC' : ∀ c, s.symm (algebraMap k' L c) = algebraMap k' L (si.symm c) := by
    intro c; rw [RingEquiv.symm_apply_eq, hC, RingEquiv.apply_symm_apply]
  have ha' : ∀ i, Option.map si.symm (a i) = a i := by
    intro i
    have h := ha i
    cases hai : a i with
    | none => rfl
    | some c =>
      rw [hai] at h
      have hc : si c = c := by simpa using h
      simp [RingEquiv.symm_apply_eq, hc]
  have m1 : ∀ x ∈ MarkedLineTower l a, τ x ∈ MarkedLineTower l a :=
    map_mem_tower_of_lies_over l (ptS a) τ s hτ (fun c => ⟨si c, hC c⟩)
      (exists_cuspPlace_eq_comap a s.symm si.symm hX' hC' ha')
  have m2 : ∀ x ∈ MarkedLineTower l a, τ.symm x ∈ MarkedLineTower l a :=
    map_mem_tower_of_lies_over l (ptS a) τ.symm s.symm hτ' (fun c => ⟨si.symm c, hC' c⟩)
      (exists_cuspPlace_eq_comap a s si hX hC ha)
  let ph : MarkedLineTower l a ≃+* MarkedLineTower l a :=
    { toFun := fun x => ⟨τ x, m1 x x.2⟩
      invFun := fun y => ⟨τ.symm y, m2 y y.2⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_mul' := fun x y => by ext; simp
      map_add' := fun x y => by ext; simp }
  refine ⟨ph, ?_, fun c => ?_⟩
  · apply Subtype.ext
    change τ (algebraMap L A RatFunc.X) = algebraMap L A RatFunc.X
    rw [hτ, hX]
  · apply Subtype.ext
    change τ (algebraMap L A (algebraMap k' L c)) = algebraMap L A (algebraMap k' L (si c))
    rw [hτ, hC]

end HR
end G
end PadicSections
