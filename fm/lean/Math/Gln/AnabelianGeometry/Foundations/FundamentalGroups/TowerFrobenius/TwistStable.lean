import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement

noncomputable section

namespace PadicSections
namespace G

open B

section

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem fixedField_stable_pow {S : Set (HPlace k L)} (N : Subgroup (towerGaloisGroup₂ k L A l S))
    (ph : twT k L A l S ≃+* twT k L A l S) (h : ptStab N ph) : ∀ t : ℕ, ptStab N (ph ^ t) := by
  intro t
  induction t with
  | zero => intro y; simp
  | succ t ih =>
    intro y
    rw [pow_succ]
    change y ∈ IntermediateField.fixedField N ↔ (ph ^ t) (ph y) ∈ IntermediateField.fixedField N
    exact (h y).trans (ih (ph y))

theorem apply_mem_fixedField_of_normal {S : Set (HPlace k L)} (N : Subgroup (towerGaloisGroup₂ k L A l S)) (hN : N.Normal)
    (ga : towerGaloisGroup₂ k L A l S) (y : twT k L A l S) :
    y ∈ IntermediateField.fixedField N → ga y ∈ IntermediateField.fixedField N := by
  intro hy n
  have hm : ga⁻¹ * (n : towerGaloisGroup₂ k L A l S) * ga ∈ N := by
    have := hN.conj_mem _ n.2 ga⁻¹
    simpa using this
  have h1 := hy ⟨_, hm⟩
  change (ga⁻¹ * (n : towerGaloisGroup₂ k L A l S) * ga) y = y at h1
  change (n : towerGaloisGroup₂ k L A l S) (ga y) = ga y
  have h2 := congrArg ga h1
  simpa [AlgEquiv.mul_apply] using h2

theorem stabTwAt : ptStabTwAt (k := k) (L := L) (A := A) (l := l) := by
  intro S Q ph _ N hN hs ga t _ y
  have hp := fixedField_stable_pow N ph hs t y
  change y ∈ IntermediateField.fixedField N ↔ ga ((ph ^ t) y) ∈ IntermediateField.fixedField N
  refine hp.trans ⟨apply_mem_fixedField_of_normal N hN ga _, fun h => ?_⟩
  have := apply_mem_fixedField_of_normal N hN ga⁻¹ _ h
  simpa using this

end

theorem stabilizerTwistOnTower_holds : StabilizerTwistOnTower := fun k L A _ _ _ _ _ l =>
  stabTwAt (k := k) (L := L) (A := A) (l := l)

end G
end PadicSections

end
