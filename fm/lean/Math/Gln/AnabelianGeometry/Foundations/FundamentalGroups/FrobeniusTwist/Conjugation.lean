import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  {l : ℕ} {S : Set (HPlace k L)}

theorem exists_towerIsConj (ph : twT k L A l S ≃+* twT k L A l S)
    (h3 : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (g : towerGaloisGroup₂ k L A l S) : ∃ g' : towerGaloisGroup₂ k L A l S, twIsConj ph g g' := by
  refine ⟨AlgEquiv.ofRingEquiv (f := ph.symm.trans (g.toRingEquiv.trans ph)) ?_, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := h3 x
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
    rw [hy, AlgEquiv.commutes, ← hy, RingEquiv.apply_symm_apply]
  · intro x
    rfl

theorem towerIsConj_trans {f₁ f₂ : twT k L A l S ≃+* twT k L A l S} {a b c : towerGaloisGroup₂ k L A l S}
    (h₁ : twIsConj f₁ a b) (h₂ : twIsConj f₂ b c) : twIsConj (f₁.trans f₂) a c := by
  intro x
  rw [h₂ x, h₁]
  rfl

theorem towerIsConj_congr {f₁ f₂ : twT k L A l S ≃+* twT k L A l S}
    (h : ∀ x, f₁ x = f₂ x) {a b : towerGaloisGroup₂ k L A l S} (h₁ : twIsConj f₁ a b) : twIsConj f₂ a b := by
  have : f₁ = f₂ := RingEquiv.ext h
  subst this
  exact h₁

theorem towerIsConj_unique {f : twT k L A l S ≃+* twT k L A l S} {a b c : towerGaloisGroup₂ k L A l S}
    (h₁ : twIsConj f a b) (h₂ : twIsConj f a c) : b = c := by
  ext x
  rw [h₁ x, h₂ x]

theorem towerIsConj_inner (ga g : towerGaloisGroup₂ k L A l S) :
    twIsConj ga.toRingEquiv g (ga * g * ga⁻¹) := by
  intro x
  rfl

end G
end PadicSections

end
