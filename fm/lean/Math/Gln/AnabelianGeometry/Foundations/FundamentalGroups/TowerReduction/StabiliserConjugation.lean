import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def TowerPlacePush (τ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap (τ.symm : twT k L A l S ≃+* twT k L A l S).toRingHom, by
    intro h
    apply W.2.1
    rw [eq_top_iff]
    intro x _
    have : τ x ∈ W.1.comap (τ.symm : twT k L A l S ≃+* twT k L A l S).toRingHom := by
      rw [h]; exact trivial
    simpa using this, fun c => by
    show τ.symm (algebraMap L _ (algebraMap k L c)) ∈ W.1
    rw [AlgEquiv.commutes]; exact W.2.2 c⟩

theorem mem_towerPlacePush_iff (τ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (x : twT k L A l S) :
    x ∈ (TowerPlacePush τ W).1 ↔ τ.symm x ∈ W.1 := Iff.rfl

theorem comap_towerPlacePush (τ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    (TowerPlacePush τ W).1.comap (algebraMap L (twT k L A l S)) =
      W.1.comap (algebraMap L (twT k L A l S)) := by
  ext a
  show τ.symm (algebraMap L _ a) ∈ W.1 ↔ _
  rw [AlgEquiv.commutes]; rfl

theorem twStab_towerPlacePush (τ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    twStab (TowerPlacePush τ W) = (twStab W).map (MulAut.conj τ).toMonoidHom := by
  ext σ
  constructor
  · intro hσ
    refine ⟨τ⁻¹ * σ * τ, fun b => ?_, by simp [mul_assoc]⟩
    have := hσ (τ b)
    rw [mem_towerPlacePush_iff, mem_towerPlacePush_iff] at this
    simpa [AlgEquiv.mul_apply] using this
  · rintro ⟨g, hg, rfl⟩ a
    rw [mem_towerPlacePush_iff, mem_towerPlacePush_iff]
    have := hg (τ.symm a)
    simpa [AlgEquiv.mul_apply, MulAut.conj_apply] using this

def TowerGaloisConj (τ : towerGaloisGroup₂ k L A l S) : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k L A l S where
  toMulEquiv := MulAut.conj τ
  continuous_toFun := by
    show Continuous fun g => τ * g * τ⁻¹
    exact (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := by
    show Continuous fun g => τ⁻¹ * g * τ⁻¹⁻¹
    exact (continuous_const.mul continuous_id).mul continuous_const

end G
end PadicSections
