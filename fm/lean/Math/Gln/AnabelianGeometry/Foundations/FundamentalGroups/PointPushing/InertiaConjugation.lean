import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem twStab_map_conj_eq {S : Set (HPlace k L)} (W₁ W₂ : towerPlace k L A l S)
    (φ : twT k L A l S ≃+* twT k L A l S) (c : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S)
    (hc : ∀ σ, twIsConj φ σ (c σ)) (hW : ∀ a, a ∈ W₂.1 ↔ φ.symm a ∈ W₁.1) :
    (twStab W₁).map c.toMonoidHom = twStab W₂ := by
  ext σ'
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    intro a
    show c σ a ∈ W₂.1 ↔ a ∈ W₂.1
    rw [hc σ a, hW, hW, RingEquiv.symm_apply_apply]
    exact hσ _
  · intro hσ'
    refine ⟨c.symm σ', ?_, by simp⟩
    intro a
    have e1 : σ' (φ a) = φ (c.symm σ' a) := by
      have := hc (c.symm σ') (φ a)
      rw [MulEquiv.apply_symm_apply, RingEquiv.symm_apply_apply] at this
      exact this
    have h1 := hW (φ (c.symm σ' a))
    have h2 := hW (φ a)
    rw [RingEquiv.symm_apply_apply] at h1 h2
    rw [← h1, ← e1, ← h2]
    exact hσ' _

theorem twIsConj_mulAut_conj {S : Set (HPlace k L)} (g σ : towerGaloisGroup₂ k L A l S) :
    twIsConj g.toRingEquiv σ (MulAut.conj g σ) := by
  intro a
  rfl

def TowerPlaceImageRingAut {S : Set (HPlace k L)} (W : towerPlace k L A l S) (φ : twT k L A l S ≃+* twT k L A l S)
    (hk : ∀ c : k, φ.symm (algebraMap L _ (algebraMap k L c)) ∈ W.1) : towerPlace k L A l S :=
  ⟨W.1.comap φ.symm.toRingHom, by
    refine ⟨fun h => W.2.1 ?_, fun c => hk c⟩
    rw [eq_top_iff]
    intro b _
    have : φ b ∈ W.1.comap φ.symm.toRingHom := by rw [h]; trivial
    simpa using this⟩

theorem towerPlaceImageRingAut_mem {S : Set (HPlace k L)} (W : towerPlace k L A l S) (φ : twT k L A l S ≃+* twT k L A l S)
    (hk : ∀ c : k, φ.symm (algebraMap L _ (algebraMap k L c)) ∈ W.1) (a) :
    a ∈ (TowerPlaceImageRingAut W φ hk).1 ↔ φ.symm a ∈ W.1 := Iff.rfl

end G
end PadicSections
