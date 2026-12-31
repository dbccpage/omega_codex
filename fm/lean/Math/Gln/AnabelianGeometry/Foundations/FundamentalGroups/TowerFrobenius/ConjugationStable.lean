import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement

noncomputable section

namespace PadicSections
namespace G

open B

section

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def towerConjugation {S : Set (HPlace k L)} (f : twT k L A l S ≃+* twT k L A l S)
    (hf : ∀ x : L, ∃ y : L, f.symm (algebraMap L _ x) = algebraMap L _ y)
    (g : towerGaloisGroup₂ k L A l S) : towerGaloisGroup₂ k L A l S :=
  AlgEquiv.ofRingEquiv (f := (f.symm.trans g.toRingEquiv).trans f) (by
    intro x
    obtain ⟨y, hy⟩ := hf x
    change f (g (f.symm (algebraMap L _ x))) = algebraMap L _ x
    rw [hy, AlgEquiv.commutes, ← hy]
    simp)

theorem towerConjugation_isConj {S : Set (HPlace k L)} (f : twT k L A l S ≃+* twT k L A l S)
    (hf : ∀ x : L, ∃ y : L, f.symm (algebraMap L _ x) = algebraMap L _ y)
    (g : towerGaloisGroup₂ k L A l S) : twIsConj f g (towerConjugation f hf g) := fun _ => rfl

theorem towerConjugation_left {S : Set (HPlace k L)} (f : twT k L A l S ≃+* twT k L A l S)
    (hf : ∀ x : L, ∃ y : L, f.symm (algebraMap L _ x) = algebraMap L _ y)
    (hf' : ∀ x : L, ∃ y : L, f.symm.symm (algebraMap L _ x) = algebraMap L _ y) :
    Function.LeftInverse (towerConjugation f hf) (towerConjugation f.symm hf') := by
  intro g
  refine AlgEquiv.ext fun x => ?_
  change f (f.symm (g (f.symm.symm (f.symm x)))) = g x
  simp

theorem tower_isConj_trans {S : Set (HPlace k L)} (f f' : twT k L A l S ≃+* twT k L A l S)
    (g g' g'' : towerGaloisGroup₂ k L A l S) (h1 : twIsConj f g g') (h2 : twIsConj f' g' g'') :
    twIsConj (f' * f) g g'' := by
  intro x
  rw [h2 x, h1]
  rfl

theorem tower_isConj_symm {S : Set (HPlace k L)} (f : twT k L A l S ≃+* twT k L A l S)
    (g g' : towerGaloisGroup₂ k L A l S) (h : twIsConj f g g') : twIsConj f.symm g' g := by
  intro x
  rw [h]
  simp

theorem stab_symm {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (f : twT k L A l S ≃+* twT k L A l S) (h : ptStab H f) : ptStab H f.symm := by
  intro y
  have := h (f.symm y)
  simp only [RingEquiv.apply_symm_apply] at this
  exact this.symm

theorem conj_mem_of_fixedField_stable {S : Set (HPlace k L)} [IsGalois L (twT k L A l S)]
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsClosed (H : Set (towerGaloisGroup₂ k L A l S)))
    (f : twT k L A l S ≃+* twT k L A l S) (hs : ptStab H f) (g g' : towerGaloisGroup₂ k L A l S)
    (hc : twIsConj f g g') (hg : g ∈ H) : g' ∈ H := by
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨H, hH⟩ : ClosedSubgroup (towerGaloisGroup₂ k L A l S))
  change (IntermediateField.fixedField H).fixingSubgroup = H at e
  rw [← e, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have hy' : f.symm y ∈ IntermediateField.fixedField H := by
    rw [hs (f.symm y)]; simpa using hy
  rw [hc y]
  have : g (f.symm y) = f.symm y := ((IntermediateField.mem_fixedField_iff _ _).1 hy') g hg
  rw [this]
  simp

theorem fixedField_stable_of_conj_stable {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (f : twT k L A l S ≃+* twT k L A l S)
    (hA : ∀ h ∈ H, ∃ h' ∈ H, twIsConj f h h') (hB : ∀ h ∈ H, ∃ h₀ ∈ H, twIsConj f h₀ h) :
    ptStab H f := by
  intro y
  simp only [IntermediateField.mem_fixedField_iff]
  constructor
  · intro hy h hh
    obtain ⟨h₀, hh₀, hc⟩ := hB h hh
    rw [hc (f y)]
    simp [hy h₀ hh₀]
  · intro hy h hh
    obtain ⟨h', hh', hc⟩ := hA h hh
    have := hy h' hh'
    rw [hc (f y)] at this
    simpa using this

end

end G
end PadicSections

end
