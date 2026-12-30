import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

theorem isGenus_unique₁₁ {K F : Type} [Field K] [Field F] [Algebra K F] {g g' : ℤ}
    (h : IsGenus K F g) (h' : IsGenus K F g') : g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have a := (h.1 D').2
  have b := (h'.1 D).2
  omega

section FrobeniusConjGenusUnique

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def frobeniusConjAut (ph : twT k L A l S ≃+* twT k L A l S)
    (hL : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (g : towerGaloisGroup₂ k L A l S) : towerGaloisGroup₂ k L A l S :=
  AlgEquiv.ofRingEquiv (f := (ph.symm.trans g.toRingEquiv).trans ph) (fun x => by
    obtain ⟨y, hy⟩ := hL x
    show ph (g (ph.symm (algebraMap L _ x))) = algebraMap L _ x
    rw [hy, AlgEquiv.commutes, ← hy, RingEquiv.apply_symm_apply])

theorem frobeniusConjAut_apply (ph : twT k L A l S ≃+* twT k L A l S)
    (hL : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (g : towerGaloisGroup₂ k L A l S) (x : twT k L A l S) : frobeniusConjAut ph hL g x = ph (g (ph.symm x)) := rfl

theorem frobeniusConjAut_conj (ph : twT k L A l S ≃+* twT k L A l S)
    (hL : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (g : towerGaloisGroup₂ k L A l S) : twIsConj ph g (frobeniusConjAut ph hL g) := fun _ => rfl

theorem frobeniusConjAut_mem [IsGalois L (twT k L A l S)] (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) (ph : twT k L A l S ≃+* twT k L A l S)
    (hL : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (hst : ∀ y, y ∈ IntermediateField.fixedField H → ph.symm y ∈ IntermediateField.fixedField H)
    (g : towerGaloisGroup₂ k L A l S) (hg : g ∈ H) : frobeniusConjAut ph hL g ∈ H := by
  have hc : IsClosed (H : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen H hH
  have e := InfiniteGalois.fixingSubgroup_fixedField
    (⟨H, hc⟩ : ClosedSubgroup (towerGaloisGroup₂ k L A l S))
  change _ ∈ (⟨H, hc⟩ : ClosedSubgroup (towerGaloisGroup₂ k L A l S)).1
  rw [← e, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  rw [frobeniusConjAut_apply]
  have h1 := hst x hx
  rw [IntermediateField.mem_fixedField_iff] at h1
  rw [h1 g hg, RingEquiv.apply_symm_apply]

end FrobeniusConjGenusUnique

end G
end PadicSections

end
