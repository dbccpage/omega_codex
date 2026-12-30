import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspAction

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem ptCuspE_conj (ph : twT k L A l S ≃+* twT k L A l S)
    (h3 : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (g : towerGaloisGroup₂ k L A l S) : ∃ g', twIsConj ph g g' := by
  let e : twT k L A l S ≃+* twT k L A l S := ph.symm.trans (g.toRingEquiv.trans ph)
  have he : ∀ x : L, e (algebraMap L _ x) = algebraMap L _ x := by
    intro x
    obtain ⟨y, hy⟩ := h3 x
    show ph (g (ph.symm (algebraMap L _ x))) = _
    rw [hy, AlgEquiv.commutes, ← hy, RingEquiv.apply_symm_apply]
  exact ⟨AlgEquiv.ofRingEquiv he, fun x => rfl⟩

theorem ptCuspE_conj_unique (ph : twT k L A l S ≃+* twT k L A l S) (g a b : towerGaloisGroup₂ k L A l S)
    (ha : twIsConj ph g a) (hb : twIsConj ph g b) : a = b :=
  AlgEquiv.ext fun x => (ha x).trans (hb x).symm

theorem ptCuspE_conj_symm (ph : twT k L A l S ≃+* twT k L A l S) (g n : towerGaloisGroup₂ k L A l S)
    (h : twIsConj ph.symm g n) : twIsConj ph n g := by
  intro x
  rw [h (ph.symm x)]
  simp

theorem mem_open_subgroup_of_fixes_fixedField₂ (hG : IsGalois L (twT k L A l S)) (N : Subgroup (towerGaloisGroup₂ k L A l S))
    (hN : IsOpen (N : Set (towerGaloisGroup₂ k L A l S))) (g : towerGaloisGroup₂ k L A l S)
    (h : ∀ y ∈ IntermediateField.fixedField N, g y = y) : g ∈ N := by
  haveI := hG
  have hcl : IsClosed (N : Set (towerGaloisGroup₂ k L A l S)) := N.isClosed_of_isOpen hN
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨N, hcl⟩ : ClosedSubgroup (towerGaloisGroup₂ k L A l S))
  have : g ∈ (IntermediateField.fixedField N).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact h
  rw [e] at this
  exact this

theorem ptCuspE_pre (hG : IsGalois L (twT k L A l S)) (ph : twT k L A l S ≃+* twT k L A l S)
    (h2 : ∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y)
    (N : Subgroup (towerGaloisGroup₂ k L A l S)) (hN : IsOpen (N : Set (towerGaloisGroup₂ k L A l S))) (hst : ptStab N ph)
    (n' : towerGaloisGroup₂ k L A l S) (hn' : n' ∈ N) : ∃ n ∈ N, twIsConj ph n n' := by
  obtain ⟨n, hn⟩ := ptCuspE_conj ph.symm (by simpa using h2) n'
  refine ⟨n, mem_open_subgroup_of_fixes_fixedField₂ hG N hN n fun y hy => ?_, ptCuspE_conj_symm ph n' n hn⟩
  rw [hn y]
  have h1 : ph y ∈ IntermediateField.fixedField N := (hst y).1 hy
  have h4 : n' (ph y) = ph y := (IntermediateField.mem_fixedField_iff N _).1 h1 n' hn'
  simp only [RingEquiv.symm_symm]
  rw [h4]
  simp

end G
end PadicSections

end
