import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FrobeniusStableLayer

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def frobeniusInvConj (ph : twT k L A l S ≃+* twT k L A l S)
    (h2 : ∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y) (g : towerGaloisGroup₂ k L A l S) :
    towerGaloisGroup₂ k L A l S :=
  AlgEquiv.ofRingEquiv (f := (ph.trans g.toRingEquiv).trans ph.symm) (fun x => by
    obtain ⟨y, hy⟩ := h2 x
    show ph.symm (g (ph (algebraMap L _ x))) = algebraMap L _ x
    rw [hy, AlgEquiv.commutes, ← hy, RingEquiv.symm_apply_apply])

theorem frobeniusInvConj_apply (ph : twT k L A l S ≃+* twT k L A l S)
    (h2 : ∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y) (g : towerGaloisGroup₂ k L A l S)
    (a : twT k L A l S) : frobeniusInvConj ph h2 g a = ph.symm (g (ph a)) := rfl

theorem twIsConj_frobeniusInvConj (ph : twT k L A l S ≃+* twT k L A l S)
    (h2 : ∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y) (g : towerGaloisGroup₂ k L A l S) :
    twIsConj ph (frobeniusInvConj ph h2 g) g := by
  intro a
  rw [frobeniusInvConj_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

theorem frobeniusInvConj_mem (hb : twBase k L A l) (ph : twT k L A l S ≃+* twT k L A l S)
    (h2 : ∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (hst : ∀ y : twT k L A l S, y ∈ IntermediateField.fixedField H ↔
        ph y ∈ IntermediateField.fixedField H)
    (g : towerGaloisGroup₂ k L A l S) (hg : g ∈ H) : frobeniusInvConj ph h2 g ∈ H := by
  haveI : IsGalois L (twT k L A l S) := (galois_towerGroup_isProL k L A l S hb).1
  have hcl : IsClosed (H : Set (towerGaloisGroup₂ k L A l S)) := H.isClosed_of_isOpen hH
  have hfs : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hcl⟩
  rw [← hfs]
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  rw [frobeniusInvConj_apply]
  have hpx : ph x ∈ IntermediateField.fixedField H := (hst x).1 hx
  have hgx : g (ph x) = ph x := (IntermediateField.mem_fixedField_iff _ _).1 hpx g hg
  rw [hgx, RingEquiv.symm_apply_apply]

end G
end PadicSections

end
