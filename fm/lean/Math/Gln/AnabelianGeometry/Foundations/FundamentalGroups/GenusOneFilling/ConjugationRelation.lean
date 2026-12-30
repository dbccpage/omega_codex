import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Substatements

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneFreeBasis

open HR B

def towerAutConjugate {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S)
    (hph : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) (s : towerGaloisGroup₂ k L A l S) :
    towerGaloisGroup₂ k L A l S :=
  AlgEquiv.ofRingEquiv (f := (ph.symm.trans s.toRingEquiv).trans ph) (fun x => by
    obtain ⟨y, hy⟩ := hph x
    show ph (s (ph.symm (algebraMap L _ x))) = algebraMap L _ x
    rw [hy, AlgEquiv.commutes, ← hy, RingEquiv.apply_symm_apply])

theorem towerAutConjugate_apply {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S)
    (hph : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) (s : towerGaloisGroup₂ k L A l S) (x) :
    towerAutConjugate ph hph s x = ph (s (ph.symm x)) := rfl

theorem frobenius_conj_relation_descends {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l n m : ℕ}
    {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    {F : Subgroup E} {F' : Subgroup E'} (q : E →* E') {S : Fin n → HPlace k L} {σ : Fin m → Fin n}
    (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F) (al' : towerGaloisGroup₂ k L A l (Set.range (S ∘ σ)) ≃ₜ* F')
    (res : towerGaloisGroup₂ k L A l (Set.range S) →* towerGaloisGroup₂ k L A l (Set.range (S ∘ σ)))
    (hres : ∀ si, FrattiniFrame.IsRes l si (res si)) (hsur : Function.Surjective res)
    (hc : ∀ s, ((al' (res s) : F') : E') = q ((al s : F) : E))
    (ph : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S))
    (ph' : twT k L A l (Set.range (S ∘ σ)) ≃+* twT k L A l (Set.range (S ∘ σ)))
    (hph : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (hag : ∀ x : twT k L A l (Set.range (S ∘ σ)), ∃ y : twT k L A l (Set.range S),
      (y : A) = (x : A) ∧ ((ph y : _) : A) = ((ph' x : _) : A))
    (e : E) (hR : MarkingIntertwinesConj F l S ph al e) : MarkingIntertwinesConj F' l (S ∘ σ) ph' al' (q e) := by
  intro τ τ' hτ
  obtain ⟨s, rfl⟩ := hsur τ
  set s2 := towerAutConjugate ph hph s with hs2
  have hconj : twIsConj ph s s2 := fun x => rfl
  have key : res s2 = τ' := by
    ext y
    set x := ph'.symm y with hx
    obtain ⟨z, hz1, hz2⟩ := hag x
    have hz3 : ((ph z : _) : A) = (y : A) := by rw [hz2, hx, RingEquiv.apply_symm_apply]
    have h1 : ((res s2 y : _) : A) = ((s2 (ph z) : _) : A) := hres s2 y (ph z) hz3
    have h2 : s2 (ph z) = ph (s z) := by
      rw [hs2, towerAutConjugate_apply, RingEquiv.symm_apply_apply]
    obtain ⟨w', hw1, hw2⟩ := hag (res s x)
    have h3 : ((res s x : _) : A) = ((s z : _) : A) := hres s x z hz1
    have h4 : w' = s z := Subtype.ext (hw1.trans h3)
    rw [h1, h2, ← h4, hw2, hτ y]
  rw [← key, hc, hc, hR s s2 hconj]
  simp [map_mul, map_inv]

end GenusOneFreeBasis
end G
end PadicSections
