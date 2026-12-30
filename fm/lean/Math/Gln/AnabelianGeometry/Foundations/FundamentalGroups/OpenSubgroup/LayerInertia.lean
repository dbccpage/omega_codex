import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.CompatibleRestrictions

noncomputable section

namespace PadicSections
namespace G

open B

section LayerConjugateInertia

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem towerGaloisGroup_ext (a a' : towerGaloisGroup₂ k L A l S)
    (h : ∀ (y : A) (h1 : y ∈ twT k L A l S), ((a ⟨y, h1⟩ : twT k L A l S) : A) = a' ⟨y, h1⟩) :
    a = a' :=
  AlgEquiv.ext fun x => Subtype.ext (h x.1 x.2)

theorem eq_of_twIsConj {ph : twT k L A l S ≃+* twT k L A l S} {g a b : towerGaloisGroup₂ k L A l S}
    (ha : twIsConj ph g a) (hb : twIsConj ph g b) : a = b :=
  AlgEquiv.ext fun x => (ha x).trans (hb x).symm

theorem notMem_inertiaGroupsOver_empty (I : Subgroup (towerGaloisGroup₂ k L A l ∅)) : I ∉ towerInertiaGroupsOverSet l (∅ : Set (HPlace k L)) := by
  rintro ⟨W, ⟨V, hV, -⟩, -⟩
  exact hV

theorem layer_restriction_conj {L₁ : Type} [Field L₁] [Algebra k L₁] [Algebra L₁ A]
    (inc : ∀ y, y ∈ twT k L₁ A l ∅ → y ∈ twT k L A l S)
    (phH : twT k L₁ A l ∅ ≃+* twT k L₁ A l ∅) (ph : twT k L A l S ≃+* twT k L A l S)
    (hphA : ∀ (y : A) (h₁ : y ∈ twT k L₁ A l ∅) (h₂ : y ∈ twT k L A l S),
      ((phH ⟨y, h₁⟩ : twT k L₁ A l ∅) : A) = ph ⟨y, h₂⟩)
    (a a1 : towerGaloisGroup₂ k L₁ A l ∅) (b b1 : towerGaloisGroup₂ k L A l S)
    (ha : ∀ (y : A) (h₁ : y ∈ twT k L₁ A l ∅) (h₂ : y ∈ twT k L A l S),
      ((a ⟨y, h₁⟩ : twT k L₁ A l ∅) : A) = b ⟨y, h₂⟩)
    (ha1 : ∀ (y : A) (h₁ : y ∈ twT k L₁ A l ∅) (h₂ : y ∈ twT k L A l S),
      ((a1 ⟨y, h₁⟩ : twT k L₁ A l ∅) : A) = b1 ⟨y, h₂⟩)
    (hb : twIsConj ph b b1) : twIsConj phH a a1 :=
  conj_of_restrictions_agree inc phH ph hphA a a1 b b1 ha ha1 hb

end LayerConjugateInertia

end G
end PadicSections

end
