import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CofinalLayers.Main

namespace PadicSections.G

open B

theorem genRigCofFree (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (hk : IsAlgClosed k) (hA : IsAlgClosed A) (halg : Algebra.IsAlgebraic L A) (hF : B.IsFunField k L)
    (p l : ℕ) (hp : p.Prime) (hc : CharP k p) (hl : l.Prime) (hlp : l ≠ p) (hPic : UltralimitFunctionField.PicAll)
    (S : Set (HPlace k L)) (hS : twHypS (k := k) (L := L) S) (a : twT k L A l S) :
    ∃ N : IntermediateField L A, GenRigLayer l S N ∧ GenRigGood k L A N ∧ (a : A) ∈ N :=
  genRigCof k L A hk hA halg hF p l hp hc hl hlp hPic S hS (RingEquiv.refl _)
    (fun _ => rfl) (fun x => ⟨x, rfl⟩) (fun x => ⟨x, rfl⟩) (fun _ _ => rfl) a

end PadicSections.G
