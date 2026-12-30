import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Rows
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DegreeOne
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.IndexCard

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

def Frm.poleIndexLex (Φ : C.Frm) (A B' : C.Dv) : C.I A B' → C.I A B' → Prop :=
  fun x y => Φ.lex x.1 y.1

theorem Frm.isStrictTotalOrder_frame_lex (Φ : C.Frm) : IsStrictTotalOrder (C.CurvePlace₂ × ℤ) Φ.lex := by
  haveI := Φ.strictTotalOrder
  refine { trichotomous := ?_, irrefl := ?_, trans := ?_ }
  · intro x y h1 h2
    rcases trichotomous_of Φ.lt x.1 y.1 with h | h | h
    · exact absurd (Or.inl h) h1
    · rcases lt_trichotomy x.2 y.2 with h' | h' | h'
      · exact absurd (Or.inr ⟨h, h'⟩) h1
      · exact Prod.ext h h'
      · exact absurd (Or.inr ⟨h.symm, h'⟩) h2
    · exact absurd (Or.inl h) h2
  · intro x h
    rcases h with h | h
    · exact irrefl_of Φ.lt x.1 h
    · exact lt_irrefl _ h.2
  · intro x y z h1 h2
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (_root_.trans_of Φ.lt h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩

theorem Frm.isStrictTotalOrder_poleIndexLex (Φ : C.Frm) (A B' : C.Dv) :
    IsStrictTotalOrder (C.I A B') (Φ.poleIndexLex A B') := by
  haveI := Φ.isStrictTotalOrder_frame_lex
  refine { trichotomous := ?_, irrefl := ?_, trans := ?_ }
  · intro x y h1 h2
    rcases trichotomous_of Φ.lex x.1 y.1 with h | h | h
    · exact absurd h h1
    · exact Subtype.ext h
    · exact absurd h h2
  · intro x h
    exact irrefl_of Φ.lex x.1 h
  · intro x y z h1 h2
    exact _root_.trans_of Φ.lex h1 h2

theorem exists_monotone_equiv_poleIndex (Φ : C.Frm) (A B' : C.Dv) [Finite (C.I A B')] :
    ∃ e : Fin (Nat.card (C.I A B')) ≃ C.I A B', Φ.Mono (fun i => (e i).1) := by
  haveI := Φ.isStrictTotalOrder_poleIndexLex A B'
  letI : LinearOrder (C.I A B') := linearOrderOfSTO (Φ.poleIndexLex A B')
  haveI := Fintype.ofFinite (C.I A B')
  let o := Fintype.orderIsoFinOfCardEq (C.I A B') (Nat.card_eq_fintype_card (α := C.I A B')).symm
  refine ⟨o.toEquiv, fun i i' h => ?_⟩
  exact o.strictMono h

end Cv

end PadicSections.G.ThetaVarieties
