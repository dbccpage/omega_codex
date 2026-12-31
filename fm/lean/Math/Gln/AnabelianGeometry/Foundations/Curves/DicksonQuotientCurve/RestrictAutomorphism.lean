import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.Defs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem eval_dicksonPolyRec_formula {R : Type} [CommRing R] (z b : R) :
    ∀ n, (DicksonPolyRec (z * b) n).eval (z + b) = z ^ n + b ^ n
  | 0 => by simp [DicksonPolyRec]; norm_num
  | 1 => by simp [DicksonPolyRec]
  | (n + 2) => by
    rw [DicksonPolyRec, eval_sub, eval_mul, eval_mul, eval_X, eval_C, eval_dicksonPolyRec_formula z b (n + 1),
      eval_dicksonPolyRec_formula z b n]
    ring

theorem ringEquiv_mem_adjoin_of_generators {K L : Type} [Field K] [Field L] [Algebra K L] (S : Set L) (e : L →+* L)
    (hc : ∀ c : K, ∃ c' : K, e (algebraMap K L c) = algebraMap K L c')
    (hs : ∀ s ∈ S, e s ∈ IntermediateField.adjoin K S) :
    ∀ x ∈ IntermediateField.adjoin K S, e x ∈ IntermediateField.adjoin K S := by
  intro x hx
  have h : (IntermediateField.adjoin K S).toSubfield ≤
      Subfield.comap e (IntermediateField.adjoin K S).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro u (⟨c, rfl⟩ | hu)
    · obtain ⟨c', hc'⟩ := hc c
      show e (algebraMap K L c) ∈ IntermediateField.adjoin K S
      rw [hc']; exact (IntermediateField.adjoin K S).algebraMap_mem c'
    · exact hs u hu
  exact h hx

def RingAutRestrictIntermediate {K L : Type} [Field K] [Field L] [Algebra K L] (S : IntermediateField K L)
    (e : L ≃+* L) (h1 : ∀ x ∈ S, e x ∈ S) (h2 : ∀ x ∈ S, e.symm x ∈ S) : S ≃+* S where
  toFun x := ⟨e x, h1 x x.2⟩
  invFun x := ⟨e.symm x, h2 x x.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem ringAutRestrictIntermediate_val {K L : Type} [Field K] [Field L] [Algebra K L] (S : IntermediateField K L)
    (e : L ≃+* L) (h1 : ∀ x ∈ S, e x ∈ S) (h2 : ∀ x ∈ S, e.symm x ∈ S) (x : S) :
    ((RingAutRestrictIntermediate S e h1 h2 x : S) : L) = e x := rfl

end G
end PadicSections
