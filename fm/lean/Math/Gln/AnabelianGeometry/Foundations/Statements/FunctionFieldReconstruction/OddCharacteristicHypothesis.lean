import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

def divisorEquivOfPlaceEquiv (be : HPlace k F ≃ HPlace k' F') : HDiv k F ≃+ HDiv k' F' :=
  Finsupp.domCongr be

def ClassHasNoGoodReducedPair (p l n : ℕ) (c : Pic k F) : Prop :=
  ∀ D : HDiv k F, (QuotientAddGroup.mk D : Pic k F) = c → HasNoGoodReducedPair p l n D

def TIn (p l n : ℕ) (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') : Prop :=
  (∀ E' D' : HDiv k' F', (E', D') ∈ WGa k' F' n →
    ∃ (D : HDiv k F) (h : ((divisorEquivOfPlaceEquiv be).symm E', D) ∈ WGa k F n),
      mp ⟨_, h⟩ = QuotientAddGroup.mk D') ∧
  (∀ (x : WGa k F n) (D' : HDiv k' F'), mp x = QuotientAddGroup.mk D' →
    (divisorEquivOfPlaceEquiv be x.1.1, D') ∈ WGa k' F' n) ∧
  (∀ (D : HDiv k F) (h : ((0 : HDiv k F), D) ∈ WGa k F n), D ∈ Prin k F → mp ⟨_, h⟩ = 0) ∧
  (∀ (A B D : HDiv k F) (h : (A - B, D) ∈ WGa k F n) (D' : HDiv k' F'), IsReducedPair A B →
    mp ⟨_, h⟩ = QuotientAddGroup.mk D' →
      (NoExactFormTriple p l n A B D ↔ NoExactFormTriple p l n (divisorEquivOfPlaceEquiv be A) (divisorEquivOfPlaceEquiv be B) D'))

end G
end PadicSections

end
