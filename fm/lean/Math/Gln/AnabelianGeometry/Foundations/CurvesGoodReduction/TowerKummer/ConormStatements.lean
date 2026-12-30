import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PassageToCompletion

noncomputable section

namespace PadicSections
namespace V

open B

def PlaceLiesOverAlong {K FK E' FE' : Type} [Field K] [Field FK] [Field E'] [Field FE'] [Algebra K FK]
    [Algebra E' FE'] (j : FK →+* FE') (P : HPlace K FK) (Q : HPlace E' FE') : Prop :=
  ∀ a : FK, a ∈ P.1 ↔ j a ∈ Q.1

def PlaceHasUniformizer₃ : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsFunField k F →
    ∀ V : HPlace k F, ∃ t : F, IsUnif V t

def ConstExtPlacesOverPlace : Prop :=
  ∀ (K FK E' FE' : Type) [Field K] [CharZero K] [Field FK] [Field E'] [Field FE'] [Algebra K FK]
    [Algebra E' FE'] (ι : K →+* E') (j : FK →+* FE'), IsFunField K FK → IsFunField E' FE' →
    IsConstExtAlong K FK E' FE' ι j → ∀ P : HPlace K FK,
    ∃ (s : Finset (HPlace E' FE')) (e : HPlace E' FE' → ℕ),
      (∀ Q, Q ∈ s ↔ PlaceLiesOverAlong j P Q) ∧ (∀ Q ∈ s, 0 < Q.deg) ∧
      (∀ Q ∈ s, ∀ t tQ : _, IsUnif P t → IsUnif Q tQ → Q.1.valuation (j t) = Q.1.valuation tQ ^ e Q) ∧
      ∑ Q ∈ s, e Q * Q.deg = P.deg

end V
end PadicSections
