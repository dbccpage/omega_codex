import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedFieldModel.InvariantSpan
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B UltralimitFunctionField

variable (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l m : ℕ) (S : Set (HPlace k L))

def frattiniLayer : Type := FrattiniLayerField k L A l m S

instance : Field (frattiniLayer k L A l m S) := inferInstanceAs (Field (FrattiniLayerField k L A l m S))

instance : Algebra L (frattiniLayer k L A l m S) := inferInstanceAs (Algebra L (FrattiniLayerField k L A l m S))

instance : Algebra k (frattiniLayer k L A l m S) :=
  ((algebraMap L (frattiniLayer k L A l m S)).comp (algebraMap k L)).toAlgebra

variable {k L A l m S}

def frattiniLayerIncl (x : frattiniLayer k L A l m S) : twT k L A l S :=
  ((show FrattiniLayerField k L A l m S from x) : twT k L A l S)

def IsInducedLayerAction {Q : Type} [Group Q] (nu : towerGaloisGroup₂ k L A l S →* Q) (ρ : Q →* (frattiniLayer k L A l m S ≃ₐ[k] frattiniLayer k L A l m S)) :
    Prop :=
  ∀ (g : towerGaloisGroup₂ k L A l S) (x : frattiniLayer k L A l m S), frattiniLayerIncl (ρ (nu g) x) = g (frattiniLayerIncl x)

variable (k L A l m S)

open Classical in
def layerCusps : Finset (HPlace k (frattiniLayer k L A l m S)) :=
  let X := {V : HPlace k (frattiniLayer k L A l m S) | ∃ W ∈ S, V.1.comap (algebraMap L (frattiniLayer k L A l m S)) = W.1}
  if h : X.Finite then h.toFinset else ∅

open Classical in
def layerTorsionSupport (j : ℕ) : Finset (HPlace k (frattiniLayer k L A l m S)) :=
  if h : (torsionSupport (layerCusps k L A l m S : Set _) (l ^ j)).Finite then h.toFinset else ∅

variable {k L A l m S}

open Classical in
def layerToBase (x : frattiniLayer k L A l m S) : L :=
  if h : ∃ y : L, algebraMap L (frattiniLayer k L A l m S) y = x then h.choose else 0

end MarkedCurveModel
end G
end PadicSections
