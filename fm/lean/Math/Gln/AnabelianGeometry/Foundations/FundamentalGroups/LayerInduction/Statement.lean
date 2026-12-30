import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralInduction

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

def LimitFieldIsFunctionField : Prop :=
  FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    IsAlgClosed (UP U k) ∧ IsFunField (UP U k) Sf ∧ ((l : UP U k) ≠ 0)

def RootDegreeBoundInLayer : Prop :=
  ∀ (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ) (S : Set (HPlace K F))
    (j N : ℕ) (y : twT K F E l S), IsAlgClosed K → IsFunField K F → 0 < l →
    y ^ l ∈ FrattiniLayerField K F E l j S → y ∈ FrattiniLayerField K F E l (j + 1) S → FiniteDimensional F (FrattiniLayerField K F E l (j + 1) S) →
    Module.finrank F (FrattiniLayerField K F E l (j + 1) S) ≤ N →
    layerDegree₂ K F E l (j + 1) S y ≤ N * layerDegree₂ K F E l j S (y ^ l)

def LayerGeneratorsGermForm : Prop :=
  FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)), AddedPlacesDistinct S P → ∀ (j R : ℕ)
      (ys : ∀ i, Fin R → twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))),
      (∀ᶠ i in (U : Filter ℕ), ∀ t, ys i t ∈ FrattiniLayerField (k i) (L i) (A i) l (j + 1) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) →
      (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), ∀ t,
        layerDegree₂ (k i) (L i) (A i) l (j + 1) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) (ys i t) ≤ N) →
      (∀ᶠ i in (U : Filter ℕ), FrattiniLayerField (k i) (L i) (A i) l (j + 1) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) =
        IntermediateField.adjoin (L i) ((FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) :
          Set (twT (k i) (L i) (A i) l _)) ∪ Set.range (ys i))) →
      LayerBoundedGerms (A := A) (l := l) S P (j + 1) =
        (Subfield.closure (LayerBoundedGerms (A := A) (l := l) S P j ∪
          Set.range fun t => mk U (fun i => ((ys i t : twT (k i) (L i) (A i) l _) : A i))) : Set (UP U A))

end UltralimitFunctionField
end G
end PadicSections
