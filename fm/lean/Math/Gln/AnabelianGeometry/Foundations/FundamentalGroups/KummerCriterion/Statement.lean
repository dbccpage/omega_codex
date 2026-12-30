import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Induction
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusHypotheses

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

def OrderDvdOffPlaces (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l j : ℕ)
    (S : Set (HPlace K F)) (x : FrattiniLayerField K F E l j S) : Prop :=
  ∀ W : ValuationSubring (FrattiniLayerField K F E l j S), W ≠ ⊤ →
    (∀ c : K, algebraMap F (FrattiniLayerField K F E l j S) (algebraMap K F c) ∈ W) →
    ¬ twOverSet K F S (FrattiniLayerField K F E l j S) W →
    ∃ h : FrattiniLayerField K F E l j S, h ≠ 0 ∧ W.valuation x = W.valuation h ^ l

def KummerRootMemTowerCriterion : Prop :=
  ∀ (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ) (S : Set (HPlace K F)),
    IsAlgClosed K → IsFunField K F → IsAlgClosed E → Algebra.IsAlgebraic F E → l.Prime → (l : K) ≠ 0 →
    S.Finite → ∀ (j : ℕ) (z : E) (x : FrattiniLayerField K F E l j S), (((x : twT K F E l S) : E) = z ^ l) → z ≠ 0 →
    (z ∈ twT K F E l S ↔ OrderDvdOffPlaces K F E l j S x)

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

def LimitIsFunField : Prop :=
  UltralimitFunFieldAE (k := k) (L := L) U g →
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    IsAlgClosed (UP U k) ∧ IsFunField (UP U k) Sf

def LimitOrderDvdTransfer : Prop :=
  UltralimitFunFieldAE (k := k) (L := L) U g →
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J → ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
      AddedPlacesDistinct S P → ∀ j : ℕ, LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j →
      ∀ (x : FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))))
        (xi : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))),
        (∀ᶠ i in (U : Filter ℕ), xi i ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) →
        (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ),
          layerDegree₂ (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) (xi i) ≤ N) →
        J x.1.1 = mk U (fun i => (xi i : A i)) → x ≠ 0 →
        (OrderDvdOffPlaces (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) x ↔
          ∀ᶠ i in (U : Filter ℕ), ∃ h : xi i ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
            OrderDvdOffPlaces (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) ⟨xi i, h⟩)

end UltralimitFunctionField
end G
end PadicSections
