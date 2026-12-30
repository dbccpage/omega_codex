import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralInduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusHypotheses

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

def LimitIsFunFieldGeneral : Prop :=
  UltralimitFunFieldAE (k := k) (L := L) U g →
  FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    IsAlgClosed (UP U k) ∧ IsFunField (UP U k) Sf

def LimitOrderDvdTransferGeneral : Prop :=
  UltralimitFunFieldAE (k := k) (L := L) U g →
  FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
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
