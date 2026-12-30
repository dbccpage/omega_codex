import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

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

def LimitLayerImage (J : As →+* UP U A) {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ) : Set (UP U A) :=
  J '' {y : As | ∃ h : y ∈ twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
    (⟨y, h⟩ : twT (UP U k) Sf As l _) ∈
      FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))}

def LayerBoundedGerms {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ) : Set (UP U A) :=
  {x | ∃ yi : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
    (∀ᶠ i in (U : Filter ℕ), yi i ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) ∧
    (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ),
      layerDegree₂ (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) (yi i) ≤ N) ∧
    x = mk U (fun i => (yi i : A i))}

def LimitLayerDegreeEq {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ) : Prop :=
  ∃ d : ℕ, (∀ᶠ i in (U : Filter ℕ),
      FiniteDimensional (L i) (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) ∧
      Module.finrank (L i) (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) = d) ∧
    Module.finrank Sf (FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) = d

def LimitLayerGenusEq {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (j : ℕ) : Prop :=
  ∃ gM : ℤ, (∀ᶠ i in (U : Filter ℕ),
      letI : Algebra (k i) (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) :=
        ((algebraMap (L i) _).comp (algebraMap (k i) (L i))).toAlgebra
      IsGenus (k i) (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) gM) ∧
    letI : Algebra (UP U k) (FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) :=
      ((algebraMap Sf _).comp (algebraMap (UP U k) Sf)).toAlgebra
    IsGenus (UP U k) (FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) gM

def AddedPlacesDistinct {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) : Prop :=
  ∀ i, Function.Injective (fun a => P a i) ∧ ∀ a c, P a i ≠ S c i

def LimitLayerGermsBase : Prop :=
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J → ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
      AddedPlacesDistinct S P → LimitLayerImage (l := l) S Sf pl As J P 0 = LayerBoundedGerms (A := A) (l := l) S P 0

def LimitLayerGermsSucc : Prop :=
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J → ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
      AddedPlacesDistinct S P → ∀ j : ℕ, LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j →
        LimitLayerImage (l := l) S Sf pl As J P (j + 1) = LayerBoundedGerms (A := A) (l := l) S P (j + 1)

def LimitLayerDegreeOfGerms : Prop :=
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J → ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
      AddedPlacesDistinct S P → ∀ j : ℕ, LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j →
        LimitLayerDegreeEq (A := A) (l := l) S Sf pl As P j

def LimitLayerGenusOfGerms : Prop :=
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J → ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
      AddedPlacesDistinct S P → ∀ j : ℕ, LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j →
        LimitLayerGenusEq (A := A) (l := l) S Sf pl As P j


def TowerGaloisKummerGenerated : Prop :=
  ∀ (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ) (S : Set (HPlace K F)),
    IsAlgClosed K → IsFunField K F → IsAlgClosed E → Algebra.IsAlgebraic F E → l.Prime → (l : K) ≠ 0 →
    S.Finite →
    IsGalois F (twT K F E l S) ∧ ∀ j : ℕ,
      FrattiniLayerField K F E l (j + 1) S = IntermediateField.adjoin F {y : twT K F E l S | y ^ l ∈ FrattiniLayerField K F E l j S}

def UniformLayerBounds : Prop :=
  ∀ (g : ℤ) (l n0 j : ℕ), l.Prime → ∃ N : ℕ,
  ∀ (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (S : Set (HPlace K F)),
    IsAlgClosed K → IsFunField K F → IsGenus K F g → V.IsAlgebraicOverFiniteField K → IsAlgClosed E →
    Algebra.IsAlgebraic F E → (l : K) ≠ 0 → S.Finite → S.ncard ≤ n0 →
    FiniteDimensional F (FrattiniLayerField K F E l j S) ∧ Module.finrank F (FrattiniLayerField K F E l j S) ≤ N ∧
    (∃ gM : ℤ, gM ≤ N ∧
      letI : Algebra K (FrattiniLayerField K F E l j S) := ((algebraMap F (FrattiniLayerField K F E l j S)).comp (algebraMap K F)).toAlgebra
      IsGenus K (FrattiniLayerField K F E l j S) gM) ∧
    ∃ ys : Fin N → twT K F E l S, (∀ t, ys t ^ l ∈ FrattiniLayerField K F E l j S ∧
        layerDegree₂ K F E l j S (ys t ^ l) ≤ N ∧ layerDegree₂ K F E l (j + 1) S (ys t) ≤ N) ∧
      FrattiniLayerField K F E l (j + 1) S =
        IntermediateField.adjoin F ((FrattiniLayerField K F E l j S : Set (twT K F E l S)) ∪ Set.range ys)

def KummerRootLimitTransfer : Prop :=
  FramedCurveLimitHypotheses (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ J : As →+* UP U A, IsEmb Sf iota As J → ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
      AddedPlacesDistinct S P → ∀ j : ℕ, LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j →
      ∀ (y : As) (yi : ∀ i, A i), J y = mk U yi →
        (∃ h : y ^ l ∈ twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))),
          (⟨y ^ l, h⟩ : twT (UP U k) Sf As l _) ∈
            FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) →
        (y ∈ twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) ↔
          ∀ᶠ i in (U : Filter ℕ), yi i ∈ twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))

theorem limitLayerGerms_induction (hB : LimitLayerGermsBase (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hS : LimitLayerGermsSucc (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hD : LimitLayerDegreeOfGerms (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hG : LimitLayerGenusOfGerms (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LimitLayerEqBoundedGerms (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J hJ s P hP j
  have hL : ∀ j, LimitLayerImage (l := l) S Sf pl As J P j = LayerBoundedGerms (A := A) (l := l) S P j := by
    intro j
    induction j with
    | zero => exact hB hyp J hJ s P hP
    | succ j ih => exact hS hyp J hJ s P hP j ih
  obtain ⟨d, hd1, hd2⟩ := hD hyp J hJ s P hP j (hL j)
  obtain ⟨gM, hg1, hg2⟩ := hG hyp J hJ s P hP j (hL j)
  exact ⟨hL j, d, hd1, hd2, gM, hg1, hg2⟩

end UltralimitFunctionField
end G
end PadicSections
