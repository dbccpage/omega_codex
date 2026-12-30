import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.ConstructionWithPairing
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.RankOne

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.O

def DegreeOnePlaceReducesToDegreeOne : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : V.GoodRed E O F Fb), V.ClosedRk1 E O → G.NoDefect →
    ∀ (P : HPlace E F) (W : HPlace (IsLocalRing.ResidueField O) Fb), P.deg = 1 → G.RedAt P W →
      W.deg = 1

def KeyFormsIntegralOnResidueDisc : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h), ChartOverFormsHypotheses D B →
    ∀ (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt D.q).comap D.C.io)) D.C.Fb)
      (tp : D.C.FZ) (ex : D.C.G.discRing2 W →+* PowerSeries ((PadicComplexInt D.q).comap D.C.io)),
      D.C.G.IsDiscExp2 W tp ex →
      ∃ b : Fin D.C.h → D.C.G.discRing2 W,
        ∀ j, B.et j = (b j : D.C.FZ) • KaehlerDifferential.D D.C.E D.C.FZ tp

def DiscExpansionEqAdicExpansion : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : V.GoodRed E O F Fb), V.ClosedRk1 E O → G.NoDefect →
    ∀ (W : HPlace (IsLocalRing.ResidueField O) Fb), W.deg = 1 → ∀ (t : F)
      (ex : G.discRing2 W →+* PowerSeries O), G.IsDiscExp2 W t ex →
      ∀ P : HPlace E F, P.deg = 1 → G.RedAt P W → IsUnif P t → ∀ f : G.discRing2 W,
        IsSer P t (f : F) (fun n => ((PowerSeries.coeff n (ex f) : O) : E))

def AdicExpansionCoeffUnique : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (P : HPlace k F) (t : F), IsUnif P t → ∀ (f : F) (a a' : ℕ → k),
      IsSer P t f a → IsSer P t f a' → a = a'

def FormExpansionEqCoeffExpansion : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (P : HPlace k F) (t : F), IsUnif P t → ∀ (ω : KaehlerDifferential k F) (b : F) (a : ℕ → k),
      IsFormSer P t ω a → ω = b • KaehlerDifferential.D k F t → IsSer P t b a

def ReducedFormsAreBasis : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h), ChartHypothesesNewForms D B →
    ∃ ωb : Fin D.C.h → KaehlerDifferential D.kq D.C.Fb, (∀ j, D.C.G.FormRedTo (B.et j) (ωb j)) ∧
      LinearIndependent D.kq ωb ∧ Submodule.span D.kq (Set.range ωb) = OrbitNewForms D.q D.C.l D.cZq

theorem reducedFormsExpansionExists_of_expansions (hDeg : DegreeOnePlaceReducesToDegreeOne) (hKB : KeyFormsIntegralOnResidueDisc) (hSer : DiscExpansionEqAdicExpansion)
    (hU : AdicExpansionCoeffUnique) (hFo : FormExpansionEqCoeffExpansion) (hBa : ReducedFormsAreBasis) : ReducedFormsExpansionExists := by
  intro K F _ _ _ _ D B c bred Qred hHb hDisc hL
  have hH : ChartOverFormsHypotheses D B := hHb.1
  have hOK : D.C.IsAdmissibleFrame₂ := hH.1.1
  have hCR : V.ClosedRk1 D.C.E ((PadicComplexInt D.q).comap D.C.io) := hOK.2.1
  have hND : D.C.G.NoDefect := hOK.2.2.2.2.2.2.2.2.2.1
  have : IsAlgClosed D.C.E := hCR.1
  have : CharZero D.C.E := hCR.2.1
  have : IsAlgClosed (IsLocalRing.ResidueField ((PadicComplexInt D.q).comap D.C.io)) := hCR.2.2.2.1
  refine ⟨fun i => ?_, hBa K F D B hHb⟩
  have hx := hL.1.1 i
  have hd := hDisc.2.1 i
  have hW := hDeg D.C.E _ D.C.FZ D.C.Fb D.C.G hCR hND (c.chartPlaces₂ i) (bred i) hx.1 hd.1
  obtain ⟨ex, hex, -⟩ := PadicSections.K.rankOne_residueDisc D.C.E ((PadicComplexInt D.q).comap D.C.io) D.C.FZ
    D.C.Fb hCR inferInstance D.C.G hND (bred i) hW (c.localParameter₂ i) hd.2.1 hd.2.2
  obtain ⟨b, hb⟩ := hKB K F D B hH (bred i) (c.localParameter₂ i) ex hex
  refine ⟨ex, hex, fun j => ⟨b j, hb j, fun n => ?_⟩⟩
  have h1 := hSer D.C.E _ D.C.FZ D.C.Fb D.C.G hCR hND (bred i) hW (c.localParameter₂ i) ex hex (c.chartPlaces₂ i)
    hx.1 hd.1 hx.2.1 (b j)
  have h2 := hFo D.C.E D.C.FZ D.C.G.fun_F (c.chartPlaces₂ i) (c.localParameter₂ i) hx.2.1 (B.et j) (b j)
    (c.cexp i j) (hx.2.2 j) (hb j)
  exact congrFun (hU D.C.E D.C.FZ D.C.G.fun_F (c.chartPlaces₂ i) (c.localParameter₂ i) hx.2.1 _ _ _ h1 h2) n

end Y
end PadicSections
