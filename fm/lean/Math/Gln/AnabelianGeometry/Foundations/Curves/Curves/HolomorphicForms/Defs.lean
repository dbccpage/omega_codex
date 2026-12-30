import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.KummerData
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.Defs
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.CurveData

open Matrix

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

variable {q : ℕ} [Fact q.Prime] {E : Type} [Field E] {io : E →+* ℂ_[q]} {FZ Fb : Type} [Field FZ]
  [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]

def IsSemilinearFormAction (s : ConstantPreservingAut₃ E FZ) (P : KaehlerDifferential E FZ →+ KaehlerDifferential E FZ) :
    Prop :=
  (∀ f : FZ, P (KaehlerDifferential.D E FZ f) = KaehlerDifferential.D E FZ (s.σ f)) ∧
    ∀ (f : FZ) (ω : KaehlerDifferential E FZ), P (f • ω) = s.σ f • P ω

def FormInIsotypicPart (ta : ConstantPreservingAut₃ E FZ) (l : ℕ) (JJ : Finset (ZMod l)) (ζ : E)
    (ω : KaehlerDifferential E FZ) : Prop :=
  ∃ c : ZMod l → KaehlerDifferential E FZ, ω = ∑ j ∈ JJ, c j ∧
    ∀ j ∈ JJ, ∀ P, IsSemilinearFormAction ta P → P (c j) = algebraMap E FZ (ζ ^ j.val) • c j

variable (io) in
structure FormsClassesData (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (h : ℕ) where
  et : Fin h → KaehlerDifferential E FZ
  r : ℕ
  ea : Fin h → Fin r → FZ
  eb : Fin h → Fin r → FZ
  Pe : Matrix (Fin h) (Fin h) ℂ_[q]
  tl : (Fin h → ℤ_[q]) → ℕ → HDiv E FZ

variable {G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb} {h : ℕ}

def FormsClassesData.Basis (B : FormsClassesData io G h) (ta : ConstantPreservingAut₃ E FZ) (l : ℕ) (JJ : Finset (ZMod l)) (ζ : E) :
    Prop :=
  (∀ j, B.et j = ∑ k, B.ea j k • KaehlerDifferential.D E FZ (B.eb j k)) ∧
  (∀ j, G.IsIntForm (B.et j) ∧ PadicSections.O.FormIn (k := E) 0 (B.et j) ∧ FormInIsotypicPart ta l JJ ζ (B.et j)) ∧
  ∀ ω : KaehlerDifferential E FZ, G.IsIntForm ω → PadicSections.O.FormIn (k := E) 0 ω →
    FormInIsotypicPart ta l JJ ζ ω →
    ∃! c : Fin h → (PadicComplexInt q).comap io, ω = ∑ j, algebraMap E FZ (c j : E) • B.et j

def FormsClassesData.FormsMatrixIntegralInvertible (B : FormsClassesData io G h) : Prop :=
  (∀ i j, ‖B.Pe i j‖ ≤ 1) ∧ ‖B.Pe.det‖ = 1

def FormsClassesData.Cls (B : FormsClassesData io G h) : Prop :=
  ∀ (e : Fin h → ℤ_[q]) (m : ℕ), B.tl e m ∈ DegreeZeroDivisors E FZ ∧ ((q : ℤ) ^ m) • B.tl e m ∈ Prin E FZ ∧
    (q : ℤ) • B.tl e (m + 1) - B.tl e m ∈ Prin E FZ ∧
    (∀ e', B.tl (e + e') m - B.tl e m - B.tl e' m ∈ Prin E FZ) ∧
    ∀ e', (∀ j, ∃ c : ℤ_[q], e j - e' j = (q : ℤ_[q]) ^ m * c) → B.tl e m - B.tl e' m ∈ Prin E FZ

def FormsClassesData.KeyAt (B : FormsClassesData io G h) (e : Fin h → ℤ_[q]) (m : ℕ) (c : Fin h → ℂ_[q]) : Prop :=
  OmGen_KeyAt G B.et (B.tl e m) m c

def FormsClassesData.Key (B : FormsClassesData io G h) : Prop :=
  ∀ (e : Fin h → ℤ_[q]) (m : ℕ), B.KeyAt e m (B.Pe *ᵥ PadicSections.Y.PadicIntVectorToPadicComplex e)

def FormsClassesData.GaussUnitsWithDivisibleDivisor (B : FormsClassesData io G h) (x0 : HPlace E FZ) : Prop :=
  ∀ (e : Fin h → ℤ_[q]) (m : ℕ)
    (WW : Finset (HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb)),
    ∃ (D : HDiv E FZ) (f : FZ), f ≠ 0 ∧ IsDivOf E FZ f (((q : ℤ) ^ m) • D) ∧
      D - B.tl e m ∈ Prin E FZ ∧ f ∈ G.A ∧ f⁻¹ ∈ G.A ∧
      (∀ P ∈ D.support, ∀ W ∈ WW, ¬ G.RedAt P W) ∧ x0.1.valuation (f - 1) < 1

def FormsClassesData.ClsRed (B : FormsClassesData io G h) : Prop :=
  ∀ (e : Fin h → ℤ_[q]) (m : ℕ) (D : HDiv E FZ) (f : FZ), f ≠ 0 →
    IsDivOf E FZ f (((q : ℤ) ^ m) • D) → D - B.tl e m ∈ Prin E FZ → f ∈ G.A → f⁻¹ ∈ G.A →
    (∃ g ∈ G.A, ∃ a : IsLocalRing.ResidueField ((PadicComplexInt q).comap io), a ≠ 0 ∧
      G.red f = algebraMap _ Fb a * G.red g ^ (q ^ m)) →
    ∀ j, ∃ c : ℤ_[q], e j = (q : ℤ_[q]) ^ m * c

def FormsClassesData.MatrixEquivariant (B : FormsClassesData io G h) (s : ConstantPreservingAut₃ E FZ) (σE : E ≃+* E) : Prop :=
  (∀ c : E, s.σ (algebraMap E FZ c) = algebraMap E FZ (σE c)) →
  (∀ c : E, ‖io (σE c)‖ = ‖io c‖) → (∀ f : FZ, f ∈ G.A ↔ s.σ f ∈ G.A) →
  (∀ j k, s.σ (B.ea j k) = B.ea j k ∧ s.σ (B.eb j k) = B.eb j k) →
  ∀ σC : ℂ_[q] ≃+* ℂ_[q], (∀ x, ‖σC x‖ = ‖x‖) → (∀ c : E, σC (io c) = io (σE c)) →
    ∃ A : Matrix (Fin h) (Fin h) ℤ_[q], IsUnit A ∧ B.Pe.map σC = B.Pe * A.map PadicSections.B.PadicIntToPadicComplex₇ ∧
      ∀ (e : Fin h → ℤ_[q]) (m : ℕ) (D : HDiv E FZ) (f : FZ), f ≠ 0 →
        IsDivOf E FZ f (((q : ℤ) ^ m) • D) →
        D - (HDiv.push s (B.tl e m) - B.tl (A *ᵥ e) m) ∈ Prin E FZ → f ∈ G.A → f⁻¹ ∈ G.A →
        ∃ g ∈ G.A, ∃ a : IsLocalRing.ResidueField ((PadicComplexInt q).comap io), a ≠ 0 ∧
          G.red f = algebraMap _ Fb a * G.red g ^ (q ^ m)

def FormsClassesData.DeckActsOnClasses (B : FormsClassesData io G h) (ta : ConstantPreservingAut₃ E FZ) : Prop :=
  ∃ T : Matrix (Fin h) (Fin h) ℤ_[q], (∀ (e : Fin h → ℤ_[q]) (m : ℕ),
    HDiv.push ta (B.tl e m) - B.tl (T *ᵥ e) m ∈ Prin E FZ) ∧
    ∃ M : Matrix (Fin h) (Fin h) E, (∀ P, IsSemilinearFormAction ta P → ∀ j,
      P (B.et j) = ∑ k, algebraMap E FZ (M j k) • B.et k) ∧
      M.transpose.map io * B.Pe = B.Pe * T.map PadicSections.B.PadicIntToPadicComplex₇

def FormsClassesData.MatrixEntriesInCyclotomicExtClosure (B : FormsClassesData io G h) : Prop :=
  ∃ S : Finset E, ∀ (i j : Fin h) (ε : ℝ), 0 < ε → ∃ x ∈ Subfield.closure
      (io '' (Subfield.closure (S : Set E) : Set E) ∪ {z : ℂ_[q] | ∃ n : ℕ, Nat.Coprime n q ∧ 0 < n ∧ z ^ n = 1}),
    ‖x - B.Pe i j‖ < ε

def FormsClassesData.TorsionFunctionsFixed {q : ℕ} [Fact q.Prime] (C : PadicSections.Y.WildCurveFrame q) (B : FormsClassesData C.io C.G C.h) : Prop :=
  ∀ (e : Fin C.h → ℤ_[q]) (m : ℕ)
    (WW : Finset (HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) C.Fb)),
    ∃ (D : HDiv C.E C.FZ) (f : C.FZ), f ≠ 0 ∧ IsDivOf C.E C.FZ f (((q : ℤ) ^ m) • D) ∧
      D - B.tl e m ∈ Prin C.E C.FZ ∧ f ∈ C.G.A ∧ f⁻¹ ∈ C.G.A ∧
      (∀ P ∈ D.support, ∀ W ∈ WW, ¬ C.G.RedAt P W) ∧ (C.xs 0).1.valuation (f - 1) < 1 ∧
      ∀ γ : C.Γ, C.IsIsom γ →
        (∀ c : C.E, ‖C.io c‖ ≤ 1 → ‖C.io (C.sE γ c) - C.io c‖ < 1) →
        HDiv.push (C.act γ) (B.tl e m) - B.tl e m ∈ Prin C.E C.FZ →
        HDiv.push (C.act γ) D = D ∧ (C.act γ).σ f = f

def FormsFrameHypotheses {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F) :
    Prop :=
  D.C.IsAdmissibleFrame₂ ∧ D.C.HasDiscParameters ∧ PadicSections.Y.L0_Deck D ∧ PadicSections.Y.L0_Ord D

def ExistsFormsClassesData : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D →
    ∃ B : FormsClassesData D.C.io D.C.G D.C.h, B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl ∧ B.FormsMatrixIntegralInvertible ∧ B.MatrixEntriesInCyclotomicExtClosure ∧
      B.Cls ∧ B.ClsRed ∧ B.Key ∧ B.TorsionFunctionsFixed D.C ∧
      (∀ γ : D.C.Γ, D.C.IsIsom γ → B.MatrixEquivariant (D.C.act γ) (D.C.sE γ)) ∧ B.DeckActsOnClasses D.C.ta

end K
end PadicSections
