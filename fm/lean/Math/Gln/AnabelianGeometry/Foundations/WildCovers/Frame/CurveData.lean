import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.Defs
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.DiscParameters
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.CurveDataLemmas

open Filter

noncomputable section

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.O

structure L0Data (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] where
  q : ℕ
  [hq : Fact q.Prime]
  C : WildCurveFrame q
  FXq : Type
  [fXq : Field FXq]
  [aXq : Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) FXq]
  [algebraReducedFields : Algebra FXq C.Fb]
  [isScalarTowerReducedFields : IsScalarTower (IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) FXq C.Fb]
  cZq : CycCov (k := IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) (F := FXq) C.l C.Fb
  σq : ConstantPreservingAut₃ (IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) C.Fb
  ζq : IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)
  p : ℕ
  [hp : Fact p.Prime]
  jp : C.E →+* ℂ_[p]
  FZp : Type
  [fZp : Field FZp]
  [aZp : Algebra (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) FZp]
  GZp : V.GoodRed C.E ((PadicComplexInt p).comap jp) C.FZ FZp
  ReducedPlace₂ : HPlace (IsLocalRing.ResidueField ((PadicComplexInt p).comap jp)) FZp
  tp : C.FZ
  auxSequence : ℕ → C.E
  padicAuxElement : ℂ_[p]

attribute [instance] L0Data.hq L0Data.fXq L0Data.aXq L0Data.algebraReducedFields L0Data.isScalarTowerReducedFields L0Data.hp
  L0Data.fZp L0Data.aZp

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

abbrev L0Data.kq (D : L0Data K F) : Type :=
  IsLocalRing.ResidueField ((PadicComplexInt D.q).comap D.C.io)

def L0_Deck (D : L0Data K F) : Prop :=
  (∀ c : D.kq, D.σq.σ (algebraMap D.kq D.C.Fb c) = algebraMap D.kq D.C.Fb c) ∧
    (∀ a : D.FXq, D.σq.σ (algebraMap D.FXq D.C.Fb a) = algebraMap D.FXq D.C.Fb a) ∧
    IsPrimitiveRoot D.ζq D.C.l ∧
    (∃ hζ : D.C.ζl ∈ (PadicComplexInt D.q).comap D.C.io,
      IsLocalRing.residue _ ⟨D.C.ζl, hζ⟩ = D.ζq) ∧ D.σq.σ D.cZq.y = algebraMap D.kq D.C.Fb D.ζq * D.cZq.y ∧
    (∀ f : D.C.FZ, f ∈ D.C.G.A → D.C.G.red (D.C.ta.σ f) = D.σq.σ (D.C.G.red f)) ∧
    IsFunField D.kq D.FXq ∧ IsGenus D.kq D.FXq (D.C.gX : ℤ) ∧ IsNonHyperelliptic D.kq D.FXq

def L0_Ord (D : L0Data K F) : Prop :=
  (∀ ω ∈ OrbitNewForms D.q D.C.l D.cZq, FormIn 0 ω) ∧
    Module.finrank D.kq (OrbitNewForms D.q D.C.l D.cZq) = D.C.h ∧
    (∃ Ca : KaehlerDifferential D.kq D.C.Fb →+ KaehlerDifferential D.kq D.C.Fb, IsCartier D.q Ca) ∧
    (∀ Ca : KaehlerDifferential D.kq D.C.Fb →+ KaehlerDifferential D.kq D.C.Fb, IsCartier D.q Ca →
      (∀ ω ∈ OrbitNewForms D.q D.C.l D.cZq, Ca ω ∈ OrbitNewForms D.q D.C.l D.cZq) ∧
      ∀ ω ∈ OrbitNewForms D.q D.C.l D.cZq, Ca ω = 0 → ω = 0) ∧
    (∀ W : HPlace D.kq D.C.Fb, ∃ ω ∈ OrbitNewForms D.q D.C.l D.cZq, ¬ FormIn (-(Finsupp.single W 1)) ω) ∧
    IntermediateField.adjoin D.kq {a : D.C.Fb | ∃ ω ∈ OrbitNewForms D.q D.C.l D.cZq,
      ∃ ω' ∈ OrbitNewForms D.q D.C.l D.cZq, ω' ≠ 0 ∧ ω = a • ω'} = ⊤ ∧
    (∀ κ : ℕ, 1 ≤ κ → κ ≤ 3 → ∀ β : ConstantPreservingAut₃ D.kq D.C.Fb,
      (∀ c : D.kq, β.σ (algebraMap D.kq D.C.Fb c) = algebraMap D.kq D.C.Fb (c ^ (D.q ^ κ))) →
      ¬ ∀ x : D.C.Fb, β.σ (D.σq.σ x) = D.σq.σ (β.σ x)) ∧
    IsNonHyperelliptic D.kq D.C.Fb

def FrameConditionsAtP (D : L0Data K F) : Prop :=
  5 ≤ D.p ∧ D.p ≠ D.q ∧ ((D.p : ZMod D.q) = -1) ∧ D.GZp.NoDefect ∧
    (∃ S : Finset D.C.E, ∀ γ : D.C.Γ, (∀ c ∈ S, D.C.sE γ c = c) →
      (∀ c : D.C.E, ‖D.jp (D.C.sE γ c)‖ = ‖D.jp c‖) →
      ∀ f : D.C.FZ, f ∈ D.GZp.A ↔ (D.C.act γ).σ f ∈ D.GZp.A) ∧
    IntermediateField.adjoin (IsLocalRing.ResidueField ((PadicComplexInt D.p).comap D.jp))
      (D.GZp.red '' {f | f ∈ D.GZp.A ∧ f ∈ D.C.Fix}) = ⊤ ∧
    D.tp ∈ D.C.Fix ∧ D.tp ∈ D.GZp.discRing2 D.ReducedPlace₂ ∧ IsUnif D.ReducedPlace₂ (D.GZp.red D.tp) ∧
    (∀ i, D.GZp.RedAt (D.C.xs i) D.ReducedPlace₂ ∧ V.IsFunctionValueAtPlace (D.C.xs i) D.tp (D.auxSequence i)) ∧
    Tendsto (fun i => D.jp (D.auxSequence i)) atTop (nhds D.padicAuxElement) ∧
    ∀ c : D.C.E, D.jp c = D.padicAuxElement → D.GZp.RedAt D.C.zst D.ReducedPlace₂ ∧ V.IsFunctionValueAtPlace D.C.zst D.tp c

def L0Good (D : L0Data K F) : Prop :=
  D.C.IsAdmissibleFrame₂ ∧ D.C.HasDiscParameters ∧ DenseRange D.C.io ∧ L0_Deck D ∧ L0_Ord D ∧ FrameConditionsAtP D

def BaseCaseTheorem : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F], IsFunField K F →
    GenusGeTwo K F → {V : HPlace K F | V.deg = 1}.Infinite → ∃ D : L0Data K F, L0Good D

end Y
end PadicSections

end
