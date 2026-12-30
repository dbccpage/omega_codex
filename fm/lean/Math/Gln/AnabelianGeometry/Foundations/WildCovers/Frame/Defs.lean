import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.CoverAndWildPlace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.LocalDivisorClasses.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

namespace PadicSections
namespace Y

open PadicSections.B

structure WildCurveFrame (q : ℕ) [Fact q.Prime] where
  E : Type
  [fE : Field E]
  io : E →+* ℂ_[q]
  FZ : Type
  [fZ : Field FZ]
  [aZ : Algebra E FZ]
  Fb : Type
  [fFb : Field Fb]
  [aFb : Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
  G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb
  l : ℕ
  gX : ℕ
  h : ℕ
  ResidueIndexSet : Finset (ZMod l)
  ta : ConstantPreservingAut₃ E FZ
  ζl : E
  K' : Subfield E
  Γ : Type
  [gΓ : Group Γ]
  sE : Γ →* RingAut E
  act : Γ → ConstantPreservingAut₃ E FZ
  W0 : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb
  t0 : FZ
  ex0 : G.discRing2 W0 →+* PowerSeries ((PadicComplexInt q).comap io)
  xs : ℕ → HPlace E FZ
  tx : ℕ → E
  tt : ℂ_[q]
  zst : HPlace E FZ

attribute [instance] WildCurveFrame.fE WildCurveFrame.fZ WildCurveFrame.aZ WildCurveFrame.fFb WildCurveFrame.aFb WildCurveFrame.gΓ

def WildCurveFrame.Fix {q : ℕ} [Fact q.Prime] (C : WildCurveFrame q) : Set C.FZ :=
  {f | ∀ γ : C.Γ, (C.act γ).σ f = f}

def WildCurveFrame.IsIsom {q : ℕ} [Fact q.Prime] (C : WildCurveFrame q) (γ : C.Γ) : Prop :=
  ∀ c : C.E, ‖C.io (C.sE γ c)‖ = ‖C.io c‖

def WildCurveFrame.IsAdmissibleFrame₂ {q : ℕ} [Fact q.Prime] (C : WildCurveFrame q) : Prop :=
  (∀ x : C.E, IsAlgebraic ℤ x) ∧ V.ClosedRk1 C.E ((PadicComplexInt q).comap C.io) ∧
  2 * C.gX + 1 < q ∧ 20 ≤ C.gX ∧ Nat.Coprime C.l (2 * q) ∧ 1 < C.l ∧
  (∀ j : ZMod C.l, j ∈ C.ResidueIndexSet ↔ ∃ i : ℕ, j = (q : ZMod C.l) ^ i ∨ j = -(q : ZMod C.l) ^ i) ∧
  IsPrimitiveRoot C.ζl C.l ∧ C.ζl ∈ C.K' ∧
  C.G.NoDefect ∧ C.G.genus = (C.l : ℤ) * ((C.gX : ℤ) - 1) + 1 ∧ C.h = C.ResidueIndexSet.card * (C.gX - 1) ∧
  (∀ c : C.E, C.ta.σ (algebraMap C.E C.FZ c) = algebraMap C.E C.FZ c) ∧
  C.ta.σ ^ C.l = 1 ∧
  (∀ i, 0 < i → i < C.l → ∀ P : HPlace C.E C.FZ, ∃ f ∈ P.1, (C.ta.σ ^ i) f ∉ P.1) ∧
  (∀ f : C.FZ, f ∈ C.G.A ↔ C.ta.σ f ∈ C.G.A) ∧
  (∀ γ : C.Γ, ∀ c ∈ C.K', C.sE γ c = c) ∧
  (∀ τ : RingAut C.E, (∀ c ∈ C.K', τ c = c) → ∃ γ : C.Γ, C.sE γ = τ) ∧
  (∀ f : C.FZ, ∃ S : Finset C.E, ∀ γ : C.Γ, (∀ c ∈ S, C.sE γ c = c) → (C.act γ).σ f = f) ∧
  (∀ τ : RingAut ℂ_[q], (∀ z, ‖τ z‖ = ‖z‖) → (∀ c ∈ C.K', τ (C.io c) = C.io c) →
    ∃ γ : C.Γ, C.IsIsom γ ∧ ∀ c : C.E, C.io (C.sE γ c) = τ (C.io c)) ∧
  (∀ (γ : C.Γ) (c : C.E), (C.act γ).σ (algebraMap C.E C.FZ c) = algebraMap C.E C.FZ (C.sE γ c)) ∧
  (∀ (γ γ' : C.Γ) (f : C.FZ), (C.act (γ * γ')).σ f = (C.act γ).σ ((C.act γ').σ f)) ∧
  (∀ (γ : C.Γ) (f : C.FZ), (C.act γ).σ (C.ta.σ f) = C.ta.σ ((C.act γ).σ f)) ∧
  (∀ γ : C.Γ, C.IsIsom γ → ∀ f : C.FZ, f ∈ C.G.A ↔ (C.act γ).σ f ∈ C.G.A) ∧
  IntermediateField.adjoin C.E C.Fix = ⊤ ∧
  IntermediateField.adjoin (IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io))
    (C.G.red '' {f | f ∈ C.G.A ∧ f ∈ C.Fix}) = ⊤ ∧
  C.G.IsDiscExp2 C.W0 C.t0 C.ex0 ∧ C.t0 ∈ C.Fix ∧
  Function.Injective C.xs ∧ (∀ i, (C.xs i).deg = 1 ∧ C.G.RedAt (C.xs i) C.W0 ∧
    V.IsFunctionValueAtPlace (C.xs i) C.t0 (C.tx i)) ∧
  Filter.Tendsto (fun i => C.io (C.tx i)) Filter.atTop (nhds C.tt) ∧
  (∀ γ : C.Γ, HPlace.push (C.act γ) (C.xs 0) = C.xs 0) ∧ ‖C.io (C.tx 0) - C.tt‖ ≤ ‖(q : ℂ_[q])‖ ∧
  C.zst.deg = 1

structure KummerCoverAtZeroData {q : ℕ} [Fact q.Prime] (C : WildCurveFrame q) where
  FY : Type
  [fY : Field FY]
  [aEY : Algebra C.E FY]
  [aZY : Algebra C.FZ FY]
  [tY : IsScalarTower C.E C.FZ FY]
  m' : ℕ
  y : FY
  f : C.FZ
  δ : ConstantPreservingAut₃ C.E FY
  ζ : C.E
  W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) C.Fb
  t : C.FZ
  ex : C.G.discRing2 W →+* PowerSeries ((PadicComplexInt q).comap C.io)
  z' : HPlace C.E C.FZ
  f0 : C.E
  c : C.E

attribute [instance] KummerCoverAtZeroData.fY KummerCoverAtZeroData.aEY KummerCoverAtZeroData.aZY KummerCoverAtZeroData.tY

def KummerCoverAtZeroData.IsAdmissibleKummerData {q : ℕ} [Fact q.Prime] {C : WildCurveFrame q} (L : KummerCoverAtZeroData C) : Prop :=
  q ≠ 2 ∧ 1 ≤ L.m' ∧ IsFunField C.E L.FY ∧
  Module.finrank C.FZ L.FY = q ^ L.m' ∧
  IntermediateField.adjoin C.FZ ({L.y} : Set L.FY) = ⊤ ∧
  L.y ^ (q ^ L.m') = algebraMap C.FZ L.FY L.f ∧ IsPrimitiveRoot L.ζ (q ^ L.m') ∧
  (∀ c : C.FZ, L.δ.σ (algebraMap C.FZ L.FY c) = algebraMap C.FZ L.FY c) ∧
  L.δ.σ L.y = algebraMap C.E L.FY L.ζ * L.y ∧
  C.G.IsDiscExp2 L.W L.t L.ex ∧ L.z'.deg = 1 ∧ C.G.RedAt L.z' L.W ∧ V.IsFunctionValueAtPlace L.z' L.t 0 ∧
  L.c ≠ 0 ∧
  ∃ (hf : L.f ∈ C.G.discRing2 L.W) (hf' : L.f⁻¹ ∈ C.G.discRing2 L.W),
    ((PowerSeries.coeff 0 (L.ex ⟨L.f, hf⟩) : ((PadicComplexInt q).comap C.io)) : C.E) = L.f0 ∧
    ((PowerSeries.coeff 1 (L.ex ⟨L.f, hf⟩) : ((PadicComplexInt q).comap C.io)) : C.E) = 0 ∧
    ((PowerSeries.coeff 2 (L.ex ⟨L.f, hf⟩) : ((PadicComplexInt q).comap C.io)) : C.E) = L.f0 * L.c / 2 ∧
    L.ex ⟨L.f, hf⟩ * L.ex ⟨L.f⁻¹, hf'⟩ = 1

end Y
end PadicSections
