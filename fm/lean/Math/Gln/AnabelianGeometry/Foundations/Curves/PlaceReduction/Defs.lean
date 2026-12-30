import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Statement02

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

def IsReductionOfPlace (L0 : IntermediateField K Ω) (s : Sp Ω) (x y : C.CurvePlace₂) : Prop :=
  ∀ f ∈ C.FunctionSubfieldOver L0, f ∈ y.1 → f ∈ x.1 ∧ s.SpecializesTo₂ (C.vl x f) (C.vl y f)

end Cv

def EveryPlaceHasReduction : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∀ x : C.CurvePlace₂, ∃ y : C.CurvePlace₂, C.IsReductionOfPlace (k0 K k Ω) s x y

def GaussUnitDivisorReduces : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∀ (u : ValuationSubring C.F) (rd : u →+* C.F),
    C.IsGaussReductionRing (k0 K k Ω) s u rd → ∀ rp : C.CurvePlace₂ → C.CurvePlace₂,
    (∀ x, C.IsReductionOfPlace (k0 K k Ω) s x (rp x)) →
    ∀ (f : u) (Df Drf : C.Dv), rd f ≠ 0 → B.IsDivOf Ω C.F (f : C.F) Df →
      B.IsDivOf Ω C.F (rd f) Drf → Drf = Finsupp.mapDomain rp Df

def PlaceReductionFibreCondition : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∀ (u : ValuationSubring C.F) (rd : u →+* C.F),
    C.IsGaussReductionRing (k0 K k Ω) s u rd → ∀ rp : C.CurvePlace₂ → C.CurvePlace₂,
    (∀ x, C.IsReductionOfPlace (k0 K k Ω) s x (rp x)) →
    ∀ (f : u) (y : C.CurvePlace₂), (∀ x, rp x = y → (f : C.F) ∈ x.1) →
      rd f ∈ y.1 ∧ ∀ x, rp x = y → s.SpecializesTo₂ (C.vl x f) (C.vl y (rd f))

theorem gaussReductionOfPlaces_of_everyPlaceHasReduction (h1 : EveryPlaceHasReduction) (h2 : GaussUnitDivisorReduces) (h3 : PlaceReductionFibreCondition) :
    GaussReductionOfPlaces := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC s hs u rd hR
  choose rp hrp using h1 p K k Ω hp hU C hC s hs
  refine ⟨rp, fun x f hf hfy => ?_, h2 p K k Ω hp hU C hC s hs u rd hR rp hrp,
    h3 p K k Ω hp hU C hC s hs u rd hR rp hrp⟩
  obtain ⟨hx, hv, -⟩ := hrp x f hf hfy
  exact ⟨hx, hv⟩

end PadicSections.G.ThetaVarieties
