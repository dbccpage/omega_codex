import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

def IsGaussReduction (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) : Prop :=
  ∀ (n : ℕ) (b : Fin n → C.F) (c : Fin n → Ω), (∀ i, b i ∈ C.F₀) → LinearIndependent K b →
    ((∑ i, algebraMap Ω C.F (c i) * b i ∈ u) ↔ ∀ i, c i ∈ s.w) ∧
    ∀ (h : ∑ i, algebraMap Ω C.F (c i) * b i ∈ u) (hc : ∀ i, c i ∈ s.w),
      rd ⟨_, h⟩ = ∑ i, algebraMap Ω C.F (s.ρ ⟨c i, hc i⟩) * b i

def IsGaussReductionRing (L0 : IntermediateField K Ω) (s : Sp Ω) (u : ValuationSubring C.F)
    (rd : u →+* C.F) : Prop :=
  u.comap (algebraMap Ω C.F) = s.w ∧ IsLocalHom rd ∧
    (∀ (a : Ω) (h : a ∈ s.w), ∃ h' : algebraMap Ω C.F a ∈ u,
      rd ⟨_, h'⟩ = algebraMap Ω C.F (s.ρ ⟨a, h⟩)) ∧
    (∀ f ∈ C.FunctionSubfieldOver L0, ∃ h : f ∈ u, rd ⟨f, h⟩ = f) ∧
    (∀ f : C.F, ∃ a : Ω, u.valuation f = u.valuation (algebraMap Ω C.F a)) ∧
    C.IsGaussReduction s u rd

def HasReducedBases (u : ValuationSubring C.F) (rd : u →+* C.F) : Prop :=
  ∀ U : Submodule Ω C.F, FiniteDimensional Ω U → ∃ (n : ℕ) (b : Fin n → u),
    Submodule.span Ω (Set.range fun i => (b i : C.F)) = U ∧
      LinearIndependent Ω (fun i => (b i : C.F)) ∧ LinearIndependent Ω (fun i => rd (b i))

def IsPlaceReductionMap (L0 : IntermediateField K Ω) (s : Sp Ω) (u : ValuationSubring C.F)
    (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂) : Prop :=
  (∀ (x : C.CurvePlace₂), ∀ f ∈ C.FunctionSubfieldOver L0, f ∈ (rp x).1 → f ∈ x.1 ∧ C.vl x f ∈ s.w) ∧
    (∀ (f : u) (Df Drf : C.Dv), rd f ≠ 0 → B.IsDivOf Ω C.F (f : C.F) Df →
      B.IsDivOf Ω C.F (rd f) Drf → Drf = Finsupp.mapDomain rp Df) ∧
    (∀ (f : u) (y : C.CurvePlace₂), (∀ x, rp x = y → (f : C.F) ∈ x.1) →
      rd f ∈ y.1 ∧ ∀ x, rp x = y → s.SpecializesTo₂ (C.vl x f) (C.vl y (rd f)))

end Cv

def ExistsGaussReductionRing : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) →
    ∃ (u : ValuationSubring C.F) (rd : u →+* C.F), C.IsGaussReductionRing (k0 K k Ω) s u rd

def GaussReductionReducedBases : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∀ (u : ValuationSubring C.F) (rd : u →+* C.F),
    C.IsGaussReductionRing (k0 K k Ω) s u rd → C.HasReducedBases u rd

def GaussReductionOfPlaces : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∀ (u : ValuationSubring C.F) (rd : u →+* C.F),
    C.IsGaussReductionRing (k0 K k Ω) s u rd → ∃ rp : C.CurvePlace₂ → C.CurvePlace₂, C.IsPlaceReductionMap (k0 K k Ω) s u rd rp

theorem JR_of_gaussReduction (hg : ExistsGaussReductionRing) (hl : GaussReductionReducedBases) (hp : GaussReductionOfPlaces) : CurveWithFormFifthStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp' hU C hC s hs
  obtain ⟨u, rd, hR⟩ := hg p K k Ω hp' hU C hC s hs
  obtain ⟨rp, h6, h7, h8⟩ := hp p K k Ω hp' hU C hC s hs u rd hR
  have h9 := hl p K k Ω hp' hU C hC s hs u rd hR
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hR
  exact ⟨u, rd, rp, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end PadicSections.G.ThetaVarieties
