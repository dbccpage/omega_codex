import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CartierImageRank {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (p e : ℕ)
    (D : C.Dv) : ℕ :=
  Module.finrank Ω (Submodule.span Ω ((Δ.CartierOperator p)^[e] '' (Δ.FormsWithBoundedPoles (p ^ e • D) : Set C.F)))

def ReductionClassCongruentPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (a τ : T.M) (D D' : C.Dv) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → T.red s a - τ ∈ T.Λ → HasThetaPullbackDatum C T π a D → HasThetaPullbackDatum C T π τ D' →
    Finsupp.mapDomain rp D - D' ∈ B.Prin Ω C.F

def CartierRankClassInvariant : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (e : ℕ) (D D' : C.Dv), D - D' ∈ B.Prin Ω C.F → CartierImageRank Δ p e D = CartierImageRank Δ p e D'

def CartierRankGenericReduction : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a → HasThetaPullbackDatum C T π a D → ∀ e : ℕ,
    ∃ (n : ℕ) (f : T.M → Ω), f ∈ T.Sec (k0 K k Ω) n 0 ∧ 2 ≤ n ∧ f ≠ 0 ∧
      ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
        s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → f (T.red s a) ≠ 0 →
        CartierImageRank Δ p e (Finsupp.mapDomain rp D) = CartierImageRank Δ p e D

end PadicSections.G.Mv
