import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ThetaDivisorFamilyExists : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ a : T.M, ∃ (D : C.Dv) (e : T.M → C.F), Kv C T π a D e

def ThetaDivisorRationalReplacement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (a : T.M) (D : C.Dv) (e : T.M → C.F), Kv C T π a D e →
  ∃ D' ∈ RationallySpannedDivisors C (k0 K k Ω ⊔ T.fl a), ∃ e' : T.M → C.F, Kv C T π a D' e' ∧
    ∀ b : T.M, T.IsFixedOverSubfield (k0 K k Ω) b → ∃ c : Ω, c ≠ 0 ∧ c • e' b ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl a)

theorem thetaDivisor_exists_of_family_of_replacement (hV : ThetaDivisorFamilyExists) (hR : ThetaDivisorRationalReplacement) : Kta := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ a
  obtain ⟨D, e, he⟩ := hV p K k Ω hp hU C hC h T hT π hπ a
  obtain ⟨D', hD', e', he', hr⟩ := hR p K k Ω hp hU C hC h T hT π hπ a D e he
  exact ⟨D', hD', e', he', hr⟩

end PadicSections.G.Mv
