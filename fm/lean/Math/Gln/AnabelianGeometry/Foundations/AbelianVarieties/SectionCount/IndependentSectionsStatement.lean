import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.Cardinality

noncomputable section

open Classical

namespace PadicSections.G.IndependentSectionsStatement

open PadicSections.G.ThetaVarieties PadicSections.G.Statements₅

def ExistsIndependentSections : Prop := ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∃ (q : ℕ) (X : T.M) (φ0 : T.M → Ω) (φ : Fin h → T.M → Ω), 2 ≤ q ∧
    φ0 ∈ T.Sec (k0 K k Ω) q 0 ∧ (∀ i, φ i ∈ T.Sec (k0 K k Ω) q 0) ∧ φ0 X ≠ 0 ∧
    AlgebraicIndependent (k0 K k Ω) (fun i => φ i X / φ0 X)

def PLowOf : Prop := S0a → ExistsIndependentSections → SectionCountLowerBound

def PIndOf : Prop := ThetaFunctionFourthStatement → S0b → ExistsIndependentSections

theorem Cn_of_clauses (hDv : Dv) (hS0a : S0a) (hS0b : S0b) (hPs : ThetaFunctionFourthStatement) (hS3 : S3)
    (hI : PIndOf) (hL : PLowOf) : ThetaFunctionFifthStatement :=
  glue (PadicSections.G.ThetaCardinalityCount.card_of hDv hS3) (PadicSections.G.ThetaCardinalityPowerBound.pow_of hDv) (PadicSections.G.ThetaCardinalityPowerBound.pos_of hDv)
    PadicSections.G.Squeeze₂.up (hL hS0a (hI hPs hS0b)) PadicSections.G.Squeeze₂.sq

end PadicSections.G.IndependentSectionsStatement
