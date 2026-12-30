import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.PowerSubfields
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.FamilyStatements

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.RationalPointsOfForm PadicSections.G.FrobeniusPowerFamilies

def IsFractionalCanonicalDivisor {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (c : C.Dv) : Prop :=
  ∃ Δ : CoordinateDerivation₂ C, ((2 * (C.g : ℤ) - 2) • c - (C.g : ℤ) • Δ.K₀) ∈ B.Prin Ω C.F

def ExistsEffectiveDivisorFamily : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
  ∀ F : ℕ → Subfield C.F, (∀ i, F (i + 1) ≤ F i) → (∀ i, IsFormOver₂ C (Lpw p i L) (F i)) →
    ∃ (c : C.Dv) (𝓔 : Set C.Dv), (∀ V ∈ c.support, C.IsRationalPointOver (k0 k k Ω) V) ∧ c.deg = (C.g : ℤ) ∧ IsFractionalCanonicalDivisor C c ∧
      𝓔.Infinite ∧ ∀ E ∈ 𝓔, 0 ≤ E ∧ (∀ V, E V ≤ (C.g : ℤ)) ∧ (∀ V ∈ E.support, C.IsRationalPointOver (k0 k k Ω) V) ∧
        E.deg = (C.g : ℤ) ∧ C.ℓ E = 1 ∧ ∃ n : ℕ, ¬ p ∣ n ∧ (n : ℤ) • (E - c) ∈ B.Prin Ω C.F

def CanonicalMultipleRationalOnForm : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
  ∀ F : ℕ → Subfield C.F, (∀ i, F (i + 1) ≤ F i) → (∀ i, IsFormOver₂ C (Lpw p i L) (F i)) →
    ∀ c : C.Dv, (∀ V ∈ c.support, C.IsRationalPointOver (k0 k k Ω) V) → c.deg = (C.g : ℤ) → IsFractionalCanonicalDivisor C c →
    ∀ (j : ℕ) (v : C.CurvePlace₂), FormDescentAtPlace p C L j (F j) v →
      (Cv.dn (Lpw p j L) C (F j) v).fl ((2 * (C.g : ℤ) - 2) • (c - (C.g : ℤ) • C.pnt v)) ≤
        PowerSubfieldExtension p L j j le_rfl

def PDivisionFieldPowerBound : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L' : IntermediateField K Ω), IsSepClosed L' → L' ≤ k0 K k Ω → (∀ a ∈ k0 K k Ω, ∃ e : ℕ, a ^ p ^ e ∈ L') →
  ∀ X ∈ B.DegreeZeroDivisors Ω C.F, C.fl X ≤ k0 K k Ω → C.fl (p • X) ≤ L' → ∀ a ∈ C.fl X, a ^ p ^ (C.g + 1) ∈ L'

end PadicSections.G.FamilyStatements
