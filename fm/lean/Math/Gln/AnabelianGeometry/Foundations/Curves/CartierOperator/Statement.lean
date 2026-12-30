import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def HasDerivationPBasis {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (p : ℕ) {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) : Prop :=
  (∀ f : C.F, Δ.dr f = 0 ↔ ∃ e : C.F, f = e ^ p) ∧
  (∀ τ : C.F, Δ.dr τ ≠ 0 → ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * τ ^ (i : ℕ)) ∧
  (∀ (V : C.CurvePlace₂) (τ : C.F) (j : ℤ) (f : C.F), B.IsUnif V τ →
    C.cf V τ (j + 1) (Δ.dr f / Δ.dr τ) = -(j : Ω) * C.cf V τ j f) ∧
  ∀ L : IntermediateField K Ω, Δ.K₀ ∈ RationallySpannedDivisors C L ∧ ∀ f ∈ C.FunctionSubfieldOver L, Δ.dr f ∈ C.FunctionSubfieldOver L

def CartierAlgebraicClauses : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, HasDerivationPBasis p Δ →
  (∀ h : C.F, Δ.CartierOperator p h ^ p = -((⇑Δ.dr)^[p - 1] h)) ∧
  ((∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h') ∧
    (∀ f h : C.F, Δ.CartierOperator p (f ^ p * h) = f * Δ.CartierOperator p h) ∧ Function.Surjective (Δ.CartierOperator p)) ∧
  (∀ h : C.F, Δ.CartierOperator p h = 0 ↔ ∃ f, h = Δ.dr f) ∧
  (∀ h : C.F, Δ.CartierOperator p h = h ↔ ∃ f ≠ 0, h = Δ.dl f)

def CartierPoleClauses : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, HasDerivationPBasis p Δ →
  (∀ (D : C.Dv) (h : C.F), h ∈ Δ.FormsWithBoundedPoles (p • D) → Δ.CartierOperator p h ∈ Δ.FormsWithBoundedPoles D) ∧
  (∀ (D E : C.Dv) (h : C.F), h ∈ Δ.FormsWithBoundedPoles (p • D + E) → 0 ≤ E → (∀ V, E V ≤ 1) →
    Δ.CartierOperator p h ∈ Δ.FormsWithBoundedPoles (D + E))

def CartierResidueClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, HasDerivationPBasis p Δ →
  ∀ (V : C.CurvePlace₂) (h : C.F), Δ.rs V (Δ.CartierOperator p h) ^ p = Δ.rs V h ∧
    ∀ τ : C.F, B.IsUnif V τ → Δ.rs V h = C.cf V τ 1 (h / Δ.dr τ)

theorem cartierOperatorStatement_of_clauses (h14 : CartierAlgebraicClauses) (h56 : CartierPoleClauses) (h7 : CartierResidueClause)
    (hDe2 : DerivationStatementTwo) : CartierOperatorStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ
  have hD : HasDerivationPBasis p Δ := hDe2 p K k Ω hp hU C hC Δ
  obtain ⟨a1, a2, a3, a4⟩ := h14 p K k Ω hp hU C hC Δ hD
  obtain ⟨b5, b6⟩ := h56 p K k Ω hp hU C hC Δ hD
  exact ⟨a1, a2, a3, a4, b5, b6, h7 p K k Ω hp hU C hC Δ hD⟩

end PadicSections.G.Mv
