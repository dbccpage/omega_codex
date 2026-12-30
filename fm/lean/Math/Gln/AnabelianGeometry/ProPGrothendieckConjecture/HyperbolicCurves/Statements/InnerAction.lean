import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
def ActsByInnerAutomorphism (P : Set ℕ) {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (C : Set (ValuationSubring L)) (s : Ω ≃ₐ[L] Ω) : Prop :=
  ∃ t ∈ Ge L, ∀ u ∈ Ge L, t * s * u * (t * s)⁻¹ * u⁻¹ ∈ (NuS L C P).map (Ge L).subtype
def FT : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C (s : Ω ≃ₐ[L] Ω),
  p ≠ 2 → P = {p} ∨ P = Set.univ → IsGaloisOverSubPadic p K → Cv L C → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) → ActsByInnerAutomorphism P L C s →
    (∀ (t : Ω) D (r : Ω ≃ₐ[IntermediateField.adjoin K {t}] Ω), IsThreePointSet (K := K) t D → (∀ x, IsAlgebraic K x → r x = s x) → ActsByInnerAutomorphism P _ D r) ∧ (P = Set.univ → ∀ x, IsAlgebraic ℤ x → s x = x)
def MT' : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C (s : Ω ≃ₐ[L] Ω),
  p = q → IsGaloisOverSubPadic p K → Cv L C → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) → ActsByInnerAutomorphism Set.univ L C s → s ∈ Ge L
end ProPGrothendieck.HyperbolicCurves
