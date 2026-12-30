import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.SubPadicGalois

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
def IsThreePointSet {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (t : Ω) (C : Set (ValuationSubring (IntermediateField.adjoin K {t}))) : Prop :=
  Transcendental K t ∧ ∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap _ Ω) ∉ C ↔ V.valuation (t * (1 - t)) = 1)
def HyperbolicInfiniteImageOfTripod : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] C (t : Ω) D,
  p ≠ 2 → P = {p} ∨ P = Set.univ → IsGaloisOverSubPadic p K → L.FG → Algebra.trdeg K L = 1 → C.Finite → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) → IsThreePointSet (K := K) t D → HasInfiniteOuterImage₂ P _ D → HasInfiniteOuterImage₂ P L C
def N2 : Prop := AV' fun _ P _ _ _ _ m g => P = Set.univ → m → g
end ProPGrothendieck.HyperbolicCurves
