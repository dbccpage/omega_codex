import Gln.AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedQuotientStatement

namespace ProPGrothendieck
def HomConjectureSinglePrime : Prop := OpenMapsToHyperbolicCurveGroup fun p P => P = {p}
def ProSigmaHomLevels : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  (L M : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (h : L ≤ M) (C : Set (ValuationSubring L)) (D : Set (ValuationSubring M)),
  L.FG → M.FG → Algebra.trdeg K L = 1 → C.Finite → D = {W | W.comap (IntermediateField.inclusion h : L →+* M) ∈ C} →
  D.Finite ∧ ((NuS L C P).map (Ge L).subtype).Normal ∧ IsClosed ((NuS L C P).map (Ge L).subtype : Set (Ω ≃ₐ[L] Ω)) ∧
  (∀ (t : Ge M) (s : Ge L), (∀ x, s.1 x = t.1 x) → (t ∈ NuS M D P → s ∈ NuS L C P) ∧
    (p ∈ P → (∀ u ∈ NuS L C P, ∀ x ∈ M, u.1 x = x) → s ∈ NuS L C P → t ∈ NuS M D {p})) ∧
  (IsSubPadic p K → (∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) → ∃ x y : Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D {p})
end ProPGrothendieck
