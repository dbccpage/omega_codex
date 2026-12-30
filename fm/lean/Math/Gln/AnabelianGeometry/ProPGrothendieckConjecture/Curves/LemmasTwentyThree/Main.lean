import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open AbsoluteGrothendieck.L0 (Qb)
def IsOrdinaryCanonicalOnCusp {p : ℕ} [Fact p.Prime] {Ω Q : Type} [Field Ω] [Algebra (Qb p) Ω] [Group Q] {M : IntermediateField (Qb p) Ω} (h : Ge M →* Q) : Prop :=
  ∃ (v : AbsoluteValue Ω ℝ) (D : Derivation (Qb p) Ω Ω) (x : Ω), IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) ∧ x ∈ M ∧ D x = 1 ∧ G.Gd v D M x ∧ G.HasNoExactRegularForm v D M ∧
    (∀ W V V', G.IsSpecialFibrePoint₂ p v W → G.PlaceLiesInResidueDisc M x W V → G.PlaceLiesInResidueDisc M x W V' → AbsoluteGenusZero.InertiaImage h V ≠ {1} → AbsoluteGenusZero.InertiaImage h V' ≠ {1} → ∀ z ∈ M, z ∈ V ↔ z ∈ V') ∧
    ∃ ξ V, G.ReducesToRegularForm v D M ξ ∧ AbsoluteGenusZero.InertiaImage h V ≠ {1} ∧ ∀ W s, G.IsSpecialFibrePoint₂ p v W → G.IsParameterAt M W s → W.valuation (ξ / D s) < 1 → G.PlaceLiesInResidueDisc M x W V
def ForAllCuspidalCurves (R : ℕ → ℕ → (_ _ _ : Prop) → Prop) : Prop := A.AV fun p _ K _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ 𝓘 _ h j π => ∀ g, NumberField K → IsFunctionFieldOfGenus (Qb p) M g → R p g (IsOrdinaryCanonicalOnCusp h) (A.CompletedCyclicLayersMotivic p 𝓘 j π) (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π)
def CanonicalCuspTheorem : Prop := ForAllCuspidalCurves fun _ _ f m c => f → (c ↔ m)
def C0 : Prop := ForAllCuspidalCurves fun p g f m c => (∃ u, 2 * g = p ^ u + 1) → f → (c ↔ m)
def MembersOfGenusPredPrime : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForAllCuspidalCurves fun p g f _ c => p = q → g + 1 = q → f → ¬ c
end ProPGrothendieck.CurveTowers.W
