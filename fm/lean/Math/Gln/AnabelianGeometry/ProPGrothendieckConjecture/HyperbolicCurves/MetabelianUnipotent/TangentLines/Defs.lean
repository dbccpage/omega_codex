import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.SmallRepresentations

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q)
def classesConjInvariantNearOne {n : ℕ} (l : Fin n → Q → ℂ_[p]) (θ : X.Au) : Prop := AutomorphismCondition X fun s => ∀ r, l r (A.π (θ⁻¹ * s * θ)) = l r (A.π s)
end
def holdsForCompleteCurves (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q], Cu X Q → Prop) : Prop := AC' fun p _ X Q _ _ A => A.IsProPGroupOfCurve₂ → (∀ V, ¬ A.IsCuspPlace V) → T p X Q A
def discNotFiniteUnionAlike : Prop := AC' fun p _ _ Q _ _ A => A.IsProPGroupOfCurve₂ → ∀ (I : Type) [Finite I] n (l : I → Fin n → Q → ℂ_[p]) (T : Finset (Fin n → ℂ_[p])) (F : I → Set A.P) V ρ b, A.LayerPlaceCondition ⊤ V ρ b →
  (∀ i, (∀ r, A.HasWeight₂ ⊤ 1 (l i r)) ∧ (∃ r, l i r ≠ 0) ∧ ∀ U ∈ F i, ∀ W ∈ F i, ∃ c ∈ closure (AddSubgroup.closure (T : Set (Fin n → ℂ_[p])) : Set (Fin n → ℂ_[p])), ∀ r, A.IsBoundaryOfFourPointClass ⊤ (l i r) ![U, W, U, U] (c r)) →
  ∃ W, A.IsNearbyPlace V ρ b W ∧ ∀ i, W ∉ F i
def movingPointOftenUnlike : Prop := holdsForCompleteCurves fun p _ X Q _ _ A => ∀ n (f : Fin n → X.Ω) (l : Fin n → Q → ℂ_[p]) (Θ : Set X.Au) (E : Set A.P), Θ.Finite → E.Finite → LinearIndependent (Qb p) f →
  (∀ r, A.HasWeight₂ ⊤ 1 (l r)) → (∃ r, l r ≠ 0) → (∀ θ ∈ Θ, θ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ ∧ ¬ classesConjInvariantNearOne A l θ) → ∃ᶠ (V : A.P) in A.𝓩, ∀ W : A.P, (W ∈ E ∨ ∃ θ ∈ Θ, θ • W.1 = V.1) →
    ∀ L, L = ∑ r, (X.ev V (f r) : ℂ_[p]) • l r → ∀ c ∈ Set.range L, ¬ A.IsBoundaryOfFourPointClass ⊤ L ![V, W, V, V] c
def formHyperplaneNotDescend : Prop := holdsForCompleteCurves fun p _ X Q _ _ A => ∀ n (H : Fin n → X.Ω) (l : Fin n → Q → ℂ_[p]) G, 3 ≤ n → LinearIndependent (Qb p) H → (∀ f, A.Lw ⊤ f → f ∈ Submodule.span (Qb p) (insert G (Set.range H))) →
  (∀ r, A.Lw ⊤ (H r) ∧ A.HasWeight₂ ⊤ 1 (l r) ∧ ∀ V, A.bz 1 (l r) V = X.ev V (H r)) → ∀ θ ∈ X.PointwiseFixingSubgroup X.ConstantField₃, classesConjInvariantNearOne A l θ → θ ∈ A.J
def movingZerosFinitelyManyBranches : Prop := holdsForCompleteCurves fun p _ X _ _ _ A => A.NonhyperellipticSeparation → ∀ n (f H : Fin n → X.Ω), LinearIndependent (Qb p) f → LinearIndependent (Qb p) H → (∀ r, A.Lw ⊤ (H r)) →
  ∃ Θ : Set X.Au, Θ.Finite ∧ (∀ θ ∈ Θ, θ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ ∧ ∑ r, f r * θ (H r) = 0) ∧ ∀ᶠ (V : A.P) in A.𝓩, ∀ W : A.P, ∑ r, X.ev V (f r) * X.ev W (H r) = 0 →
    (∀ r, X.ev W (H r) = 0) ∨ ∃ θ ∈ Θ, ∃ U : A.P, θ • U.1 = V.1 ∧ A.AreConjugatePlaces₂ ⊤ U W
def generalMovingFormExists : Prop := A1' fun p _ X _ A h _ => A.NonhyperellipticSeparation → 6 ≤ h → ∀ (Ξ : X.Ω →ₗ[Qb p] X.Ω) (D : Derivation (Qb p) X.Ω X.Ω), D A.t = 1 → (∀ G, A.Lw ⊤ G → A.Lw ⊤ (Ξ G)) →
  (∃ (μ : Qb p) (W : X.ValuationRings), IsPlaceTrivialOnConstants ℚ_[p] W ∧ W ∉ X.PP A.t A.Bᶜ ∧ ∀ G, A.Lw ⊤ G → ¬ A.IsRegularAtPlace ⊤ G W → Ξ G = μ • G) ∨
  ∃ (n : ℕ) (f H : Fin n → X.Ω) (G : X.Ω), 3 ≤ n ∧ LinearIndependent (Qb p) f ∧ LinearIndependent (Qb p) H ∧ (∀ f, A.Lw ⊤ f → f ∈ Submodule.span (Qb p) (insert G (Set.range H))) ∧
    (∀ r, A.Lw ⊤ (H r)) ∧ ∑ r, f r * H r = 0 ∧ ∑ r, f r * Ξ (H r) = 0 ∧ (∀ θ ∈ X.PointwiseFixingSubgroup X.ConstantField₃, ∑ r, f r * θ (H r) = 0 → ∑ r, f r * θ (D (H r)) ≠ 0) ∧
    (∀ W, ∃ r, A.IsRegularAtPlace ⊤ (H r) W) ∧ ∀ W : A.P, ∃ r, W.1.valuation (A.t - X.c (X.ev W A.t)) ≤ W.1.valuation (H r)
end ProPGrothendieck.HyperbolicCurves
