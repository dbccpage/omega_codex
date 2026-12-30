import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.MainResults
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Defs

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
section
variable (p : ℕ) [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) {g : ℕ} (a b : Fin g → P)
def ActsOnSecondHomologyCyclotomic : Prop := ∀ (e : E) (c : P → P), (∀ x, j (c x) = e * j x * e⁻¹) → ∀ l m : P →* Multiplicative ℤ_[p], Continuous l → Continuous m →
  om p (c ∘ a) (c ∘ b) l m = (MeasureValuedCocycles.cy p K κ (π e) : ℤ_[p]ˣ) * om p a b l m
end
def ForallClosedSurfaceExtension (R : ℕ → Set ℕ → Prop → Prop) : Prop := ForallGaloisGroupExtensions fun K _ P _ _ _ _ _ _ _ _ j π => NumberField K → ∀ g (a b : Fin g → P), 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) →
  R g {p | ∃ _ : Fact p.Prime, ActsOnSecondHomologyCyclotomic p j π a b ∧ LayerCohomologyPowerIsMotivic p {{1}} j π} (∃ p, p.Prime ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π)
def CriterionWithoutLocalClause : Prop := ForallClosedSurfaceExtension fun _ S c => c ↔ S.Infinite
def ClosedSurfaceExamples : Prop := ∀ r ≥ 2, ¬ ForallClosedSurfaceExtension fun g _ c => g = r → ¬ c
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
