import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def OpenCurveMarkedExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω P E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  (j : P →ₜ* E) (π : E →ₜ* (Ω ≃ₐ[K] Ω)) 𝓘, p ≠ 2 → Function.Injective j → Function.Surjective π → π.toMonoidHom.ker = j.toMonoidHom.range → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j.toMonoidHom π.toMonoidHom → 𝓘 ≠ {{1}} →
  ∃ (g n : ℕ) (X : Mx (cy p K Ω) g (n + 1) P E), 2 ≤ 2 * g + n ∧ X.j = j ∧ X.π = π ∧ CuspGroups₄ X.S = 𝓘
def M1 : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForallMotiveWeightClauses fun p g _ _ _ _ c => p = q → g = 1 → ¬ c
def OfM : Prop := OpenCurveMarkedExtension → CurveTowers.T.GenusOneMotivicLemma → M1
end ProPGrothendieck.MotivicMarkedExtensions
