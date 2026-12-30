import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.VirtualRepresentations
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
def EquidistributionDescent : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) (S : ValuationSubringSet K) (R : Sys C l S), IsAdmissibleCurveCoordinates C ka S → l ≠ C.p → R.Simple →
  ∃ T : Sys C l S, T.Simple ∧ (R.Pure → T.Pure) ∧ T.c ∣ R.c ∧ R.GeoEq T ∧ (∀ n, 1 ≤ n → R.c ∣ n → ∀ z ∈ RationalChartPoints C S n, T.ev n z = R.ev n z) ∧
    ∀ (b : ℕ) (T' : Sys C l S), 0 < b → b < T.c → T'.c = T.c → (∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, T'.ev n z = T.ev n (th C b z)) → ¬ T'.GeoEq T
end PadicSections.G.FunctionFieldLanglands
