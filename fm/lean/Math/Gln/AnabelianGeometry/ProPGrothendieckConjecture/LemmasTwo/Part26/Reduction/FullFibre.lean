import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (deg Dv)
def FullFibreStatement : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (Y T : Fn k) (m : CurveMapWithPlaces k Y.F T.F), Nat.card {γ : T.F ≃ₐ[k] T.F // ∀ a, γ (m.ψ a) = m.ψ a} = m.dg → ∃ (V : _) (S : Finset (Place k T.F)), S.card = m.dg ∧ ∀ τ ∈ S, m.π τ = V
def FinitelyManyTranslatesGood : Prop := A0 fun _ k _ _ Y _ _ => ∀ r (M : Place k Y.F → Matrix (Fin r) (Fin r) Y.F) E₀ (S : Finset (Dv k Y.F)), IsBundleWithSection M → ¬ Bd M E₀ → (∀ E ∈ S, deg E = 0) → ∃ y, deg y = deg E₀ ∧ ∀ E ∈ S, ¬ Bd M (y + E)
def WalkStep : Prop := ∀ (A I : Type) [AddCommGroup A] (N : AddSubgroup A) (B : Set A) (S : Finset I) (a : I → A) (e : ℕ) z s, Finite N → (∀ i ∈ S, a i ∈ N) → (∀ c ∈ N, z + c + s ∉ B → {i | i ∈ S ∧ z + c + a i ∈ B}.ncard ≤ e) →
  S.card * {c ∈ N | z + c ∈ B}.ncard ≤ e * Nat.card N + S.card * {c ∈ N | z + s + c ∈ B}.ncard
def FullFibreReductionImplications : Prop := (CurvePullbackStatement → FullFibreStatement) ∧ (CurvePullbackStatement → SingleMinorStatement → FinitelyManyTranslatesGood) ∧ (HS → CurvePullbackStatement → FormalSolutionExists → AlgebraicAndSeparable → FamilyDegree₂ → SingleMinorStatement → FullFibreStatement → FinitelyManyTranslatesGood → WalkStep → F2)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
