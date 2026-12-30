import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.Exponential.ExponentialUniqueness

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C Finsupp Matrix
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical
theorem curveFamilyExample_of (hs : HS) : CurveFamilyExample := by
  intro q hq h
  have := Fact.mk hq
  let k := AlgebraicClosure (ZMod q)
  let Y : Fn k := { F := RatFunc k }
  obtain ⟨d, e⟩ := FreeQuotientUniqueCurveFinGen.k1_ext (RatFunc k) (Polynomial.derivative' (R := k))
  have e1 : d RatFunc.X = 1 := by simpa using e .X
  obtain ⟨⟨t, a⟩, ⟨K, b⟩, -⟩ := hs q k Y d _ e1
  obtain ⟨g, c⟩ := riemann (k := k) (F := Y.F)
  lift g to ℕ using isGenus_nonneg c
  exact h q k Y d _ e1 g t K c a b rfl
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
