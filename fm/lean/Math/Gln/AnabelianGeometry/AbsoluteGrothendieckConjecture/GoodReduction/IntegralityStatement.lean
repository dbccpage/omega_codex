import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.PlaceReductionStatement

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv RankOneReductionValuation J IsDiv IsReductionOfDivisorClasses Rep DegreeZeroDivisors₂ PrincipalDivisors₂)
open AbsoluteGrothendieck.GoodReductionLogForms (Val)
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ}
  (R : ReductionValuationRing X Y)
def Mon_Cut : Prop := ∀ s φ : R.O, R.KeepsDegree s → Fn k (s : X.F) (φ : X.F) → ∃ G : k[X][X], G.Monic ∧
  (∀ i j : ℕ, algebraMap k X.F ((G.coeff i).coeff j) ∈ R.O) ∧
  G.eval₂ (aeval (s : X.F) : k[X] →ₐ[k] X.F).toRingHom (φ : X.F) = 0

end
end AbsoluteGrothendieck.ReductionOfPlaces
