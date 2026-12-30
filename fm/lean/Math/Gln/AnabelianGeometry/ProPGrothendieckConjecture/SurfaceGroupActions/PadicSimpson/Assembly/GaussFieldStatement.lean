import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.Statement

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
def DLs : Prop := ForAllCharts₂ fun p _ X c => ∀ w, c.LiesOverEnd w → ∃ (C : Type) (_ : NontriviallyNormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C) (_ : CharZero C) (_ : IsAlgClosed C)
  (S : AbsoluteGrothendieck.GaussFields.HyodoTheorem.gaussFieldSetting p C) (ι : X.Ω →+* C) (b : Qb p), S.g = 1 ∧ S.x ∈ S.FF0 ∧ b ≠ 0 ∧ (∀ f, ‖ι f‖ = w f) ∧ (∀ a, ι (X.c a) ∈ S.C') ∧ (∀ i, S.y i = ι (X.c b * c.τ 0)) ∧
    ∀ x : ℤ_[p], S.zp x = ι (algebraMap ℚ_[p] X.Ω x)
end ProPGrothendieck.PadicSimpsonCocycles
