import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.FundamentalFormula
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.ConstantClassPlane.Dual
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev basisDifferentialValueAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (r : Fin M.R) : padicIntMvPowerSeries p M.h := th p (M.ab (M.b r : X.F)) - 1

theorem sum_derivative_mul_basisDifferentialValue_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v : M.V) :
    ∑ r, M.D (v : X.F) r * basisDifferentialValueAtEveryPrime M r = th p (M.ab (v : X.F)) - 1 := by
  obtain ⟨-, hb, act, c, up, U, hP, hD, -⟩ := M.ex
  have hab : ∀ i, IsHom p M.V fun y => M.ab y i := hP.2.2.1
  refine crossedMap_ext_of_basis hb (a := fun v : M.V => M.ab (v : X.F)) (fun v w => abelianCoords_mul hab v.2 w.2)
    (fun k => isLocallyConstant_pi_fin fun j => (isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict)
    (E1 := fun v : M.V => ∑ r, M.D (v : X.F) r * basisDifferentialValueAtEveryPrime M r)
    (E2 := fun v : M.V => th p (M.ab (v : X.F)) - 1) (fun v w => ?_) (fun v w => ?_) (fun k => ?_)
    (fun k => ?_) (fun r => ?_) v
  · show ∑ r, M.D ((v : X.F) * w) r * basisDifferentialValueAtEveryPrime M r = ∑ r, M.D (v : X.F) r * basisDifferentialValueAtEveryPrime M r +
      th p (M.ab (v : X.F)) * ∑ r, M.D (w : X.F) r * basisDifferentialValueAtEveryPrime M r
    rw [hD.1 v v.2 w w.2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]
  · show th p (M.ab ((v : X.F) * w)) - 1 = th p (M.ab (v : X.F)) - 1 +
      th p (M.ab (v : X.F)) * (th p (M.ab (w : X.F)) - 1)
    rw [abelianCoords_mul hab v.2 w.2, binomialMonomial_add (p := p)]
    ring
  · have hl : IsLocallyConstant fun v : M.V => fun r =>
        Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r) := isLocallyConstant_pi_fin fun r => hD.2.2.2.1 k r
    have := hl.comp (fun x => ∑ r, x r * Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (basisDifferentialValueAtEveryPrime M r))
    convert this using 1
    funext v
    simp only [Function.comp_apply, map_sum, map_mul]
  · have := (isLocallyConstant_mk_binomialMonomial hab k).comp (fun x => x - 1)
    convert this using 1
    funext v
    simp only [Function.comp_apply, map_sub, map_one]
  · show ∑ r', M.D ((M.b r : M.V) : X.F) r' * basisDifferentialValueAtEveryPrime M r' = th p (M.ab (M.b r : X.F)) - 1
    rw [hD.2.1 r]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl

end

end AbsoluteGrothendieck.ConstantClassPlane.Dual
