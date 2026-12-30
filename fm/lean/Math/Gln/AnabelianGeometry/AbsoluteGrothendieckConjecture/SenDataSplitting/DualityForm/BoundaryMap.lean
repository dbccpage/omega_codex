import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.FoxMatrixSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.JetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.SemilinearReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixDefs

namespace AbsoluteGrothendieck.W71.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section E
variable {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))

theorem eulerOperator_add₃ (f g : padicComplexPowerSeries p (d + 1 + e)) : senDerivation₂ p d e c t (f + g) = senDerivation₂ p d e c t f + senDerivation₂ p d e c t g := by
  simp only [senDerivation₂, map_add, mul_add, Finset.sum_add_distrib]

theorem eulerOperator_mul₃ (f g : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c t (f * g) = senDerivation₂ p d e c t f * g + f * senDerivation₂ p d e c t g := by
  simp only [senDerivation₂, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
end E

abbrev basisBoundary {X : Ctx p} (M : Mod X) (r : Fin M.R) : padicIntMvPowerSeries p M.h := th p (M.ab (M.b r : X.F)) - 1

theorem fox_fundamental_formula₂ {X : Ctx p} (M : Mod X) (v : M.V) :
    ∑ r, M.D (v : X.F) r * basisBoundary M r = th p (M.ab (v : X.F)) - 1 := by
  obtain ⟨-, hb, act, c, up, U, hP, hD, -⟩ := M.ex
  have hab : ∀ i, IsHom p M.V fun y => M.ab y i := hP.2.2.1
  refine crossedMap_ext_of_basis hb (a := fun v : M.V => M.ab (v : X.F)) (fun v w => abelianCoords_mul hab v.2 w.2)
    (fun k => isLocallyConstant_pi_fin fun j => (isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict)
    (E1 := fun v : M.V => ∑ r, M.D (v : X.F) r * basisBoundary M r)
    (E2 := fun v : M.V => th p (M.ab (v : X.F)) - 1) (fun v w => ?_) (fun v w => ?_) (fun k => ?_)
    (fun k => ?_) (fun r => ?_) v
  · show ∑ r, M.D ((v : X.F) * w) r * basisBoundary M r = ∑ r, M.D (v : X.F) r * basisBoundary M r +
      th p (M.ab (v : X.F)) * ∑ r, M.D (w : X.F) r * basisBoundary M r
    rw [hD.1 v v.2 w w.2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]
  · show th p (M.ab ((v : X.F) * w)) - 1 = th p (M.ab (v : X.F)) - 1 +
      th p (M.ab (v : X.F)) * (th p (M.ab (w : X.F)) - 1)
    rw [abelianCoords_mul hab v.2 w.2, binomialMonomial_add (p := p)]
    ring
  · have hl : IsLocallyConstant fun v : M.V => fun r =>
        Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (M.D (v : X.F) r) := isLocallyConstant_pi_fin fun r => hD.2.2.2.1 k r
    have := hl.comp (fun x => ∑ r, x r * Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (basisBoundary M r))
    convert this using 1
    funext v
    simp only [Function.comp_apply, map_sum, map_mul]
  · have := (isLocallyConstant_mk_binomialMonomial hab k).comp (fun x => x - 1)
    convert this using 1
    funext v
    simp only [Function.comp_apply, map_sub, map_one]
  · show ∑ r', M.D ((M.b r : M.V) : X.F) r' * basisBoundary M r' = th p (M.ab (M.b r : X.F)) - 1
    rw [hD.2.1 r]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl

theorem basisBoundary_equivariant {X : Ctx p} (M : Mod X) {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)}
    (hP : Pair p X.ρ M.V act M.ab)
    (hD : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G)
    (r : Fin M.R) : ∑ l, U σ l r * basisBoundary M l = openActionSubst p act σ (basisBoundary M r) := by
  let σ' : X.H0 := ⟨σ, hP.1 hσ⟩
  have hv : X.ρ σ' (M.b r : X.F) ∈ M.V := ((hP.2.1 σ' hσ _).2 (M.b r).2)
  have e1 := fox_fundamental_formula₂ M ⟨_, hv⟩
  have e2 : M.D (X.ρ σ' (M.b r : X.F)) = fun l => U σ l r := by
    rw [hD.2.2.2.2 σ' hσ _ (M.b r).2, hD.2.1 r]
    funext l
    simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite (openActionSubst p act _), openActionSubst_map_one,
      openActionSubst_map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  simp only at e1
  rw [e2] at e1
  rw [e1, basisBoundary, binomialMonomial_action_eq_openActionSubst hP σ' hσ (M.b r).2, openActionSubst_eq_galoisSubstRingHom, map_sub, map_one]

end
end AbsoluteGrothendieck.W71.Du
