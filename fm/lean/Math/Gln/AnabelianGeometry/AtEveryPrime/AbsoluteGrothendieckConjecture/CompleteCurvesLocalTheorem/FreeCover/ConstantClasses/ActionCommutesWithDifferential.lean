import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.ActionCommutesWithDifferential
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.Statement

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.ActionCommutesDifferential₂
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

theorem matrixActionCommutesWithDifferential_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : MatrixActionCommutesWithDifferentialAtEveryPrime p := by
  classical
  intro X M z s u hu r
  have hσ : ((⟨u, s.pair.1 hu⟩ : X.H0) : padicInertiaSubgroup p) ∈ s.act.G := hu
  have hv : X.ρ ⟨u, s.pair.1 hu⟩ (M.b r) ∈ M.V := (s.pair.2.1 _ hσ _).mpr (M.b r).2
  have h1 := W71.Ch.dZ_foxDerivative_eq_th_sub_one M.ex.2.1 s.pair.2.2.1 s.fox.1 s.fox.2.1 s.fox.2.2.2.1 ⟨_, hv⟩
  have h2 : M.D (X.ρ ⟨u, s.pair.1 hu⟩ (M.b r)) = auxiliaryActionDatum p s.act s.U u (M.D (M.b r)) :=
    s.fox.2.2.2.2 _ hσ _ (M.b r).2
  have h3 : M.D (M.b r) = Pi.single r 1 := s.fox.2.1 r
  have h4 : (fun l => openActionSubst p s.act u ((Pi.single r 1 : Fin M.R → padicIntMvPowerSeries p M.h) l)) = Pi.single r 1 := by
    funext l
    by_cases h : l = r
    · subst h; simp [OpenGroupFoxCalculus.openActionSubst_map_one]
    · simp [h, OpenGroupFoxCalculus.openActionSubst_map_zero]
  simp only at h1
  rw [h2, h3, auxiliaryActionDatum, h4, Matrix.mulVec_single_one, OpenGroupFoxCalculus.binomialMonomial_action_eq_openActionSubst s.pair _ hσ (M.b r).2] at h1
  rw [OpenGroupFoxCalculus.openActionSubst_eq_galoisSubstRingHom, map_sub, map_one, ← OpenGroupFoxCalculus.openActionSubst_eq_galoisSubstRingHom]
  exact h1

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.ActionCommutesDifferential₂

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.ActionCommutesDifferential₂
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

theorem action_commutes_deriv_atEveryPrime (p : ℕ) [Fact p.Prime] (hD : ClosedSurfaceClasses.UnconditionalSenOperator.EquivariantMapCommutesSenOperatorAtEveryPrime p) : Dth_Cut_atEveryPrime p := by
  intro X M z s t u hl r
  have hp : 2 ≤ p := by
    have h1 := X.hyp.1.1
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have h := hD hp M.d M.e M.R s.act s.c s.up s.U M.T (isFreeSenModule_of_isFreeSenModuleWith ⟨s.ht, s.H0, s.H1, s.n1, s.c', s.gal, s.sen⟩)
    s.act.G (fun r => th p (s.δ r) - 1) s.act.G_open (fun σ hσ r => matrixActionCommutesWithDifferential_holds_atEveryPrime p X M z s σ hσ r) t u hl r
  simp only [map_sub, map_one] at h
  rw [← h]
  simp [senDerivation₂]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.ActionCommutesDifferential₂

end
