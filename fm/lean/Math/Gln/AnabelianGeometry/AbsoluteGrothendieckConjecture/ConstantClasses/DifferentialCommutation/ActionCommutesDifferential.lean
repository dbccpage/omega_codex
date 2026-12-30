import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ActionDifferentialStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.PointMapFoxDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.SemilinearReduction

namespace AbsoluteGrothendieck.ConstantClassPlane.DifferentialCommutation
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section

theorem actionCommutesWithDifferential_holds (p : ℕ) [Fact p.Prime] : ActionCommutesWithDifferential p := by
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
end AbsoluteGrothendieck.ConstantClassPlane.DifferentialCommutation
