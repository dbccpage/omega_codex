import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.PlaneCuspVector
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)
open AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane (SrcAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : ClosedSurfaceClasses.Up.L0.CtxAtEveryPrime p} {M : ClosedSurfaceClasses.Up.L0.ModAtEveryPrime X} {z : ClosedSurfaceClasses.Up.L0.PtAtEveryPrime M} (s : SrcAtEveryPrime z)

theorem exists_ringHom_onP_iwasawaToPlane_atEveryPrime (ho : s.OnP) : ∃ (j : padicComplexPowerSeries p M.h →+* IteratedPowerSeries s.G.CC) (jz : padicIntMvPowerSeries p M.h →+* IteratedPowerSeries s.G.CC),
    s.onP = j ∧ s.iwasawaToPlane = jz := by
  obtain ⟨j, hj, -⟩ := ho.1
  exact ⟨j, j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p)), funext fun f => (hj f).symm, funext fun f => (hj _).symm⟩

theorem dP_iwasawaToPlane_D_eq_zero_atEveryPrime (ho : s.OnP) {y : X.F} (hV : y ∈ M.V) (hy : M.ab y = 0) :
    dP s.β s.γ s.δ (fun r => s.iwasawaToPlane (M.D y r)) = 0 := by
  obtain ⟨j, jz, -, hj⟩ := exists_ringHom_onP_iwasawaToPlane_atEveryPrime s ho
  have h1 := congrArg s.iwasawaToPlane (W71.Ch.dZ_foxDerivative_eq_th_sub_one M.ex.2.1 s.pair.2.2.1 s.fox.1 s.fox.2.1 s.fox.2.2.2.1 ⟨y, hV⟩)
  simp only [hy] at h1
  rw [AbsoluteGrothendieck.TransportRankOne.Pair.th_zero_eq_one, sub_self] at h1
  simp only [dP, ← ho.2.1]
  rw [hj] at h1 ⊢
  simpa only [AbsoluteGrothendieck.L0.dZ, map_sum, map_mul, map_sub, map_one, map_zero, Up.ConstantClassPlane.SrcAtEveryPrime.δ] using h1

theorem planeCuspVector_Ud_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : Up.ConstantClassPlane.MatrixActionCommutesWithDifferentialAtEveryPrime p := by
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

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
