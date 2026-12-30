import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.SolutionAndEigensection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.ActionToEquation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.HiggsComponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.PointMapFoxDerivatives

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X}

def liftToMarked (X : Ctx p) (y : X.F) : X.P.F := Function.surjInv X.pr_surjective₅ y

theorem pr_liftToMarked (y : X.F) : X.pr (liftToMarked X y) = y := Function.surjInv_eq X.pr_surjective₅ y

theorem liftToMarked_mem {y : X.F} (hy : y ∈ M.V) : liftToMarked X y ∈ M.up.V := (M.hV _).2 (by rwa [pr_liftToMarked])

theorem ab_liftToMarked {y : X.F} (hy : y ∈ M.V) : M.up.ab (liftToMarked X y) = M.ab y := by
  rw [M.hab _ (liftToMarked_mem hy), pr_liftToMarked]

variable {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)}
  (hP : Pair p X.P.ρ M.up.V act M.up.ab)
  (hX : IsFoxDerivationMatrix (R := M.FreeModuleRank) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U)
  {Q : Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)} (hQ : ∀ y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, Q *ᵥ M.D y = 0)

include hX in
theorem D_mul_eq_add_th_smul {v y : X.P.F} (hv : v ∈ M.up.V) (hy : y ∈ M.up.V) :
    M.D (v * y) = M.D v + th p (M.up.ab v) • M.D y := hX.1 v hv y hy

include hX hQ in
theorem mulVec_D_eq_of_pr_eq {v v' : X.P.F} (hv : v ∈ M.up.V) (e : X.pr v = X.pr v') : Q *ᵥ M.D v' = Q *ᵥ M.D v := by
  have h1 : v⁻¹ * v' ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x := (X.pr_ker _).1 (by rw [map_mul, map_inv, e, inv_mul_cancel])
  conv_lhs => rw [← mul_inv_cancel_left v v', D_mul_eq_add_th_smul hX hv (M.up.cap.1 h1), mulVec_add, mulVec_smul, hQ _ h1,
    smul_zero, add_zero]

include hX hQ in
theorem mulVec_D_liftToMarked_mul {y y' : X.F} (hy : y ∈ M.V) (hy' : y' ∈ M.V) : Q *ᵥ M.D (liftToMarked X (y * y')) =
    Q *ᵥ M.D (liftToMarked X y) + th p (M.ab y) • Q *ᵥ M.D (liftToMarked X y') := by
  rw [mulVec_D_eq_of_pr_eq hX hQ (M.up.V.mul_mem (liftToMarked_mem hy) (liftToMarked_mem hy')) (v' := liftToMarked X (y * y'))
    (by simp only [map_mul, pr_liftToMarked]), D_mul_eq_add_th_smul hX (liftToMarked_mem hy) (liftToMarked_mem hy'), mulVec_add, mulVec_smul,
    ab_liftToMarked hy]

include hP hX hQ in
theorem mulVec_D_liftToMarked_rho (σ : X.H0) (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) {y : X.F} (hy : y ∈ M.V) :
    Q *ᵥ M.D (liftToMarked X (X.ρ σ y)) = Q *ᵥ auxiliaryActionDatum p act U σ (M.D (liftToMarked X y)) := by
  rw [mulVec_D_eq_of_pr_eq hX hQ ((hP.2.1 ⟨σ, hP.1 hσ⟩ hσ _).2 (liftToMarked_mem hy)) (v' := liftToMarked X (X.ρ σ y))
    (by rw [X.pr_eq ⟨σ, hP.1 hσ⟩ σ rfl, pr_liftToMarked, pr_liftToMarked])]
  exact congrArg _ (hX.2.2.2.2 ⟨σ, hP.1 hσ⟩ hσ _ (liftToMarked_mem hy))

include hP hX hQ in
theorem exists_isOpen_mulVec_D_mem_pow (k : ℕ) : ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧
    ∀ y ∈ W, ∀ i, (Q *ᵥ M.D (liftToMarked X y)) i ∈ padicSeriesMaximalIdeal p M.h ^ k := by
  have D1 : M.D 1 = 0 := by
    have h0 := D_mul_eq_add_th_smul hX M.up.V.one_mem M.up.V.one_mem
    rw [mul_one, OpenGroupFoxCalculus.abelianCoords_one hP.2.2.1, OpenGroupFoxCalculus.binomialMonomial_zero, one_smul] at h0
    exact add_eq_left.mp h0.symm
  obtain ⟨W, W1, W2⟩ := open_D M.up.ex.1 hX.1 D1 k (hX.2.2.2.1 k)
  refine ⟨(W ⊓ M.up.V).map X.pr, ?_, ?_⟩
  · rw [← (isQuotientMap_pr₂ X).isOpen_preimage]
    exact Subgroup.isOpen_mono (Subgroup.le_comap_map X.pr (W ⊓ M.up.V)) (W1.inter M.up.ex.1)
  · rintro _ ⟨v, hv, rfl⟩ i
    rw [mulVec_D_eq_of_pr_eq hX hQ hv.2 (pr_liftToMarked _).symm]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (W2 v hv.1 j)

def restrictSeriesHom (z : Pt M) : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC :=
  (restrictionToSigmaHom z.G.io z.β).comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))

theorem restrictSeriesHom_apply (z : Pt M) (f : padicIntMvPowerSeries p M.h) : restrictSeriesHom z f = onZ z.G.io z.β f := restrictionToSigmaHom_apply _ _ _

theorem de_fixes_restrictSeriesHom (z : Pt M) (δ : z.G.De) (f : padicIntMvPowerSeries p M.h) : mapSeriesCoeffs δ (restrictSeriesHom z f) = restrictSeriesHom z f := by
  rw [restrictSeriesHom_apply]
  exact onS_fix (beta_mem_FF₂ z) δ _

theorem map_restrictSeriesHom_mulVec (z : Pt M) {m n : ℕ} (N : Matrix (Fin m) (Fin n) (padicIntMvPowerSeries p M.h)) (v : Fin n → padicIntMvPowerSeries p M.h) :
    (N.map (restrictSeriesHom z) *ᵥ fun r => restrictSeriesHom z (v r)) = fun r => restrictSeriesHom z ((N *ᵥ v) r) :=
  funext fun r => (RingHom.map_mulVec _ _ _ r).symm

theorem beta_eq_sum_single₂ (z : Pt M) (a : M.B) : z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1) :=
  ClosedSurfaceGroupGalois.Up.W71.Ch.point_beta_eq_sum_single₂ z.up a

theorem restrictSeriesHom_th (z : Pt M) (a : M.B) : restrictSeriesHom z (th p a) = es (z.β a) := by
  rw [restrictSeriesHom_apply]
  exact (W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (beta_eq_sum_single₂ z)).2.2.2.2.2.2.2.2.1 a

theorem hol_restrictSeriesHom (z : Pt M) (f : padicIntMvPowerSeries p M.h) : Hol z.β (restrictSeriesHom z f) := by
  rw [restrictSeriesHom_apply]
  refine ((W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (beta_eq_sum_single₂ z)).2.2.2.2.2.2.2.2.2 _ fun r hr => ?_).1
  exact AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f (le_trans (by positivity) hr.1) hr.2.1

theorem act_restrictSeriesHom (z : Pt M) {c up} (hHT : openActionHodgeTateData p M.d M.e act c up) (eβ : beta p z.G.io z.G.θ c = z.β)
    {σ : RingAut z.G.CC} {u : padicInertiaSubgroup p} (hu : u ∈ act.G) (hov : z.G.IsIsometricAutomorphismOver σ u) (f : padicIntMvPowerSeries p M.h) :
    rescaleMapHom σ (z.G.io (chi p u)) (restrictSeriesHom z f) = restrictSeriesHom z (openActionSubst p act u f) := by
  have hact := W71.restrictionEquivariance_holds p M.d M.e act c up hHT z.G.CC z.G.io z.G.θ σ _ hu hov.2.1 hov.2.2
  rw [eβ] at hact
  rw [restrictSeriesHom_apply, restrictSeriesHom_apply, onZ, onZ, map_substAction_eq_inertiaAction_map]
  exact hact _

theorem sectionAction_restrictSeriesHom (z : Pt M) {c up} (hHT : openActionHodgeTateData p M.d M.e act c up) (eβ : beta p z.G.io z.G.θ c = z.β)
    {σ : RingAut z.G.CC} {u : padicInertiaSubgroup p} (hu : u ∈ act.G) (hov : z.G.IsIsometricAutomorphismOver σ u) (v : Fin M.FreeModuleRank → padicIntMvPowerSeries p M.h) :
    sectionAction z.G z.β (U u) σ u (fun r => restrictSeriesHom z (v r)) =
      fun r => restrictSeriesHom z (auxiliaryActionDatum p act U u v r) := by
  funext r
  simp only [sectionAction, semilinearMatrixAction₃, act_restrictSeriesHom z hHT eβ hu hov, auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul, ← restrictSeriesHom_apply]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt
