import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.FormsKillingCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.PointMapFoxDerivatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.EtaOfSolution

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js Filter Topology PowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

def liftToMarkedAtEveryPrime (X : CtxAtEveryPrime p) (y : X.F) : X.P.F := Function.surjInv X.pr_surjective₅ y

theorem pr_liftToMarked_atEveryPrime (y : X.F) : X.pr (liftToMarkedAtEveryPrime X y) = y := Function.surjInv_eq X.pr_surjective₅ y

theorem liftToMarked_mem_atEveryPrime {y : X.F} (hy : y ∈ M.V) : liftToMarkedAtEveryPrime X y ∈ M.up.V := (M.hV _).2 (by rwa [pr_liftToMarked_atEveryPrime])

theorem ab_liftToMarked_atEveryPrime {y : X.F} (hy : y ∈ M.V) : M.up.ab (liftToMarkedAtEveryPrime X y) = M.ab y := by
  rw [M.hab _ (liftToMarked_mem_atEveryPrime hy), pr_liftToMarked_atEveryPrime]
variable {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)}
  (hP : Pair p X.P.ρ M.up.V act M.up.ab)
  (hX : IsFoxDerivationMatrix (R := M.FreeModuleRank) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U)
  {Q : Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)} (hQ : ∀ y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, Q *ᵥ M.D y = 0)

include hX in
theorem D_mul_eq_add_th_smul_atEveryPrime {v y : X.P.F} (hv : v ∈ M.up.V) (hy : y ∈ M.up.V) :
    M.D (v * y) = M.D v + th p (M.up.ab v) • M.D y := hX.1 v hv y hy

include hX hQ in
theorem mulVec_D_eq_of_pr_eq_atEveryPrime {v v' : X.P.F} (hv : v ∈ M.up.V) (e : X.pr v = X.pr v') : Q *ᵥ M.D v' = Q *ᵥ M.D v := by
  have h1 : v⁻¹ * v' ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x := (X.pr_ker _).1 (by rw [map_mul, map_inv, e, inv_mul_cancel])
  conv_lhs => rw [← mul_inv_cancel_left v v', D_mul_eq_add_th_smul_atEveryPrime hX hv (M.up.cap.1 h1), mulVec_add, mulVec_smul, hQ _ h1,
    smul_zero, add_zero]

include hX hQ in
theorem mulVec_D_liftToMarked_mul_atEveryPrime {y y' : X.F} (hy : y ∈ M.V) (hy' : y' ∈ M.V) : Q *ᵥ M.D (liftToMarkedAtEveryPrime X (y * y')) =
    Q *ᵥ M.D (liftToMarkedAtEveryPrime X y) + th p (M.ab y) • Q *ᵥ M.D (liftToMarkedAtEveryPrime X y') := by
  rw [mulVec_D_eq_of_pr_eq_atEveryPrime hX hQ (M.up.V.mul_mem (liftToMarked_mem_atEveryPrime hy) (liftToMarked_mem_atEveryPrime hy')) (v' := liftToMarkedAtEveryPrime X (y * y'))
    (by simp only [map_mul, pr_liftToMarked_atEveryPrime]), D_mul_eq_add_th_smul_atEveryPrime hX (liftToMarked_mem_atEveryPrime hy) (liftToMarked_mem_atEveryPrime hy'), mulVec_add, mulVec_smul,
    ab_liftToMarked_atEveryPrime hy]

include hP hX hQ in
theorem mulVec_D_liftToMarked_rho_atEveryPrime (σ : X.H0) (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) {y : X.F} (hy : y ∈ M.V) :
    Q *ᵥ M.D (liftToMarkedAtEveryPrime X (X.ρ σ y)) = Q *ᵥ auxiliaryActionDatum p act U σ (M.D (liftToMarkedAtEveryPrime X y)) := by
  rw [mulVec_D_eq_of_pr_eq_atEveryPrime hX hQ ((hP.2.1 ⟨σ, hP.1 hσ⟩ hσ _).2 (liftToMarked_mem_atEveryPrime hy)) (v' := liftToMarkedAtEveryPrime X (X.ρ σ y))
    (by rw [X.pr_eq ⟨σ, hP.1 hσ⟩ σ rfl, pr_liftToMarked_atEveryPrime, pr_liftToMarked_atEveryPrime])]
  exact congrArg _ (hX.2.2.2.2 ⟨σ, hP.1 hσ⟩ hσ _ (liftToMarked_mem_atEveryPrime hy))

include hP hX hQ in
theorem exists_isOpen_mulVec_D_mem_pow_atEveryPrime (k : ℕ) : ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧
    ∀ y ∈ W, ∀ i, (Q *ᵥ M.D (liftToMarkedAtEveryPrime X y)) i ∈ padicSeriesMaximalIdeal p M.h ^ k := by
  have D1 : M.D 1 = 0 := by
    have h0 := D_mul_eq_add_th_smul_atEveryPrime hX M.up.V.one_mem M.up.V.one_mem
    rw [mul_one, OpenGroupFoxCalculus.abelianCoords_one hP.2.2.1, OpenGroupFoxCalculus.binomialMonomial_zero, one_smul] at h0
    exact add_eq_left.mp h0.symm
  obtain ⟨W, W1, W2⟩ := open_D M.up.ex.1 hX.1 D1 k (hX.2.2.2.1 k)
  refine ⟨(W ⊓ M.up.V).map X.pr, ?_, ?_⟩
  · rw [← (isQuotientMap_pr₂_atEveryPrime X).isOpen_preimage]
    exact Subgroup.isOpen_mono (Subgroup.le_comap_map X.pr (W ⊓ M.up.V)) (W1.inter M.up.ex.1)
  · rintro _ ⟨v, hv, rfl⟩ i
    rw [mulVec_D_eq_of_pr_eq_atEveryPrime hX hQ hv.2 (pr_liftToMarked_atEveryPrime _).symm]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (W2 v hv.1 j)

def restrictSeriesHomAtEveryPrime (z : PtAtEveryPrime M) : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC :=
  (restrictionToSigmaHom z.G.io z.β).comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))

theorem restrictSeriesHom_apply_atEveryPrime (z : PtAtEveryPrime M) (f : padicIntMvPowerSeries p M.h) : restrictSeriesHomAtEveryPrime z f = onZ z.G.io z.β f := restrictionToSigmaHom_apply _ _ _

theorem de_fixes_restrictSeriesHom_atEveryPrime (z : PtAtEveryPrime M) (δ : z.G.De) (f : padicIntMvPowerSeries p M.h) : mapSeriesCoeffs δ (restrictSeriesHomAtEveryPrime z f) = restrictSeriesHomAtEveryPrime z f := by
  rw [restrictSeriesHom_apply_atEveryPrime]
  exact onS_fix (beta_mem_FF₂_atEveryPrime z) δ _

theorem map_restrictSeriesHom_mulVec_atEveryPrime (z : PtAtEveryPrime M) {m n : ℕ} (N : Matrix (Fin m) (Fin n) (padicIntMvPowerSeries p M.h)) (v : Fin n → padicIntMvPowerSeries p M.h) :
    (N.map (restrictSeriesHomAtEveryPrime z) *ᵥ fun r => restrictSeriesHomAtEveryPrime z (v r)) = fun r => restrictSeriesHomAtEveryPrime z ((N *ᵥ v) r) :=
  funext fun r => (RingHom.map_mulVec _ _ _ r).symm

theorem beta_eq_sum_single₂_atEveryPrime (z : PtAtEveryPrime M) (a : M.B) : z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1) :=
  ClosedSurfaceGroupGalois.Up.W71.Ch.point_beta_eq_sum_single₂_atEveryPrime z.up a

theorem restrictSeriesHom_th_atEveryPrime (z : PtAtEveryPrime M) (a : M.B) : restrictSeriesHomAtEveryPrime z (th p a) = es (z.β a) := by
  rw [restrictSeriesHom_apply_atEveryPrime]
  exact (W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (beta_eq_sum_single₂_atEveryPrime z)).2.2.2.2.2.2.2.2.1 a

theorem hol_restrictSeriesHom_atEveryPrime (z : PtAtEveryPrime M) (f : padicIntMvPowerSeries p M.h) : Hol z.β (restrictSeriesHomAtEveryPrime z f) := by
  rw [restrictSeriesHom_apply_atEveryPrime]
  refine ((W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (beta_eq_sum_single₂_atEveryPrime z)).2.2.2.2.2.2.2.2.2 _ fun r hr => ?_).1
  exact AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f (le_trans (by positivity) hr.1) hr.2.1

theorem act_restrictSeriesHom_atEveryPrime (z : PtAtEveryPrime M) {c up} (hHT : openActionHodgeTateData p M.d M.e act c up) (eβ : beta p z.G.io z.G.θ c = z.β)
    {σ : RingAut z.G.CC} {u : padicInertiaSubgroup p} (hu : u ∈ act.G) (hov : z.G.IsIsometricAutomorphismOver σ u) (f : padicIntMvPowerSeries p M.h) :
    rescaleMapHom σ (z.G.io (chi p u)) (restrictSeriesHomAtEveryPrime z f) = restrictSeriesHomAtEveryPrime z (openActionSubst p act u f) := by
  have hact := W71.restrictionEquivariance_holds p M.d M.e act c up hHT z.G.CC z.G.io z.G.θ σ _ hu hov.2.1 hov.2.2
  rw [eβ] at hact
  rw [restrictSeriesHom_apply_atEveryPrime, restrictSeriesHom_apply_atEveryPrime, onZ, onZ, map_substAction_eq_inertiaAction_map]
  exact hact _

theorem sectionAction_restrictSeriesHom_atEveryPrime (z : PtAtEveryPrime M) {c up} (hHT : openActionHodgeTateData p M.d M.e act c up) (eβ : beta p z.G.io z.G.θ c = z.β)
    {σ : RingAut z.G.CC} {u : padicInertiaSubgroup p} (hu : u ∈ act.G) (hov : z.G.IsIsometricAutomorphismOver σ u) (v : Fin M.FreeModuleRank → padicIntMvPowerSeries p M.h) :
    sectionAction z.G z.β (U u) σ u (fun r => restrictSeriesHomAtEveryPrime z (v r)) =
      fun r => restrictSeriesHomAtEveryPrime z (auxiliaryActionDatum p act U u v r) := by
  funext r
  simp only [sectionAction, semilinearMatrixAction₃, act_restrictSeriesHom_atEveryPrime z hHT eβ hu hov, auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul, ← restrictSeriesHom_apply_atEveryPrime]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt
