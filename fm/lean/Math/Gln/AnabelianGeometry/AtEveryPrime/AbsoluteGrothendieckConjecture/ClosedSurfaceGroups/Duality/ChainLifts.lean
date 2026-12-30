import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.ChainLifts
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.PointMapFoxDerivatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.FoxMatrixSurjective

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

def iwasawaRestrictToSigmaAtEveryPrime (z : PtAtEveryPrime M) : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC :=
  (AbsoluteGrothendieck.W71.Sn.restrictionToSigmaHom z.G.io z.β).comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))

theorem iwasawaRestrictToSigma_apply_atEveryPrime (z : PtAtEveryPrime M) (f : padicIntMvPowerSeries p M.h) : iwasawaRestrictToSigmaAtEveryPrime z f = onZ z.G.io z.β f := by
  simp only [iwasawaRestrictToSigmaAtEveryPrime, RingHom.comp_apply, AbsoluteGrothendieck.W71.Sn.restrictionToSigmaHom_apply]
  rfl

theorem iwasawaRestrictToSigma_groupLike_atEveryPrime (hFun : FunAuxiliaryStatement p) (z : PtAtEveryPrime M) (a : M.B) : iwasawaRestrictToSigmaAtEveryPrime z (th p a) = es (z.β a) := by
  rw [iwasawaRestrictToSigma_apply_atEveryPrime]
  exact (hFun z.G.CC z.G.io M.h z.β z.G.io_norm (Up.W71.Ch.point_beta_eq_sum_single₂_atEveryPrime z)).2.2.2.2.2.2.2.2.1 a

theorem hol_th_atEveryPrime (hFun : FunAuxiliaryStatement p) (z : PtAtEveryPrime M) (f : padicIntMvPowerSeries p M.h) : Hol z.β (iwasawaRestrictToSigmaAtEveryPrime z f) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hon⟩ := hFun z.G.CC z.G.io M.h z.β z.G.io_norm (Up.W71.Ch.point_beta_eq_sum_single₂_atEveryPrime z)
  rw [iwasawaRestrictToSigma_apply_atEveryPrime]
  refine (hon (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f) fun r hr => ?_).1
  rw [← AbsoluteGrothendieck.W71.Ch.rankOneBaseCp_iota_eq_zc]
  exact AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.map_padicInt_mem_tateAlgebra (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).1 hr.2.1 _

theorem exists_chain_lifts_kernel_relator_atEveryPrime (hL : ProPSurfaceGroupDuality.LinkStatement p) (hF : ProPSurfaceGroupDuality.FormStatement) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) (hB : ProPSurfaceGroupDuality.BaseStatement)
    (hFun : FunAuxiliaryStatement p) (z : PtAtEveryPrime M) {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V)
    (s : ProPSurfaceGroupDuality.Gen g n → X.F) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ) (hM : MarkSys p α β y)
    (hs : s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F)))
    (hu : ∀ t, u t = AbsoluteGrothendieck.L0.expSeriesUnit (z.β (M.ab (s t)))) :
    ProPSurfaceGroupDuality.surfaceRelator₄ u = 1 ∧ (∀ w, ∃ h, LiftAtEveryPrime p z s h w) ∧
      (∀ h, LiftAtEveryPrime p z s h 0 → ∃ f : PowerSeries z.G.CC, h = f • ProPSurfaceGroupDuality.rho u) ∧
      ∀ a b, Hol z.β (ProPSurfaceGroupDuality.ChainToCochainMatrix u a b) := by
  obtain ⟨ψ, hψ, hrel, -, -, N, e, Φ, hN, hΦ⟩ := Up.W71.Du.exists_foxMatrix_generators_splitting_atEveryPrime hL hF hC M α β y hM
  have hst : ∀ t, s t = ((Sum.elim α (Sum.elim β y) t : M.V) : X.F) := by
    intro t; rw [hs]; rcases t with i | i | i <;> rfl
  obtain ⟨hl1, hl2⟩ := AbsoluteGrothendieck.W71.Du.baseChange_surjective_and_ker_eq_line (iwasawaRestrictToSigmaAtEveryPrime z) _ _ N e Φ hN hΦ
  have hθu : ∀ t, iwasawaRestrictToSigmaAtEveryPrime z (ψ (Sum.elim α (Sum.elim β y) t)) = u t := by
    intro t
    rw [hψ, iwasawaRestrictToSigma_groupLike_atEveryPrime hFun, hu t, hst t]
    rfl
  obtain ⟨hrho, -, hBf⟩ := hB.1 (padicIntMvPowerSeries p M.h) (PowerSeries z.G.CC) (iwasawaRestrictToSigmaAtEveryPrime z) g n
    (ψ ∘ Sum.elim α (Sum.elim β y)) u hrel hθu
  refine ⟨?_, fun w => ?_, fun h hh => ?_, fun a b => ?_⟩
  · have e1 : u = (Units.map (iwasawaRestrictToSigmaAtEveryPrime z).toMonoidHom) ∘ (ψ ∘ Sum.elim α (Sum.elim β y)) :=
      funext fun t => Units.ext (hθu t).symm
    rw [e1, AbsoluteGrothendieck.W71.Du.map_relG, hrel, map_one]
  · obtain ⟨h, hh⟩ := hl1 w
    refine ⟨h, fun r => ?_⟩
    rw [hh r]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [iwasawaRestrictToSigma_apply_atEveryPrime, hst t]
  · obtain ⟨f, hf⟩ := hl2 h fun r => by
      have := (hh r).symm
      rw [Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [iwasawaRestrictToSigma_apply_atEveryPrime, hst t]
    refine ⟨f, funext fun t => ?_⟩
    rw [hf t, hrho, Pi.smul_apply, smul_eq_mul]
    rfl
  · rw [hBf]
    exact hol_th_atEveryPrime hFun z _

theorem lift_relator_zero_atEveryPrime (hL : ProPSurfaceGroupDuality.LinkStatement p) (hF : ProPSurfaceGroupDuality.FormStatement) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) (hB : ProPSurfaceGroupDuality.BaseStatement)
    (hFun : FunAuxiliaryStatement p) (z : PtAtEveryPrime M) {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V)
    (s : ProPSurfaceGroupDuality.Gen g n → X.F) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ) (hM : MarkSys p α β y)
    (hs : s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F)))
    (hu : ∀ t, u t = AbsoluteGrothendieck.L0.expSeriesUnit (z.β (M.ab (s t)))) : LiftAtEveryPrime p z s (ProPSurfaceGroupDuality.rho u) 0 := by
  obtain ⟨ψ, hψ, hrel, hk, -⟩ := Up.W71.Du.exists_foxMatrix_generators_splitting_atEveryPrime hL hF hC M α β y hM
  have hst : ∀ t, s t = ((Sum.elim α (Sum.elim β y) t : M.V) : X.F) := by
    intro t; rw [hs]; rcases t with i | i | i <;> rfl
  have hθu : ∀ t, iwasawaRestrictToSigmaAtEveryPrime z (ψ (Sum.elim α (Sum.elim β y) t)) = u t := by
    intro t
    rw [hψ, iwasawaRestrictToSigma_groupLike_atEveryPrime hFun, hu t, hst t]
    rfl
  obtain ⟨hρ, -⟩ := hB.1 (padicIntMvPowerSeries p M.h) (PowerSeries z.G.CC) (iwasawaRestrictToSigmaAtEveryPrime z) g n
    (ψ ∘ Sum.elim α (Sum.elim β y)) u hrel hθu
  intro r
  have q := congrArg (iwasawaRestrictToSigmaAtEveryPrime z) (hk r)
  rw [map_sum, map_zero] at q
  rw [Pi.zero_apply, ← q, hρ]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, mul_comm, ← hst t, iwasawaRestrictToSigma_apply_atEveryPrime z (M.D (s t) r)]
  rfl

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
