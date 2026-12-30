import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.FoxMatrixSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.PointMapFoxDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionDuality.Duality

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X}

def iwasawaRestrictToSigma (z : Pt M) : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC :=
  (AbsoluteGrothendieck.W71.Sn.restrictionToSigmaHom z.G.io z.β).comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))

theorem iwasawaRestrictToSigma_apply (z : Pt M) (f : padicIntMvPowerSeries p M.h) : iwasawaRestrictToSigma z f = onZ z.G.io z.β f := by
  simp only [iwasawaRestrictToSigma, RingHom.comp_apply, AbsoluteGrothendieck.W71.Sn.restrictionToSigmaHom_apply]
  rfl

theorem iwasawaRestrictToSigma_groupLike (hFun : FunAuxiliaryStatement p) (z : Pt M) (a : M.B) : iwasawaRestrictToSigma z (th p a) = es (z.β a) := by
  rw [iwasawaRestrictToSigma_apply]
  exact (hFun z.G.CC z.G.io M.h z.β z.G.io_norm (Up.W71.Ch.point_beta_eq_sum_single₂ z)).2.2.2.2.2.2.2.2.1 a

theorem hol_th (hFun : FunAuxiliaryStatement p) (z : Pt M) (f : padicIntMvPowerSeries p M.h) : Hol z.β (iwasawaRestrictToSigma z f) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hon⟩ := hFun z.G.CC z.G.io M.h z.β z.G.io_norm (Up.W71.Ch.point_beta_eq_sum_single₂ z)
  rw [iwasawaRestrictToSigma_apply]
  refine (hon (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f) fun r hr => ?_).1
  rw [← AbsoluteGrothendieck.W71.Ch.rankOneBaseCp_iota_eq_zc]
  exact AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.map_padicInt_mem_tateAlgebra (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).1 hr.2.1 _

theorem exists_chain_lifts_kernel_relator (hL : ProPSurfaceGroupDuality.LinkStatement p) (hF : ProPSurfaceGroupDuality.FormStatement) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) (hB : ProPSurfaceGroupDuality.BaseStatement)
    (hFun : FunAuxiliaryStatement p) (z : Pt M) {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V)
    (s : ProPSurfaceGroupDuality.Gen g n → X.F) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ) (hM : MarkSys p α β y)
    (hs : s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F)))
    (hu : ∀ t, u t = AbsoluteGrothendieck.L0.expSeriesUnit (z.β (M.ab (s t)))) :
    ProPSurfaceGroupDuality.surfaceRelator₄ u = 1 ∧ (∀ w, ∃ h, Lift p z s h w) ∧
      (∀ h, Lift p z s h 0 → ∃ f : PowerSeries z.G.CC, h = f • ProPSurfaceGroupDuality.rho u) ∧
      ∀ a b, Hol z.β (ProPSurfaceGroupDuality.ChainToCochainMatrix u a b) := by
  obtain ⟨ψ, hψ, hrel, -, -, N, e, Φ, hN, hΦ⟩ := Up.W71.Du.exists_foxMatrix_generators_splitting hL hF hC M α β y hM
  have hst : ∀ t, s t = ((Sum.elim α (Sum.elim β y) t : M.V) : X.F) := by
    intro t; rw [hs]; rcases t with i | i | i <;> rfl
  obtain ⟨hl1, hl2⟩ := AbsoluteGrothendieck.W71.Du.baseChange_surjective_and_ker_eq_line (iwasawaRestrictToSigma z) _ _ N e Φ hN hΦ
  have hθu : ∀ t, iwasawaRestrictToSigma z (ψ (Sum.elim α (Sum.elim β y) t)) = u t := by
    intro t
    rw [hψ, iwasawaRestrictToSigma_groupLike hFun, hu t, hst t]
    rfl
  obtain ⟨hrho, -, hBf⟩ := hB.1 (padicIntMvPowerSeries p M.h) (PowerSeries z.G.CC) (iwasawaRestrictToSigma z) g n
    (ψ ∘ Sum.elim α (Sum.elim β y)) u hrel hθu
  refine ⟨?_, fun w => ?_, fun h hh => ?_, fun a b => ?_⟩
  · have e1 : u = (Units.map (iwasawaRestrictToSigma z).toMonoidHom) ∘ (ψ ∘ Sum.elim α (Sum.elim β y)) :=
      funext fun t => Units.ext (hθu t).symm
    rw [e1, AbsoluteGrothendieck.W71.Du.map_relG, hrel, map_one]
  · obtain ⟨h, hh⟩ := hl1 w
    refine ⟨h, fun r => ?_⟩
    rw [hh r]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [iwasawaRestrictToSigma_apply, hst t]
  · obtain ⟨f, hf⟩ := hl2 h fun r => by
      have := (hh r).symm
      rw [Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [iwasawaRestrictToSigma_apply, hst t]
    refine ⟨f, funext fun t => ?_⟩
    rw [hf t, hrho, Pi.smul_apply, smul_eq_mul]
    rfl
  · rw [hBf]
    exact hol_th hFun z _

theorem lift_relator_zero (hL : ProPSurfaceGroupDuality.LinkStatement p) (hF : ProPSurfaceGroupDuality.FormStatement) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) (hB : ProPSurfaceGroupDuality.BaseStatement)
    (hFun : FunAuxiliaryStatement p) (z : Pt M) {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V)
    (s : ProPSurfaceGroupDuality.Gen g n → X.F) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ) (hM : MarkSys p α β y)
    (hs : s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F)))
    (hu : ∀ t, u t = AbsoluteGrothendieck.L0.expSeriesUnit (z.β (M.ab (s t)))) : Lift p z s (ProPSurfaceGroupDuality.rho u) 0 := by
  obtain ⟨ψ, hψ, hrel, hk, -⟩ := Up.W71.Du.exists_foxMatrix_generators_splitting hL hF hC M α β y hM
  have hst : ∀ t, s t = ((Sum.elim α (Sum.elim β y) t : M.V) : X.F) := by
    intro t; rw [hs]; rcases t with i | i | i <;> rfl
  have hθu : ∀ t, iwasawaRestrictToSigma z (ψ (Sum.elim α (Sum.elim β y) t)) = u t := by
    intro t
    rw [hψ, iwasawaRestrictToSigma_groupLike hFun, hu t, hst t]
    rfl
  obtain ⟨hρ, -⟩ := hB.1 (padicIntMvPowerSeries p M.h) (PowerSeries z.G.CC) (iwasawaRestrictToSigma z) g n
    (ψ ∘ Sum.elim α (Sum.elim β y)) u hrel hθu
  intro r
  have q := congrArg (iwasawaRestrictToSigma z) (hk r)
  rw [map_sum, map_zero] at q
  rw [Pi.zero_apply, ← q, hρ]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, mul_comm, ← hst t, iwasawaRestrictToSigma_apply z (M.D (s t) r)]
  rfl

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
