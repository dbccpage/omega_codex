import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.Lifts
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.FoxMatrixSurjective

namespace AbsoluteGrothendieck.W71.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem beta_lin_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a : M.B) :
    z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1) := by
  have hs : ∀ i j, form (z.c j) (Pi.single i (1 : ℤ_[p])) = z.c j i := by
    intro i j
    unfold form
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
    simp
  unfold PtAtEveryPrime.β
  simp only [hs]
  unfold form
  simp only [map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def restrictToSigmaHomAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC :=
  (AbsoluteGrothendieck.W71.Sn.restrictionToSigmaHom z.G.io z.β).comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))

theorem restrictToSigmaHom_apply_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (f : padicIntMvPowerSeries p M.h) : restrictToSigmaHomAtEveryPrime z f = onZ z.G.io z.β f := by
  simp only [restrictToSigmaHomAtEveryPrime, RingHom.comp_apply, AbsoluteGrothendieck.W71.Sn.restrictionToSigmaHom_apply]
  rfl

theorem restrictToSigmaHom_th_atEveryPrime (hFun : FunAuxiliaryStatement p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a : M.B) :
    restrictToSigmaHomAtEveryPrime z (th p a) = es (z.β a) := by
  rw [restrictToSigmaHom_apply_atEveryPrime]
  exact (hFun z.G.CC z.G.io M.h z.β z.G.io_norm (beta_lin_atEveryPrime z)).2.2.2.2.2.2.2.2.1 a

theorem exists_lift_and_lift_zero_eq_smul_rho_atEveryPrime (hL : ProPSurfaceGroupDuality.LinkStatement p) (hF : ProPSurfaceGroupDuality.FormStatement) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) (hB : ProPSurfaceGroupDuality.BaseStatement)
    (hFun : FunAuxiliaryStatement p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V)
    (s : ProPSurfaceGroupDuality.Gen g n → X.F) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ) (hM : MarkSys p α β y)
    (hs : s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F)))
    (hu : ∀ t, u t = expSeriesUnit (z.β (M.ab (s t)))) :
    (∀ w, ∃ h, LiftAtEveryPrime p z s h w) ∧ (∀ h, LiftAtEveryPrime p z s h 0 → ∃ f : PowerSeries z.G.CC, h = f • ProPSurfaceGroupDuality.rho u) := by
  obtain ⟨ψ, hψ, hrel, N, e, Φ, hN, hΦ⟩ := foxMatrix_splitting_identity_atEveryPrime hL hF hC M α β y hM
  have hst : ∀ t, s t = ((Sum.elim α (Sum.elim β y) t : M.V) : X.F) := by
    intro t; rw [hs]; rcases t with i | i | i <;> rfl
  obtain ⟨hl1, hl2⟩ := baseChange_surjective_and_ker_eq_line (restrictToSigmaHomAtEveryPrime z) _ _ N e Φ hN hΦ
  have hθu : ∀ t, restrictToSigmaHomAtEveryPrime z (ψ (Sum.elim α (Sum.elim β y) t)) = u t := by
    intro t
    rw [hψ, restrictToSigmaHom_th_atEveryPrime hFun, hu t, hst t]
    rfl
  have hrho := (hB.1 (padicIntMvPowerSeries p M.h) (PowerSeries z.G.CC) (restrictToSigmaHomAtEveryPrime z) g n (ψ ∘ Sum.elim α (Sum.elim β y)) u hrel
    hθu).1
  refine ⟨fun w => ?_, fun h hh => ?_⟩
  · obtain ⟨h, hh⟩ := hl1 w
    refine ⟨h, fun r => ?_⟩
    rw [hh r]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [restrictToSigmaHom_apply_atEveryPrime, hst t]
  · obtain ⟨f, hf⟩ := hl2 h fun r => by
      have := (hh r).symm
      rw [Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [restrictToSigmaHom_apply_atEveryPrime, hst t]
    refine ⟨f, funext fun t => ?_⟩
    rw [hf t, hrho, Pi.smul_apply, smul_eq_mul]
    rfl

end

end AbsoluteGrothendieck.W71.Du
