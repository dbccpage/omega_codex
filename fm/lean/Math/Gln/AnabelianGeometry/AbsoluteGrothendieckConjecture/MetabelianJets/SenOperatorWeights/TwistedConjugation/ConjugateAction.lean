import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistedConjugation.JacobianMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.FreeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.RestrictedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Main

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W71.Ex AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def conjugatedAction (X : SurfaceGroupLiftData p) (w : X.Ph) : X.H0 →* MulAut X.Ph :=
  (MulAut.conj (MulAut.conj w)).toMonoidHom.comp X.ρt

theorem conjugatedAction_apply (X : SurfaceGroupLiftData p) (w : X.Ph) (τ : X.H0) (y : X.Ph) :
    conjugatedAction X w τ y = w * X.ρt τ (w⁻¹ * y * w) * w⁻¹ := rfl

theorem conjugatedAction_eq_conj_action (X : SurfaceGroupLiftData p) (w : X.Ph) (τ : X.H0) (y : X.Ph) :
    conjugatedAction X w τ y = (X.ρt τ w * w⁻¹)⁻¹ * X.ρt τ y * (X.ρt τ w * w⁻¹) := by
  rw [conjugatedAction_apply, map_mul, map_mul, map_inv (X.ρt τ)]; group

theorem conjugatedAction_isAction (X : SurfaceGroupLiftData p) (w : X.Ph) : isJointlyContinuousAction p X.H0 X.Ph (conjugatedAction X w) := by
  have h : Continuous fun q : X.H0 × X.Ph => X.ρt q.1 q.2 := X.lift.2.2.2.2.2.2.1
  have h2 : Continuous fun q : X.H0 × X.Ph => (q.1, w⁻¹ * q.2 * w) :=
    continuous_fst.prodMk ((continuous_const.mul continuous_snd).mul continuous_const)
  exact (continuous_const.mul (h.comp h2)).mul continuous_const

theorem conjugatedAction_conj_liftTwistedConj (X : SurfaceGroupLiftData p) (w : X.Ph) (σ τ : X.H0) (y : X.Ph) :
    conjugatedAction X w (σ * τ * σ⁻¹) (liftTwistedConj X w σ y) = liftTwistedConj X w σ (X.ρt τ y) := by
  rw [conjugatedAction_apply, liftTwistedConj, liftTwistedConj, show w⁻¹ * (w * X.ρt σ y * w⁻¹) * w = X.ρt σ y by group,
    ← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, MulAut.mul_apply]

theorem pr_act_mul_inv (X : SurfaceGroupLiftData p) (w : X.Ph) (τ : X.H0) :
    X.pr (X.ρt τ w * w⁻¹) = X.ρ τ (X.pr w) * (X.pr w)⁻¹ := by
  rw [map_mul, map_inv X.pr, X.lift.2.2.2.2.2.2.2.1]

theorem exists_open_subgroup_act_mul_inv_mem {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) (v : X.F) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
    H ≤ M.act.G ∧ ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → X.ρ τ v * v⁻¹ ∈ M.V := by
  have hk := M.pair.2.1
  let K : Subgroup X.H0 :=
    { carrier := {τ | (τ : padicInertiaSubgroup p) ∈ M.act.G ∧ X.ρ τ v * v⁻¹ ∈ M.V}
      one_mem' := ⟨M.act.G.one_mem, by
        rw [map_one, MulAut.one_apply, mul_inv_cancel]; exact M.V.one_mem⟩
      mul_mem' := by
        rintro a b ⟨ha, ha2⟩ ⟨hb, hb2⟩
        refine ⟨M.act.G.mul_mem ha hb, ?_⟩
        have := M.V.mul_mem ((hk a ha _).2 hb2) ha2
        rw [map_mul, map_inv (X.ρ a), mul_assoc, inv_mul_cancel_left] at this
        rwa [map_mul, MulAut.mul_apply]
      inv_mem' := by
        rintro a ⟨ha, ha2⟩
        refine ⟨M.act.G.inv_mem ha, (hk a ha _).1 ?_⟩
        rw [map_mul, map_inv (X.ρ a), ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
        simpa using M.V.inv_mem ha2 }
  have hc : Continuous fun τ : X.H0 => X.ρ τ v * v⁻¹ :=
    ((X.hyp.2.2.2.2.1 : Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2).comp
      (continuous_id.prodMk continuous_const)).mul continuous_const
  have hK : IsOpen (K : Set X.H0) :=
    (M.act.G_open.preimage continuous_subtype_val).inter (M.V_open.preimage hc)
  refine ⟨K.map X.H0.subtype, X.hyp.2.1.isOpenMap_subtype_val _ hK, ?_, ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩; exact hτ.1
  · rintro τ ⟨τ', hτ, e⟩
    rw [← Subtype.ext e]; exact hτ.2

section
variable {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) (w : X.Ph) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
  (hle : H ≤ M.act.G) (hu : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → X.ρt τ w * w⁻¹ ∈ M.V.comap X.pr)
include hle

theorem act_mem_comap_pr_iff {τ : X.H0} (hτ : (τ : padicInertiaSubgroup p) ∈ H) (y : X.Ph) :
    X.ρt τ y ∈ M.V.comap X.pr ↔ y ∈ M.V.comap X.pr := by
  rw [Subgroup.mem_comap, Subgroup.mem_comap, X.lift.2.2.2.2.2.2.2.1]
  exact M.pair.2.1 τ (hle hτ) _

include hu
theorem conjugatedAction_preserves_comap_pr : actionPreservesSubgroup p (conjugatedAction X w) H (M.V.comap X.pr) := fun τ hτ y => by
  rw [conjugatedAction_eq_conj_action, Subgroup.mul_mem_cancel_right _ (hu τ hτ),
    Subgroup.mul_mem_cancel_left _ (Subgroup.inv_mem _ (hu τ hτ)), act_mem_comap_pr_iff M hle hτ]

theorem conjugatedAction_pair : Pair p (conjugatedAction X w) (M.V.comap X.pr) (restrictToOpenSubgroup M.act H hH hle) fun y => M.ab (X.pr y) := by
  refine ⟨hle.trans M.pair.1, conjugatedAction_preserves_comap_pr M w hle hu, isHom_module_ab_comp_pr M, fun a => ?_, fun τ hτ y hy i => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := M.pair.2.2.2.1 a
    obtain ⟨y, rfl⟩ := X.lift.2.2.2.1 z
    exact ⟨y, hz, rfl⟩
  · have hτ' : (τ : padicInertiaSubgroup p) ∈ H := hτ
    have h1 := hu τ hτ'
    have h2 := (act_mem_comap_pr_iff M hle hτ' y).2 hy
    have e : M.ab (X.pr (conjugatedAction X w τ y)) = M.ab (X.pr (X.ρt τ y)) := by
      have e1 := ab_map_mul_of_isHom (isHom_module_ab_comp_pr M) h1 ((conjugatedAction_preserves_comap_pr M w hle hu τ hτ' y).2 hy)
      have e2 := ab_map_mul_of_isHom (isHom_module_ab_comp_pr M) h2 h1
      rw [show X.ρt τ w * w⁻¹ * conjugatedAction X w τ y = X.ρt τ y * (X.ρt τ w * w⁻¹) by rw [conjugatedAction_eq_conj_action]; group, e2,
        add_comm] at e1
      exact (add_left_cancel e1).symm
    show ((M.ab (X.pr (conjugatedAction X w τ y)) i : ℤ_[p]) : ℚ_[p]) = _
    rw [e, X.lift.2.2.2.2.2.2.2.1, restrictToOpenSubgroup_mem hτ']
    exact M.pair.2.2.2.2 τ (hle hτ') _ hy i

theorem exists_conjugatedAction_matrix : ∃ U' : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h),
    IsContinuousMatrixCocycle p (restrictToOpenSubgroup M.act H hH hle) U' ∧ ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → ∀ y ∈ M.V.comap X.pr,
      M.D (conjugatedAction X w τ y) = auxiliaryActionDatum p (restrictToOpenSubgroup M.act H hH hle) U' τ (M.D y) := by
  obtain ⟨D', U', hF', hU'⟩ := foxDerivationExists_holds p X.H0 X.Ph (conjugatedAction X w) X.lift.1 (conjugatedAction_isAction X w) _ _
    (AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel.isOpen_comap_pr X M.V_open) M.R 0 M.b Fin.elim0
    ⟨le_rfl, M.free, fun k => k.elim0, fun y hy hn => absurd hy hn⟩ M.h _ _ (conjugatedAction_pair M w hH hle hu)
    (conjugatedAction_preserves_comap_pr M w hle hu)
  have hF := M.foxDerivationMatrix
  have e : ∀ y ∈ M.V.comap X.pr, M.D y = D' y := fun y hy => funext fun l =>
    crossedMap_ext_of_basis (p := p) (h := M.h) M.free (a := fun v : M.V.comap X.pr => M.ab (X.pr v))
      (fun v u => ab_map_mul_of_isHom (isHom_module_ab_comp_pr M) v.2 u.2) (AbsoluteGrothendieck.TransportRankOne.Tra.isLocallyConstant_toZModPow_of_isHom₂ (isHom_module_ab_comp_pr M))
      (E1 := fun v : M.V.comap X.pr => M.D v l) (E2 := fun v : M.V.comap X.pr => D' v l)
      (fun v u => congrFun (hF.1 _ v.2 _ u.2) l) (fun v u => congrFun (hF'.1 _ v.2 _ u.2) l)
      (fun k => hF.2.2.2.1 k l) (fun k => hF'.2.2.2.1 k l)
      (fun r => congrFun ((hF.2.1 r).trans (hF'.2.1 r).symm) l) ⟨y, hy⟩
  refine ⟨U', hU', fun τ hτ y hy => ?_⟩
  rw [e _ ((conjugatedAction_preserves_comap_pr M w hle hu τ hτ y).2 hy), e y hy]
  exact hF'.2.2.2.2 τ hτ y hy
end

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
