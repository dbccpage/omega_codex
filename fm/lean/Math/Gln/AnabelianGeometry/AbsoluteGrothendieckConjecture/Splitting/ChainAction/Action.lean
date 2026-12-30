import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainAction.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.SenMatrixExistence

namespace AbsoluteGrothendieck.WeightTowerSplitting.Real
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ}

variable {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {act : OpenInertiaAction p h}
  {U : padicInertiaSubgroup p → Matrix (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (padicIntMvPowerSeries p h)}

def re_E (ρ : H0 →* MulAut F) (s : ProPSurfaceGroupDuality.Gen g 0 → W) (ψ : W →* (padicIntMvPowerSeries p h)ˣ) (act : OpenInertiaAction p h)
    (U : padicInertiaSubgroup p → Matrix (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (padicIntMvPowerSeries p h)) :
    Prop :=
  ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∃ e : MulAut W, Continuous e ∧ (∀ v : W, (e v : F) = ρ σ v) ∧
    re_K s ψ e (U σ) ∧ ProPSurfaceGroupDuality.Over p s (e ∘ s) (inertiaCyclotomicCharVal p σ) (Equiv.refl (Fin 0)) (fun _ => inertiaCyclotomicCharVal p σ) Fin.elim0

theorem omv_eq_mulVec (σ : padicInertiaSubgroup p) (x : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h) :
    auxiliaryActionDatum p act U σ x = U σ *ᵥ fun r => re_sub act σ (x r) := by
  simp only [auxiliaryActionDatum, re_sub_apply]

theorem re_psi (hP : Pair p ρ W act ab) (hC : Chr p W ab ψ) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) {e : W → W}
    (he : ∀ v : W, (e v : F) = ρ σ v) (v : W) : re_sub act σ (ψ v) = ψ (e v) := by
  rw [re_sub_apply, hC.2.2, hC.2.2, he, OpenGroupFoxCalculus.binomialMonomial_action_eq_openActionSubst hP σ hσ v.2]

theorem isChainOf_galois_action (hA : isJointlyContinuousAction p H0 F ρ) (hP : Pair p ρ W act ab) (hC : Chr p W ab ψ) (hE : re_E ρ s ψ act U)
    (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) (y y' : W) (k : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h)
    (hy : (y' : F) = ρ σ y) (hk : IsChainOf₂ p s ψ y k) : IsChainOf₂ p s ψ y' (auxiliaryActionDatum p act U σ k) := by
  obtain ⟨e, he, hv, hK, -⟩ := hE σ hσ
  rw [show y' = e y from Subtype.ext (hy.trans (hv y).symm), omv_eq_mulVec]
  exact isChainOf_map_automorphism he hK _ (re_sub act (σ : padicInertiaSubgroup p)⁻¹) (re_sub_cont _ _)
    (re_sub_cancel hA hP hσ (inv_mem hσ) (mul_inv_cancel _))
    (fun v => by rw [← re_psi hP hC σ hσ hv, re_sub_cancel hA hP (inv_mem hσ) hσ (inv_mul_cancel _)]) hk

theorem re_J_act (hA : isJointlyContinuousAction p H0 F ρ) (hP : Pair p ρ W act ab) (hC : Chr p W ab ψ) (hE : re_E ρ s ψ act U)
    {N : Subgroup F} (hN : actionPreservesSubgroup p ρ act.G N) {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G)
    (z : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h)
    (hz : z ∈ Submodule.span (padicIntMvPowerSeries p h) {k | ∃ y : W, (y : F) ∈ N ∧ IsChainOf₂ p s ψ y k}) :
    auxiliaryActionDatum p act U σ z ∈ Submodule.span (padicIntMvPowerSeries p h) {k | ∃ y : W, (y : F) ∈ N ∧ IsChainOf₂ p s ψ y k} := by
  induction hz using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨y, hy, hk⟩ := hk
    exact Submodule.subset_span ⟨⟨ρ ⟨σ, hP.1 hσ⟩ y, (hP.2.1 ⟨σ, hP.1 hσ⟩ hσ y).2 y.2⟩,
      (hN ⟨σ, hP.1 hσ⟩ hσ y).2 hy, isChainOf_galois_action hA hP hC hE ⟨σ, hP.1 hσ⟩ hσ y _ k rfl hk⟩
  | zero =>
    rw [omv_eq_mulVec]
    simp only [Pi.zero_apply, map_zero]
    rw [show (fun _ : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) => (0 : padicIntMvPowerSeries p h)) = 0 from rfl, mulVec_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [omv_eq_mulVec] at hx hy ⊢
    rw [show (fun r => re_sub act σ ((x + y) r)) = (fun r => re_sub act σ (x r)) + fun r => re_sub act σ (y r) from
      funext fun r => map_add _ _ _, mulVec_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [omv_eq_mulVec] at hx ⊢
    rw [show (fun r => re_sub act σ ((c • x) r)) = re_sub act σ c • fun r => re_sub act σ (x r) from
      funext fun r => map_mul _ _ _, mulVec_smul]
    exact Submodule.smul_mem _ _ hx

theorem re_act (hF : ProP p F) (hW : IsOpen (W : Set F)) (hS : Sys p W g s) (hA : isJointlyContinuousAction p H0 F ρ)
    (hP : Pair p ρ W act ab) (hC : Chr p W ab ψ) (hE : re_E ρ s ψ act U) {N : Subgroup F}
    (hN : actionPreservesSubgroup p ρ act.G N) {Nm : Matrix (Fin h) (Fin h) ℂ_[p]} (hL : OpenSubgroupModule.Lat p act Nm) (hU : IsContinuousMatrixCocycle p act U)
    (hρ : ∀ σ ∈ act.G, auxiliaryActionDatum p act U σ (fun r => ProPSurfaceGroupDuality.rho (ψ ∘ s) ((eG g).symm r)) =
      (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) : padicIntMvPowerSeries p h) • fun r => ProPSurfaceGroupDuality.rho (ψ ∘ s) ((eG g).symm r)) :
    ∃ T, (al p s ab ψ N).Act0 act U Nm T := by
  obtain ⟨T, hT⟩ := OpenSubgroupModule.Sen.exists_sen_matrix p h _ act Nm U hL hU
  refine ⟨T, hT, fun σ hσ (x : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h) => ?_, hρ,
    fun σ hσ (v : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h) (w : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h)
      hv hw => ?_, fun ζ hζ => ?_,
    fun σ hσ z hz => re_J_act hA hP hC hE hN hσ z hz⟩
  · obtain ⟨e, -, hv, hK, -⟩ := hE ⟨σ, hP.1 hσ⟩ hσ
    have := re_d_map (M := U σ) hC hK (re_sub act σ) (re_psi hP hC ⟨σ, hP.1 hσ⟩ hσ hv) x
    rw [← omv_eq_mulVec, re_sub_apply] at this
    exact this
  · obtain ⟨e, he, hv', hK, hO⟩ := hE ⟨σ, hP.1 hσ⟩ hσ
    have := re_b_eqv (M := U σ) hF hW hS hC he hK (Units.isUnit _) hO (re_sub act σ) (re_psi hP hC ⟨σ, hP.1 hσ⟩ hσ hv')
      (re_sub_inv act σ) N v w hv hw
    rw [← omv_eq_mulVec, ← omv_eq_mulVec, re_sub_apply] at this
    exact (re_b N _ _).trans (this.trans (congrArg
      (fun x : padicIntMvPowerSeries p h => MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * openActionSubst p act σ x) (re_b N v w).symm))
  · obtain ⟨H, ho, hle, hH⟩ := re_lev hA hP hζ
    refine ⟨H, ho, hle, fun σ hσ v w hv hw => ?_⟩
    obtain ⟨e, he, hv', hK, hO⟩ := hE ⟨σ, hP.1 (hle hσ)⟩ (hle hσ)
    exact eval_formMatrix_equivariant hF hW hS hC he hK (Units.isUnit _) hO hζ
      (fun y => by rw [hC.2.2, hC.2.2, hv', hH ⟨σ, hP.1 (hle hσ)⟩ hσ y y.2]) v w hv hw

end
end AbsoluteGrothendieck.WeightTowerSplitting.Real
