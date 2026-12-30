import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistedConjugation.ConjugateAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.ConjugationDerivative

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W71.Ex AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.TransportRankOne.Tra (omv_eq_sum_smul_col dZ_sum_smul eq_sum_smul_pi_single dZ_single_one)

theorem foxDerivation_basis_eq_single {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) (r : Fin M.R) : M.D (M.b r) = Pi.single r 1 := M.foxDerivationMatrix.2.1 r

theorem foxDerivation_conj_of_mem_comap_pr {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) {u y : X.Ph} (hu : u ∈ M.V.comap X.pr) (hy : y ∈ M.V.comap X.pr) :
    M.D (u * y * u⁻¹) = th p (M.ab (X.pr u)) • M.D y - (th p (M.ab (X.pr y)) - 1) • M.D u := by
  have hF : ∀ v ∈ M.V.comap X.pr, ∀ y ∈ M.V.comap X.pr, M.D (v * y) = M.D v + th p (M.ab (X.pr v)) • M.D y :=
    M.foxDerivationMatrix.1
  have hc := mul_mem (mul_mem hu hy) (inv_mem hu)
  have e1 := hF _ hc _ hu
  have e2 := ab_map_mul_of_isHom (isHom_module_ab_comp_pr M) hc hu
  rw [inv_mul_cancel_right, ab_map_mul_of_isHom (isHom_module_ab_comp_pr M) hu hy, add_comm] at e2
  rw [inv_mul_cancel_right, hF _ hu _ hy, ← add_right_cancel e2] at e1
  funext r
  have := congrFun e1 r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at this ⊢
  linear_combination -this

section
variable {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) (w : X.Ph) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
  (hle : H ≤ M.act.G) (hu : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → X.ρt τ w * w⁻¹ ∈ M.V.comap X.pr)
  {U' : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)}
  (hU : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → ∀ y ∈ M.V.comap X.pr,
    M.D (conjugatedAction X w τ y) = auxiliaryActionDatum p (restrictToOpenSubgroup M.act H hH hle) U' τ (M.D y))
  (hd : ∀ y ∈ M.V.comap X.pr, dZ p M.δ (M.D y) = th p (M.ab (X.pr y)) - 1)
include hU

theorem action_matrix_col_eq_deriv_conjugatedAction {τ : X.H0} (hτ : (τ : padicInertiaSubgroup p) ∈ H) (r : Fin M.R) :
    (fun i => U' τ i r) = M.D (conjugatedAction X w τ (M.b r)) := by
  rw [hU τ hτ _ (M.b r).2, foxDerivation_basis_eq_single, omv_single_eq_column]

include hu hd
theorem differential_action_matrix_comm {τ : X.H0} (hτ : (τ : padicInertiaSubgroup p) ∈ H) (m : Fin M.R → padicIntMvPowerSeries p M.h) :
    dZ p M.δ (auxiliaryActionDatum p (restrictToOpenSubgroup M.act H hH hle) U' τ m) = openActionSubst p (restrictToOpenSubgroup M.act H hH hle) τ (dZ p M.δ m) := by
  rw [omv_eq_sum_smul_col, dZ_sum_smul]
  conv_rhs => rw [eq_sum_smul_pi_single m, dZ_sum_smul]
  rw [show ∀ g : Fin M.R → padicIntMvPowerSeries p M.h, openActionSubst p (restrictToOpenSubgroup M.act H hH hle) τ (∑ r, g r) =
    ∑ r, openActionSubst p (restrictToOpenSubgroup M.act H hH hle) τ (g r) from fun g => by rw [openActionSubst_eq_galoisSubstRingHom, map_sum]]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e := binomialMonomial_action_eq_openActionSubst (conjugatedAction_pair M w hH hle hu) τ hτ (M.b r).2
  rw [openActionSubst_map_mul, action_matrix_col_eq_deriv_conjugatedAction M w hH hle hU hτ, hd _ ((conjugatedAction_preserves_comap_pr M w hle hu τ hτ _).2 (M.b r).2), dZ_single_one,
    M.δ_eq]
  congr 1
  rw [openActionSubst_eq_galoisSubstRingHom] at e ⊢
  rw [map_sub, map_one, ← e]

theorem action_eq_smul_conjugatedAction_on_ker {τ : X.H0} (hτ : (τ : padicInertiaSubgroup p) ∈ H) (m : Fin M.R → padicIntMvPowerSeries p M.h) (hm : dZ p M.δ m = 0) :
    auxiliaryActionDatum p (restrictToOpenSubgroup M.act H hH hle) M.U τ m =
      th p (M.ab (X.ρ τ (X.pr w) * (X.pr w)⁻¹)) • auxiliaryActionDatum p (restrictToOpenSubgroup M.act H hH hle) U' τ m := by
  have h0 := differential_action_matrix_comm M w hH hle hu hU hd hτ m
  rw [hm, openActionSubst_map_zero, omv_eq_sum_smul_col, dZ_sum_smul] at h0
  have hc : ∀ r, (fun i => M.U τ i r) = th p (M.ab (X.pr (X.ρt τ w * w⁻¹))) • (fun i => U' τ i r) -
      dZ p M.δ (fun i => U' τ i r) • M.D (X.ρt τ w * w⁻¹) := fun r => by
    have hk := (conjugatedAction_preserves_comap_pr M w hle hu τ hτ _).2 (M.b r).2
    have e : M.D (X.ρt τ (M.b r)) = auxiliaryActionDatum p M.act M.U τ (M.D (M.b r)) := M.foxDerivationMatrix.2.2.2.2 τ (hle hτ) _ (M.b r).2
    rw [action_matrix_col_eq_deriv_conjugatedAction M w hH hle hU hτ, hd _ hk, ← foxDerivation_conj_of_mem_comap_pr M (hu τ hτ) hk, ← omv_single_eq_column M.act, ← foxDerivation_basis_eq_single, ← e,
      conjugatedAction_eq_conj_action]
    congr 1; group
  rw [omv_eq_sum_smul_col, omv_eq_sum_smul_col, ← pr_act_mul_inv]
  simp only [hc, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, h0, zero_smul, sub_zero,
    Finset.smul_sum, mul_comm]
end

theorem cocycle_ab_act_mul_inv {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) (v : X.F) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hle : H ≤ M.act.G) (hu : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → X.ρ τ v * v⁻¹ ∈ M.V)
    {y : padicInertiaSubgroup p → Fin M.h → ℤ_[p]} (hy : ∀ τ : X.H0, y τ = M.ab (X.ρ τ v * v⁻¹)) :
    Coc p (restrictToOpenSubgroup M.act H hH hle) H y := by
  have h0 : H ≤ X.H0 := hle.trans M.pair.1
  refine ⟨hH, le_rfl, ?_, fun σ hσ τ hτ => ?_⟩
  · have hc : Continuous fun τ : H => X.ρ ⟨τ, h0 τ.2⟩ v * v⁻¹ :=
      ((X.hyp.2.2.2.2.1 : Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2).comp
        ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)).mul continuous_const
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_pi fun i => (((M.pair.2.2.1 i).1.comp_continuous hc fun τ => hu _ τ.2).congr fun τ => ?_)
    exact (congrFun (hy ⟨τ, h0 τ.2⟩) i).symm
  · have e : X.ρ (⟨σ, h0 hσ⟩ * ⟨τ, h0 hτ⟩) v * v⁻¹ =
        X.ρ ⟨σ, h0 hσ⟩ (X.ρ ⟨τ, h0 hτ⟩ v * v⁻¹) * (X.ρ ⟨σ, h0 hσ⟩ v * v⁻¹) := by
      rw [map_mul, MulAut.mul_apply, map_mul, map_inv (X.ρ ⟨σ, h0 hσ⟩)]; group
    have h1 := hu ⟨τ, h0 hτ⟩ hτ
    rw [show y (σ * τ) = _ from hy (⟨σ, h0 hσ⟩ * ⟨τ, h0 hτ⟩), show y σ = _ from hy ⟨σ, h0 hσ⟩,
      show y τ = _ from hy ⟨τ, h0 hτ⟩, e,
      ab_map_mul_of_isHom M.pair.2.2.1 ((M.pair.2.1 ⟨σ, h0 hσ⟩ (hle hσ) _).2 h1) (hu _ hσ), add_comm]
    congr 1
    funext j
    rw [abelianCoords_action_eq_sum M.pair ⟨σ, h0 hσ⟩ (hle hσ) h1 j, acZ, restrictToOpenSubgroup_mat hσ]

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
