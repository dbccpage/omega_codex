import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistedConjugation.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Assembly.LocalData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.SenMatrix

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W71.Ex AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.TM.OpenSubgroupModule.LocalDataAssembly₂

variable (p) in
theorem twistedConj_acts_on_character_disc : TwAOf_Cut p := by
  classical
  intro hO hFun hSec hR X M v σ h1 _
  obtain ⟨w, rfl⟩ := X.lift.2.2.2.1 v
  obtain ⟨-, hh, -, hd, hs, -⟩ := (hR X M.V M.V_open).2 M.h M.R M.f M.act M.ab M.b M.D M.U M.q M.pair M.full
    M.free M.foxDerivationMatrix M.cos
  rw [← funext M.δ_eq] at hd
  rw [← funext M.ρ_eq] at hs
  have hδ : M.δ ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := M.δ_span 1
    have := congrFun hc ⟨0, by omega⟩
    simp [h0] at this
  obtain ⟨π, J', hπ, hbij, hJ, hD⟩ := exists_twistJacobian_right_inverse M w σ h1
  have hV : ∀ y ∈ M.V, X.pr w * X.ρ σ y * (X.pr w)⁻¹ ∈ M.V := fun y hy => (h1 y).2 hy
  obtain ⟨H, hH, hle, hu0⟩ := exists_open_subgroup_act_mul_inv_mem M (X.pr w)
  have h0 : H ≤ X.H0 := hle.trans M.pair.1
  have hu : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → X.ρt τ w * w⁻¹ ∈ M.V.comap X.pr := fun τ hτ => by
    rw [Subgroup.mem_comap, pr_act_mul_inv]; exact hu0 τ hτ
  obtain ⟨U', hU', hU⟩ := exists_conjugatedAction_matrix M w hH hle hu
  have hL : Lat p (restrictToOpenSubgroup M.act H hH hle) M.N := lat_restrictToOpenSubgroup (as_lat M.toDat)
  obtain ⟨T', hS'⟩ := hO _ _ _ _ U' hL hU'
  let y : padicInertiaSubgroup p → Fin M.h → ℤ_[p] := fun τ =>
    if h : τ ∈ X.H0 then M.ab (X.ρ ⟨τ, h⟩ (X.pr w) * (X.pr w)⁻¹) else 0
  have hy : ∀ τ : X.H0, y τ = M.ab (X.ρ τ (X.pr w) * (X.pr w)⁻¹) := fun τ => dif_pos τ.2
  obtain ⟨a, ha, hT⟩ := hSec _ _ _ H y hL (cocycle_ab_act_mul_inv M _ hH hle hu0 hy)
  have hT' := (hT _ U' T' hS').2 M.U M.T M.δ (sen_res (as_sen M)) hδ
    (fun τ hτ m => differential_action_matrix_comm M w hH hle hu hU hd (τ := ⟨τ, h0 hτ⟩) hτ m)
    (fun τ hτ m hm => by
      rw [show y τ = _ from hy ⟨τ, h0 hτ⟩]
      exact action_eq_smul_conjugatedAction_on_ker M w hH hle hu hU hd (τ := ⟨τ, h0 hτ⟩) hτ m hm)
  have hF := (hFun _ _ _ _ _ _ _ _ _ _ _ _ (as_sen M) hS' σ π (twistJacobian X M w σ)
    (H ⊓ H.comap (MulAut.conj (σ : padicInertiaSubgroup p)).toMonoidHom) (hH.inter (isOpen_comap_conj _ hH)) fun τ hτ =>
      ⟨endomorphismMatrix_action_equivariant M w σ hH hle hu hV (τ := ⟨τ, h0 hτ.1⟩) hτ.1 hτ.2 hπ, by
        have e := twistJacobian_mul_action_matrix_equivariant M w σ hH hle hV (τ := ⟨τ, h0 hτ.1⟩) hτ.1 hτ.2 hU hD
        refine Eq.trans ?_ (congrArg (fun A => Matrix.map A (zA p)) e)
        rw [Matrix.map_mul]
        congr 1
        exact Matrix.ext fun i j => pushforward_coeffExtension_eq _ π _⟩).2
  have hdJ := sum_differential_mul_twistJacobian M w σ ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) π hd hV hπ
  refine ⟨π, twistJacobian X M w σ, J', y, a, _, rfl, hπ, hbij, hJ, hy,
    fun k c α K hk hc => ha k c α K hk ((weightForm_restrictToOpenSubgroup_iff _ _).2 hc), hdJ, span_twistJacobian_mulVec_relations_eq M w σ _ π hs hD, fun z hz => ?_⟩
  have hz' := hT' (((twistJacobian X M w σ).map (zA p)).mulVec z) (by
    rw [← hz]
    simp only [← hdJ, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring)
  rw [hF, add_sub_add_left_eq_sub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz',
    add_sub_cancel_left]

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
