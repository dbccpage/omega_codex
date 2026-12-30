import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixDefs

namespace AbsoluteGrothendieck.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorRankOne.Stmt
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def rowCombinationLin {h h' : ℕ} (M : Fin h' → Fin h → ℤ_[p]) : padicRationalSpace p h' →ₗ[ℚ_[p]] padicRationalSpace p h where
  toFun := vM p M
  map_add' x y := by
    funext k
    simp only [vM, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext k
    simp only [vM, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {V V' : Subgroup F} {h h' : ℕ} {act : OpenInertiaAction p h} {act' : OpenInertiaAction p h'}
  {ab : F → Fin h → ℤ_[p]} {ab' : F → Fin h' → ℤ_[p]}

theorem vM_ab_eq_of_mem (M : Fin h' → Fin h → ℤ_[p]) (hπ : ∀ v ∈ V', ab v = ∑ k, ab' v k • M k) {w : F}
    (hw : w ∈ V') : vM p M (fun k => ((ab' w k : ℤ_[p]) : ℚ_[p])) = fun j => ((ab w j : ℤ_[p]) : ℚ_[p]) := by
  funext j
  rw [hπ w hw, Finset.sum_apply]
  simp only [vM, Pi.smul_apply, smul_eq_mul, PadicInt.coe_sum, PadicInt.coe_mul]

theorem itw_refl_of_le (hP : Pair p ρ V act ab) (hP' : Pair p ρ V' act' ab') (hle : V' ≤ V)
    (M : Fin h' → Fin h → ℤ_[p]) (hπ : ∀ v ∈ V', ab v = ∑ k, ab' v k • M k) :
    IntertwinesAlong₂ p act' act (MulEquiv.refl _) M (act.G ⊓ act'.G) := by
  refine ⟨by rw [Subgroup.coe_inf]; exact act.G_open.inter act'.G_open, fun τ hτ => ⟨hτ.2, hτ.1, ?_⟩⟩
  have hτ1 : τ ∈ act.G := hτ.1
  have hτ2 : τ ∈ act'.G := hτ.2
  have key : ∀ i, act τ (vM p M (Pi.single i 1)) = vM p M (act' τ (Pi.single i 1)) := by
    intro i
    obtain ⟨v, hv, hvi⟩ := hP'.2.2.2.1 (Pi.single i 1)
    have hs : (Pi.single i 1 : padicRationalSpace p h') = fun k => ((ab' v k : ℤ_[p]) : ℚ_[p]) := by
      rw [hvi, coe_pi_single_one]
    have hyV : ρ ⟨τ, hP'.1 hτ2⟩ v ∈ V' := (hP'.2.1 ⟨τ, hP'.1 hτ2⟩ hτ2 v).2 hv
    rw [hs, vM_ab_eq_of_mem M hπ hv]
    have e1 : act τ (fun j => ((ab v j : ℤ_[p]) : ℚ_[p])) =
        fun j => ((ab (ρ ⟨τ, hP.1 hτ1⟩ v) j : ℤ_[p]) : ℚ_[p]) := by
      funext j
      exact (hP.2.2.2.2 ⟨τ, hP.1 hτ1⟩ hτ1 v (hle hv) j).symm
    have e2 : act' τ (fun k => ((ab' v k : ℤ_[p]) : ℚ_[p])) =
        fun k => ((ab' (ρ ⟨τ, hP'.1 hτ2⟩ v) k : ℤ_[p]) : ℚ_[p]) := by
      funext k
      exact (hP'.2.2.2.2 ⟨τ, hP'.1 hτ2⟩ hτ2 v hv k).symm
    rw [e1, e2, vM_ab_eq_of_mem M hπ hyV]
  intro a
  have ha : a = ∑ i, a i • (Pi.single i 1 : padicRationalSpace p h') := by
    conv_lhs => rw [← Finset.univ_sum_single a]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext j
    by_cases hj : j = i <;> simp [hj]
  show act τ (rowCombinationLin M a) = rowCombinationLin M (act' τ a)
  rw [ha, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, map_smul, map_smul]
  exact congrArg _ (key i)
end

end
end AbsoluteGrothendieck.W72.Fox
