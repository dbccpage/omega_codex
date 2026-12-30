import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedUniformWeights.Averaging
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedUniformWeights.WeightsOccur
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly

namespace AbsoluteGrothendieck.UniformWeights.CapU
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open Classical

theorem cappedGroupUniformWeights_holds : CappedGroupUniformWeights p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hMH hZ E _ _ _ _ _ _ ρ' π a b hCap hGS hSS hH2
  obtain ⟨hπ, hs, he, hker⟩ := hCap
  obtain ⟨hfdT, ⟨Th0, hTh0⟩, -, -, -⟩ :=
    AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_main p H0 E ρ' hGS (⊤ : Subgroup E) inferInstance isOpen_univ
  have hg : 1 ≤ g := le_trans (by norm_num) hSS.1
  refine ⟨fun k => mult p (⊤ : Subgroup E) Th0 k - ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)), ?_⟩
  intro V M hVo hMo hMn hMV ψ hψ Th hTh k
  obtain ⟨hfdM, -, -, -, -⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_main p H0 E ρ' hGS M hMn hMo
  have hge := weights_zero_one_le_mult_capped p hMH hZ hg hGS hπ hs he hker Th0 hTh0 k
  have K1 := key_identity_finrank_eigenspace p hMH hZ hGS hπ hs he hker ⊤ M isOpen_univ hMo hMn le_top 1
    (fun _ _ => rfl) Th hTh k
  have K2 := key_identity_finrank_eigenspace p hMH hZ hGS hπ hs he hker V M hVo hMo hMn hMV ψ hψ Th hTh k
  have R1 := AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.weightsOnInvariantPart_holds p H0 E ρ' hGS.2.2.2.2.2 ⊤ M isOpen_univ hMo hMn le_top hfdM
    Th0 Th hTh0 hTh k
  rw [R1] at K1
  have hI : M.relIndex ⊤ = V.index * M.relIndex V := by
    rw [Subgroup.relIndex_top_right, ← Subgroup.relIndex_mul_index hMV, mul_comm]
  have hIc : (M.relIndex ⊤ : ℂ_[p]) = (V.index : ℂ_[p]) * (M.relIndex V : ℂ_[p]) := by
    exact_mod_cast hI
  have : Finite (V ⧸ M.subgroupOf V) := AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ V M hVo hMo
  have hr2 : (M.relIndex V : ℂ_[p]) ≠ 0 := by
    rw [Nat.cast_ne_zero, Subgroup.relIndex]
    exact Subgroup.index_ne_zero_of_finite
  apply Nat.cast_injective (R := ℂ_[p])
  apply mul_right_cancel₀ hr2
  rw [if_pos rfl] at K1
  by_cases hψ1 : ψ = 1
  · rw [if_pos hψ1] at K2
    rw [if_pos hψ1]
    push_cast [Nat.cast_sub hge]
    linear_combination K2 - K1 + ((mult p (⊤ : Subgroup E) Th0 k : ℂ_[p]) -
      (((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) : ℂ_[p]))) * hIc
  · rw [if_neg hψ1] at K2
    rw [if_neg hψ1]
    push_cast [Nat.cast_sub hge]
    linear_combination K2 - K1 + ((mult p (⊤ : Subgroup E) Th0 k : ℂ_[p]) -
      (((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) : ℂ_[p]))) * hIc

end
end AbsoluteGrothendieck.UniformWeights.CapU
