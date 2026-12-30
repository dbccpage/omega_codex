import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.GenusStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly.WeightZero

namespace AbsoluteGrothendieck.UniformWeights.DemushkinWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem NV_le_self {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (V : Subgroup F) : TowerIntersection p ρ V ≤ V := by
  intro y hy
  have := Subgroup.mem_iInf.1 hy 0
  simpa [tow] using this

theorem eq_zero_of_lt_zero_of_neg_eq_zero {s : ℤ → ℕ} (hf : {k | s k ≠ 0}.Finite) (h : UniformWeightSurfaceGroups.neg s = 0) :
    ∀ k : ℤ, k < 0 → s k = 0 := by
  intro k hk
  by_contra hs
  have hsupp : (Function.support fun j : ℤ => if j < 0 then s j else 0).Finite := by
    refine hf.subset ?_
    intro j hj
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hj
    exact hj.2
  have h1 := single_le_finsum k hsupp (fun j => Nat.zero_le _)
  simp only [if_pos hk] at h1
  unfold UniformWeightSurfaceGroups.neg at h
  omega

theorem finalReductionOfTower_of_surfaceQuotientGenus : DemushkinSurfaceQuotientGenus p → Core_Cut p → AuxiliaryStatement₂ p → Nrm_Cut p → FinalReductionOfTower p := by
  intro hD hC hTI hN hSub hSym hTow H0 F _ _ _ _ _ _ ρ g a b s hH hNN hDem k hk
  have hG := hH.1
  obtain ⟨hSQ, hHQ⟩ := hD hSub hSym hTow H0 F ρ g a b s hH hNN hDem
  obtain ⟨hfin, -, -, h0, hg⟩ := hSym H0 F ρ g a b s hH
  have hle := hC hTI hN hG.1 F g (s 0) a b (TowerIntersection p ρ) hG.2.2.1 hH.2.1 h0
    (fun V hV => ⟨(hTow H0 F ρ g a b s hH V hV).2.1, NV_le_self p ρ V,
      fun t ht y hy => Subgroup.mem_iInf.2 fun i =>
        ((hTow H0 F ρ g a b s hH V hV).1 i).2.2.1 t ht y (Subgroup.mem_iInf.1 hy i), hSQ V hV⟩)
    (fun W V hW hV hWV => ⟨((hTow H0 F ρ g a b s hH W hW).2.2.2 V hV hWV).2.1, hHQ W V hW hV hWV⟩)
  exact eq_zero_of_lt_zero_of_neg_eq_zero hfin (by omega) k hk

theorem senWeightsExistOfParts_of_finalReductionOfTower : FinalReductionOfTower p → SenWeightsExistOfParts p := by
  intro hL hSub hSym hTow hT hDA H0 F _ _ _ _ _ _ ρ g a b s hH hJ
  have hNN : NoNeg p ρ := hT H0 F ρ g a b hH.1 hH.2.1 hH.2.2.1 s hH.2.2.2 hJ
  have hneg : ∀ k : ℤ, k < 0 → s k = 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨k, hk, hs⟩ := hc
    exact hs (hL hSub hSym hTow H0 F ρ g a b s hH hNN (hDA H0 F ρ g a b s hH hNN ⟨k, hk, hs⟩) k hk)
  obtain ⟨-, hsym, -⟩ := hSym H0 F ρ g a b s hH
  refine AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.weights_zero_one_of_uniform p hH.1 hH.2.2.2 fun k h0 h1 => ?_
  rcases lt_or_gt_of_ne h0 with h | h
  · exact hneg k h
  · rw [hsym k]; exact hneg _ (by omega)

end
end AbsoluteGrothendieck.UniformWeights.DemushkinWeights
