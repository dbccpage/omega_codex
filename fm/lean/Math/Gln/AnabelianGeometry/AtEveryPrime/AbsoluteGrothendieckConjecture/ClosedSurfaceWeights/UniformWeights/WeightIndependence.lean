import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightIndependence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem u0_wt_cons_atEveryPrime : weightIndependentOfSubgroupAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hGal Ph _ _ _ _ _ _ g gen pr ρt e hL d hW hPrim
  classical
  obtain ⟨V0, hV0o, hdV0, hV0⟩ := hPrim
  obtain ⟨l, hl, hld⟩ := hV0 V0 hV0o hdV0 le_rfl
  obtain ⟨Hg, hHgo, hyp179, hHgK, hG1⟩ := hGal.2.2.2.2.2 V0 hV0o
  obtain ⟨n, c, ψ, kk, hψ, hrep⟩ := hG1 _ (u0_h2_isHomC p hl)
  have hsum : ∑ i, c i * ψ i ⟨d, hdV0⟩ ≠ 0 := by
    intro h0
    have := congrFun hrep ⟨d, hdV0⟩
    have h1 : (rankOneBaseCp p).ι (l d) = ∑ i, c i * ψ i ⟨d, hdV0⟩ := this
    exact hld (u0_h2_iota_inj p (h1.trans h0))
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hψd : ψ i ⟨d, hdV0⟩ ≠ 0 := fun h => hi (by rw [h, mul_zero])
  refine ⟨kk i, fun V hV hdV H k φ hy hH hHH0 hHK hφ h0 => ?_⟩
  have hWo : IsOpen ((V ⊓ V0 : Subgroup F) : Set F) := by
    rw [Subgroup.coe_inf]; exact hV.inter hV0o
  have hdW : d ∈ V ⊓ V0 := Subgroup.mem_inf.2 ⟨hdV, hdV0⟩
  obtain ⟨w', hw'⟩ := hW (V ⊓ V0) hWo hdW
  have hHo : IsOpen ((H ⊓ Hg : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter hHgo
  have hle : H ⊓ Hg ≤ H0 := le_trans inf_le_left hHH0
  have hK := u0_wt_keepsInf p ρ hHK hHgK
  have e1 := hw' (H ⊓ Hg) k _ hdW hHo hle hK
    (u0_wt_resEig p ρ (inf_le_left : V ⊓ V0 ≤ V) inf_le_left hφ) h0
  have e2 := hw' (H ⊓ Hg) (kk i) _ hdW hHo hle hK
    (u0_wt_resEig p ρ (inf_le_right : V ⊓ V0 ≤ V0) inf_le_right (hψ i)) hψd
  rw [e1, e2]

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
