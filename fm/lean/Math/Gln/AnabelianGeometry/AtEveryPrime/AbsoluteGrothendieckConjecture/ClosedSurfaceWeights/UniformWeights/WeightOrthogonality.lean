import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightOrthogonality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem u0_h2_iso_atEveryPrime : WeightsOrthogonalOfSumNeOneAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hGal Ph _ _ _ _ _ _ g gen pr ρt e hL W hW g' a' b' hS hrel y y' w w'
    hy hy' hwy hwy' hww l hl hdual
  classical
  have hD0 := diffQuotientLimitZero_holds_atEveryPrime (p := p) hGal.1
  obtain ⟨H, hHo, hHH0, hHK, hrel'⟩ := hrel
  obtain ⟨H1, hH1o, hH1H0, hH1K, hG1⟩ := hGal.2.2.2.2.2 W hW
  obtain ⟨l2, hl2, hdual2⟩ := u0_h2_orthExists p hS hy'
  obtain ⟨n, c, ψ, kk, hψ, hlrep⟩ := hG1 _ (u0_h2_isHomC p hl)
  obtain ⟨n', e', ψ', kk', hψ', hyp440⟩ := hG1 _ (u0_h2_isHomC p hl2)
  have hlr : ∀ u : W, (rankOneBaseCp p).ι (l u) = ∑ i, c i * ψ i u := fun u => congrFun hlrep u
  have hl2r : ∀ u : W, (rankOneBaseCp p).ι (l2 u) = ∑ j, e' j * ψ' j u := fun u => congrFun hyp440 u
  have horth : ∀ i j, kk i + kk' j ≠ 1 → intersectionFormCp p a' b' (ψ i) (ψ' j) = 0 := fun i j h =>
    u0_h2_eigOrth p hD0 ρ hW hS hHo hHH0 hHK hrel' hH1o (hψ i) (hψ' j) h
  have key : ∀ i j, (if kk i = w' then c i * (e' j * intersectionFormCp p a' b' (ψ i) (ψ' j)) else 0) =
      (if kk' j = 1 - w' then c i * (e' j * intersectionFormCp p a' b' (ψ i) (ψ' j)) else 0) := by
    intro i j
    by_cases h1 : kk i = w' <;> by_cases h2 : kk' j = 1 - w'
    · rw [if_pos h1, if_pos h2]
    · rw [if_pos h1, if_neg h2, horth i j (by omega), mul_zero, mul_zero]
    · rw [if_neg h1, if_pos h2, horth i j (by omega), mul_zero, mul_zero]
    · rw [if_neg h1, if_neg h2]
  have hLs : ∑ i, ∑ j, (if kk i = w' then c i * (e' j * intersectionFormCp p a' b' (ψ i) (ψ' j)) else 0)
      = -(rankOneBaseCp p).ι (l y') := by
    have e1 : ∀ i, ∑ j, (if kk i = w' then c i * (e' j * intersectionFormCp p a' b' (ψ i) (ψ' j))
        else 0) = -(c i * ψ i ⟨y', hy'⟩) := by
      intro i
      by_cases h1 : kk i = w'
      · simp only [if_pos h1]
        rw [← Finset.mul_sum, ← intersectionFormCp_sum_right p a' b' (ψ i) _ e' ψ' hl2r, u0_h2_omC_anti,
          intersectionFormCp_eq_apply_of_dual p hW hS hy' hdual2 (hψ i).1, mul_neg]
      · simp only [if_neg h1, Finset.sum_const_zero]
        have : ψ i ⟨y', hy'⟩ = 0 := by
          by_contra hne
          exact h1 (hwy' H1 (kk i) (ψ i) hy' hH1o hH1H0 hH1K (hψ i) hne)
        rw [this, mul_zero, neg_zero]
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_neg_distrib,
      show (rankOneBaseCp p).ι (l y') = _ from hlr ⟨y', hy'⟩]
  have hRs : ∑ i, ∑ j, (if kk' j = 1 - w' then c i * (e' j * intersectionFormCp p a' b' (ψ i) (ψ' j))
      else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h2 : kk' j = 1 - w'
    · simp only [if_pos h2]
      have e2 : ∑ i, c i * (e' j * intersectionFormCp p a' b' (ψ i) (ψ' j)) =
          e' j * intersectionFormCp p a' b' (fun u => (rankOneBaseCp p).ι (l u)) (ψ' j) := by
        rw [intersectionFormCp_sum_left p a' b' _ _ c ψ hlr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [e2, intersectionFormCp_eq_apply_of_dual p hW hS hy hdual (hψ' j).1]
      have : ψ' j ⟨y, hy⟩ = 0 := by
        by_contra hne
        have := hwy H1 (kk' j) (ψ' j) hy hH1o hH1H0 hH1K (hψ' j) hne
        exact hww (by omega)
      rw [this, mul_zero]
    · simp only [if_neg h2, Finset.sum_const_zero]
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => key i j
  rw [hLs, hRs, neg_eq_zero] at hsum
  exact u0_h2_iota_inj p hsum

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
