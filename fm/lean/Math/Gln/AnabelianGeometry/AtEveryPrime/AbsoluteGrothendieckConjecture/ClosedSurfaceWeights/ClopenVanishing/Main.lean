import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.ClopenVanishing.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.ClopenVanishing
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem gc_ind_zero_atEveryPrime {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hG : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) (j : ℕ) (Q : Dist p F) (hj : 1 ≤ j)
    (hQ : IsMomentDistribution p ρ j Q) (N : Subgroup F) (hNn : N.Normal) (hNo : IsOpen (N : Set F)) (d : F)
    (g : LocallyConstant F ℂ_[p]) (hg : IsInd p g {x | d⁻¹ * x ∈ N})
    (hZ : ∀ n ∈ N, d * n ∉ GaloisEigenclassElements p ρ) : Q g = 0 := by
  rw [hQ N hNn hNo d g hg]
  obtain ⟨Th, c, hTh, hc⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.Top.senConjOperatorsExist_holds₂_atEveryPrime p H0 F ρ hG N hNn hNo d
  have h := (AbsoluteGrothendieck.SenOperatorFreeProP.Top.galoisTheoryStatement_holds_atEveryPrime p H0 F ρ hG N hNn hNo j d _ _ hj
    (AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.senOp_spec_of_exists p ⟨Th, hTh⟩) (AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.conjOp_spec_of_exists p ⟨c, hc⟩) hZ).2
  unfold cosetMoment
  rw [h, mul_zero]

theorem gc_main_atEveryPrime : GaloisMomentDistributionClopenVanishingAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hG j Q hj hQ f hf
  obtain ⟨N, hNo, hNn, hfN⟩ := AbsoluteGrothendieck.SecondMomentModules.T1.locallyConstantFactorsThroughCosets_holds p F f
  have : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  let : Fintype (F ⧸ N) := Fintype.ofFinite _
  obtain ⟨r, hmk⟩ : ∃ r : F ⧸ N → F, ∀ g, ((r g : F) : F ⧸ N) = g :=
    ⟨fun g => Quotient.out g, fun g => QuotientGroup.out_eq' g⟩
  have hNc : IsClopen (N : Set F) := ⟨Subgroup.isClosed_of_isOpen N hNo, hNo⟩
  have hS : ∀ a : F, IsClopen {x | a⁻¹ * x ∈ N} := fun a =>
    hNc.preimage (continuous_const.mul continuous_id)
  let e : F → LocallyConstant F ℂ_[p] := fun a => LocallyConstant.charFn ℂ_[p] (hS a)
  have hex : ∀ a x, e a x = if a⁻¹ * x ∈ N then 1 else 0 := by
    intro a x
    simp only [e, LocallyConstant.coe_charFn, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hInd : ∀ a, IsInd p (e a) {x | a⁻¹ * x ∈ N} := by
    intro a x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [hex]; exact if_pos hx
    · rw [hex]; exact if_neg hx
  have hdec : f = ∑ g, f (r g) • e (r g) := by
    ext x
    rw [AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport.locallyConstant_sum_smul_apply₃, Finset.sum_eq_single ((x : F ⧸ N))]
    · have hmem : (r (x : F ⧸ N))⁻¹ * x ∈ N := QuotientGroup.eq.mp (hmk _)
      rw [hex, if_pos hmem, mul_one]
      exact (hfN _ _ hmem).symm
    · intro g _ hg
      rw [hex, if_neg, mul_zero]
      intro hmem
      exact hg ((hmk g).symm.trans (QuotientGroup.eq.mpr hmem))
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdec, map_sum]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [map_smul, smul_eq_mul]
  by_cases h0 : f (r g) = 0
  · rw [h0, zero_mul]
  · rw [gc_ind_zero_atEveryPrime p ρ hG j Q hj hQ N hNn hNo (r g) _ (hInd _) ?_, mul_zero]
    intro n hn hZ
    apply h0
    rw [hfN (r g) (r g * n) (by rw [inv_mul_cancel_left]; exact hn)]
    exact hf _ hZ

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.ClopenVanishing
