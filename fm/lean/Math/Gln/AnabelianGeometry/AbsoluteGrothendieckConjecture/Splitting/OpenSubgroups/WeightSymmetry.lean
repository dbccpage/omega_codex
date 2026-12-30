import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.WeightZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly.WeightZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightDuality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.SenOperatorDiagonalisable
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank

namespace AbsoluteGrothendieck.WeightTowerSplitting.Sub
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.SenWeightsSurfaceGroups AbsoluteGrothendieck.UniformWeightSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem finsum_eq_two_mul_of_symmetric (s : ℤ → ℕ) (hfin : {k | s k ≠ 0}.Finite) (hsym : ∀ k, s k = s (1 - k)) :
    (∑ᶠ k, s k) = 2 * (s 0 + neg s) := by
  classical
  have hA : (Function.support fun k : ℤ => if k ≤ 0 then s k else 0).Finite :=
    hfin.subset fun k hk => by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
      exact hk.2
  have hB : (Function.support fun k : ℤ => if 0 < k then s k else 0).Finite :=
    hfin.subset fun k hk => by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
      exact hk.2
  have hN : (Function.support fun k : ℤ => if k < 0 then s k else 0).Finite :=
    hfin.subset fun k hk => by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
      exact hk.2
  have hZ : (Function.support fun k : ℤ => if k = 0 then s 0 else 0).Finite :=
    (Set.finite_singleton (0 : ℤ)).subset fun k hk => by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
      exact hk.1
  have e1 : (∑ᶠ k, s k) = (∑ᶠ k : ℤ, if k ≤ 0 then s k else 0) + ∑ᶠ k : ℤ, if 0 < k then s k else 0 := by
    rw [← finsum_add_distrib hA hB]
    refine finsum_congr fun k => ?_
    by_cases h : k ≤ 0
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  have e2 : (∑ᶠ k : ℤ, if 0 < k then s k else 0) = ∑ᶠ k : ℤ, if k ≤ 0 then s k else 0 := by
    rw [← finsum_comp_equiv (Equiv.subLeft (1 : ℤ))]
    refine finsum_congr fun k => ?_
    simp only [Equiv.subLeft_apply]
    by_cases h : k ≤ 0
    · rw [if_pos (by omega), if_pos h, ← hsym]
    · rw [if_neg (by omega), if_neg h]
  have e3 : (∑ᶠ k : ℤ, if k ≤ 0 then s k else 0) = s 0 + neg s := by
    unfold neg
    have hz0 : (∑ᶠ k : ℤ, if k = 0 then s 0 else 0) = s 0 := by
      rw [finsum_eq_single _ 0 (fun k hk => if_neg hk)]; simp
    rw [← hz0, ← finsum_add_distrib hZ hN]
    refine finsum_congr fun k => ?_
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h : k < 0
      · rw [if_pos (by omega), if_neg h0, if_pos h, zero_add]
      · rw [if_neg (by omega), if_neg h0, if_neg h]
  rw [e1, e2, e3]
  ring

theorem weightSetSymmetric_of_uniform_weights : SymAuxiliaryStatement p := by
  intro H0 F _ _ _ _ _ _ ρ g a b s hH
  obtain ⟨hG, hS, hH2, hU⟩ := hH
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, e, hLS⟩ :=
    AbsoluteGrothendieck.InertiaProjectiveLifting.special_lift_exists p H0 F ρ g a b hG.2.1 hG.2.2.1 hS hG.2.2.2.2.1 hH2
  obtain ⟨T1, hT1⟩ := AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.exists_senOperator_of_isOpen p hG (⊤ : Subgroup F) isOpen_univ
  have hm1 : ∀ k, mult p (⊤ : Subgroup F) T1 k =
      s k + (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) := fun k => by
    rw [AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.weight_multiplicity_of_open_subgroup p hG hU ⊤ isOpen_univ T1 hT1 k, Subgroup.index_top, one_mul, add_assoc]
  obtain ⟨K, hK0, hKs⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.senOperatorDiagonalisable_holds p H0 F ρ hG Ph g gen pr ρt e hLS ⊤ inferInstance
    isOpen_univ T1 hT1
  have hd := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p (⊤ : Subgroup F) isOpen_univ a b hS
  have hdual := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_dualCut p (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_h2g p) H0 F ρ hG Ph g gen pr ρt e hLS
    ⊤ inferInstance isOpen_univ T1 hT1
  have h0K : (0 : ℤ) ∈ K := by
    by_contra h
    have := hK0 0 h
    rw [hm1] at this
    simp at this
  have h1K : (1 : ℤ) ∈ K := by
    by_contra h
    have := hK0 1 h
    rw [hm1] at this
    simp at this
  have hsup : Function.support s ⊆ K := fun k hk => by
    by_contra h
    have := hK0 k h
    rw [hm1] at this
    exact hk (by omega)
  have hfin : {k | s k ≠ 0}.Finite := (K.finite_toSet).subset hsup
  have hsym : ∀ k, s k = s (1 - k) := by
    intro k
    have := hdual k
    rw [hm1, hm1] at this
    by_cases h0 : k = 0
    · subst h0; simp at this ⊢; omega
    · by_cases h1 : k = 1
      · subst h1; simp at this ⊢; omega
      · rw [if_neg h0, if_neg h1, if_neg (by omega), if_neg (by omega)] at this
        omega
  have hsum : (∑ᶠ k, s k) + 2 = 2 * g := by
    rw [finsum_eq_sum_of_support_subset s hsup]
    rw [hd] at hKs
    have h3 : ∑ k ∈ K, mult p (⊤ : Subgroup F) T1 k = ∑ k ∈ K, s k + 1 + 1 := by
      simp_rw [hm1]
      simp [Finset.sum_add_distrib, h0K, h1K]
    omega
  have hz : 1 ≤ s 0 := AbsoluteGrothendieck.SenWeightsSurfaceGroups.analyticVanishingPositiveMeasure_holds p H0 F ρ g a b hG hS hH2 s hfin hU
  refine ⟨hfin, hsym, hsum, hz, ?_⟩
  have := finsum_eq_two_mul_of_symmetric s hfin hsym
  omega

end
end AbsoluteGrothendieck.WeightTowerSplitting.Sub
