import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.SpecialLiftConsequence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements


namespace AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InertiaProjectiveLifting

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem u0h_of_atEveryPrime (hL : LiftingStatement p) : UnderNoStableClassCyclotomicH2AtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hG hS hH2 hNS
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, e, hLS⟩ :=
    hL H0 F ρ g a b hG.2.1 hG.2.2.1 hS hG.2.2.2.2.1 hH2
  obtain ⟨hZ, s, hfin, hsym, hm⟩ :=
    AbsoluteGrothendieck.ProcyclicUniformWeights.Top.uniform_weights_closed_surface_atEveryPrime p H0 F ρ hG Ph g gen pr ρt e hLS hNS
  refine ⟨hZ, s, hfin, hsym, ?_, hm⟩
  obtain ⟨T1, -, hT1, -⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.Top.surfaceSenConjOperatorsExist_unconditional_atEveryPrime p H0 F ρ hG ⊤ inferInstance isOpen_univ 1
  obtain ⟨K, hK0, hKs⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.senOperatorDiagonalisable_holds_atEveryPrime p H0 F ρ hG Ph g gen pr ρt e hLS ⊤ inferInstance
    isOpen_univ T1 hT1
  have hd := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p (⊤ : Subgroup F) isOpen_univ a b hS
  have hm1 : ∀ k, mult p (⊤ : Subgroup F) T1 k =
      s k + (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) := fun k => by
    have := hm ⊤ inferInstance isOpen_univ T1 hT1 k
    rwa [Subgroup.index_top, one_mul] at this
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
  rw [finsum_eq_sum_of_support_subset s hsup]
  rw [hd] at hKs
  have h3 : ∑ k ∈ K, mult p (⊤ : Subgroup F) T1 k = ∑ k ∈ K, s k + 1 + 1 := by
    simp_rw [hm1]
    simp [Finset.sum_add_distrib, h0K, h1K]
  omega

end

end AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences
