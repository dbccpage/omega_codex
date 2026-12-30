import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.Independence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Main

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InertiaProjectiveLifting Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_eq_linear_add_X_mul_X_sub_one_mul (f : ℤ[X]) : ∃ (γ : ℤ[X]) (a0 a1 : ℤ),
    f = C a1 * X + C a0 + X * (X - C 1) * γ ∧ f.eval 0 = a0 ∧ f.eval 1 = a1 + a0 := by
  have hq : (X * (X - C 1) : ℤ[X]).Monic := monic_X.mul (monic_X_sub_C 1)
  have hqd : (X * (X - C 1) : ℤ[X]).natDegree = 2 := by
    rw [monic_X.natDegree_mul (monic_X_sub_C 1), natDegree_X, natDegree_X_sub_C]
  have hq1 : (X * (X - C 1) : ℤ[X]) ≠ 1 := fun h => by
    have := congrArg natDegree h
    rw [hqd, natDegree_one] at this
    exact absurd this (by norm_num)
  have hr : (f %ₘ (X * (X - C 1))).degree ≤ 1 := by
    by_cases h0 : f %ₘ (X * (X - C 1)) = 0
    · rw [h0, degree_zero]; exact bot_le
    · have h2 : (f %ₘ (X * (X - C 1))).natDegree ≤ 1 := by
        have := natDegree_modByMonic_lt f hq hq1
        rw [hqd] at this
        omega
      exact degree_le_of_natDegree_le h2
  have hrr := eq_X_add_C_of_degree_le_one hr
  have hf := (modByMonic_add_div f (X * (X - C 1))).symm
  rw [hrr] at hf
  refine ⟨f /ₘ (X * (X - C 1)), (f %ₘ (X * (X - C 1))).coeff 0,
    (f %ₘ (X * (X - C 1))).coeff 1, hf, ?_, ?_⟩
  · exact (congrArg (eval 0) hf).trans (by simp)
  · exact (congrArg (eval 1) hf).trans (by simp)

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem one_mem_ZG (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ)
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) : (1 : F) ∈ GaloisEigenclassElements p ρ := by
  intro V hVo _
  have hcoc : ∀ σ τ : H0, (fun _ : H0 => (1 : F)) (σ * τ) =
      (fun _ : H0 => (1 : F)) σ * ρ σ ((fun _ : H0 => (1 : F)) τ) := fun σ τ => by simp
  refine ⟨cocycleCongruenceInertia p ρ (fun _ => 1) hcoc V, cocycleCongruenceInertia_open p ρ hA hH0 _ continuous_const hcoc V hVo,
    cocycleCongruenceInertia_le p ρ _ hcoc V, fun σ hσ u => act_mem_iff_of_mem_cocycleCongruenceInertia p ρ ρ (fun _ => 1) (fun σ f => by simp)
      hcoc continuous_const hA hH0 V σ hσ u, fun σ _ => ⟨1, fun lam _ => by simp⟩⟩
end

theorem closedCaseCyclotomicH2_of_special_lift (hL : LiftingStatement p) : ClosedCaseCyclotomicH2 p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hG hS hH2 N hN hNo f d Th c hTh hc hZ
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, e, hLS⟩ :=
    hL H0 F ρ g a b hG.2.1 hG.2.2.1 hS hG.2.2.2.2.1 hH2
  obtain ⟨γ, a0, a1, hf, h0, h1⟩ := exists_eq_linear_add_X_mul_X_sub_one_mul f
  have hC := (AbsoluteGrothendieck.SenOperatorClosedSurface.Top.galois_surfaceSenTraceVanishing_holds p H0 F ρ hG Ph g gen pr ρt e hLS N hN hNo γ d Th c hTh hc
    hZ).2
  have hT := AbsoluteGrothendieck.ProcyclicUniformWeights.Top.galois_senOperatorTraceEqOne_holds₂ p H0 F ρ hG Ph g gen pr ρt e hLS N hN hNo d Th c hTh hc hZ
  have hdN : d ∉ N := fun hd => hZ d⁻¹ (N.inv_mem hd) (by
    rw [mul_inv_cancel]; exact one_mem_ZG p ρ hG.2.2.2.2.1 hG.2.1)
  have hLf := AbsoluteGrothendieck.ProcyclicUniformWeights.Top.lefschetzTraceEqTwo_holds p F hG.2.2.1 hG.2.2.2.1 N hN hNo d c hdN hc
  have haev : aeval Th f = (a1 : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) * Th + (a0 : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) +
      Th * (Th - 1) * aeval Th γ := by
    rw [hf]; simp
  have e1 : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) ((a1 : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) * Th * c) = (a1 : ℂ_[p]) := by
    rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, hT, zsmul_eq_mul, mul_one]
  have e0 : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) ((a0 : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) * c) = 2 * (a0 : ℂ_[p]) := by
    rw [← zsmul_eq_mul, map_zsmul, hLf, zsmul_eq_mul, mul_comm]
  rw [haev, add_mul, add_mul, map_add, map_add, hC, e1, e0, h0, h1]
  push_cast; ring

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences
