import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.RestrictedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SenOperatorExistence.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.CharacterKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.SenMatrix.WeightsExistence

namespace AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)

theorem exists_open_preservesSubgroupChar₂ {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hyp : MarkedGaloisHypotheses p H0 F ρ α β x)
    (V : Subgroup F) (hVo : IsOpen (V : Set F)) (ψ : V →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p V ψ) :
    ∃ M : Subgroup F, IsOpen (M : Set F) ∧ M.Normal ∧ M ≤ V ∧ (∀ v : V, (v : F) ∈ M → ψ v = 1) ∧
      ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ PreservesSubgroupChar p ρ H V ψ ∧
        actionPreservesSubgroup p ρ H M := by
  classical
  obtain ⟨hlc, n0, hn0⟩ := hψ
  set U := characterKerInAmbient V ψ with hU
  have hUo : IsOpen (U : Set F) := characterKerInAmbient_open hVo hlc
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hUo
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set M := U.normalCore with hM
  have hMo : IsOpen (M : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen hUo))
  have hMU : M ≤ U := Subgroup.normalCore_le U
  have hMV : M ≤ V := hMU.trans (characterKerInAmbient_le V ψ)
  have hψM : ∀ v : V, (v : F) ∈ M → ψ v = 1 := fun v hv => (characterKerInAmbient_mem V ψ v).1 (hMU hv)
  have hLOC : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.LocalProperty p := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.loc_main_of p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p)
  choose e he he1 _ using hyp.2.2
  obtain ⟨HL, hHLo, hHL0, hL⟩ := hLOC H0 F ρ g n α β x hyp e he he1 M inferInstance hMo
  have hkeep : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ HL → ∀ (W : Subgroup F), M ≤ W → ∀ u : F, ρ σ u ∈ W ↔ u ∈ W := by
    intro σ hσ W hW u
    have h1 : u⁻¹ * ρ σ u ∈ W := hW ((hL σ hσ).1 u)
    constructor
    · intro h
      have := W.mul_mem h (W.inv_mem h1)
      rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
    · intro h
      have := W.mul_mem h h1
      rwa [mul_inv_cancel_left] at this
  refine ⟨M, hMo, inferInstance, hMV, hψM, HL ⊓ cyclotomicCongruenceSubgroupSucc p n0,
    by rw [Subgroup.coe_inf]; exact hHLo.inter (cyclotomicCongruenceSubgroupSucc_open p n0), fun σ hσ => hHL0 hσ.1,
    ⟨fun σ hσ u => hkeep σ hσ.1 V hMV u, fun σ hσ v h => ?_⟩, fun σ hσ u => hkeep σ hσ.1 M le_rfl u⟩
  have hfix : (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) = ψ v :=
    cyclotomicCongruenceSubgroupSucc_fix p n0 _ hσ.2 _ (by rw [← Units.val_pow_eq_pow_val, hn0 v, Units.val_one])
  rw [hfix]
  have h1 := (hL σ hσ.1).1 (v : F)
  have h3 : (⟨ρ σ (v : F), h⟩ : V) = v * ⟨(v : F)⁻¹ * ρ σ (v : F), hMV h1⟩ := Subtype.ext (by simp)
  rw [h3, map_mul, hψM ⟨(v : F)⁻¹ * ρ σ (v : F), hMV h1⟩ h1, mul_one]

open scoped Classical in
theorem sum_weights_sub_eq_sum_distributions {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hyp : MarkedGaloisHypotheses p H0 F ρ α β x)
    (e : Fin n → Multiplicative ℤ_[p] →* F) (κ : Fin n → Dist p ℤ_[p])
    (hκ : ∀ V M : Subgroup F, IsOpen (V : Set F) → IsOpen (M : Set F) → M.Normal → M ≤ V →
      ∀ ψ : V →* ℂ_[p]ˣ, (∀ m : V, (m : F) ∈ M → ψ m = 1) → ∀ Th, ThSpec p ρ M Th →
      ∀ h : Fin n → LocallyConstant ℤ_[p] ℂ_[p],
        (∀ c a, h c a = ∑ᶠ q : F ⧸ V,
          if hv : (Quotient.out q)⁻¹ * e c (Multiplicative.ofAdd a) * Quotient.out q ∈ V then
            (((ψ ⟨_, hv⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) - 1 else 0) →
        pj p M V ψ Th 1 = pj p M V 1 Th 1 + ∑ c, κ c (h c))
    (V : Subgroup F) (hVo : IsOpen (V : Set F)) (ψ : V →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p V ψ)
    {r r1 : ℕ} {ks : Fin r → ℤ} {ks1 : Fin r1 → ℤ} (hW : HasCohomologyWeights p ρ V ψ r ks)
    (hW1 : HasCohomologyWeights p ρ V 1 r1 ks1) (h : Fin n → LocallyConstant ℤ_[p] ℂ_[p])
    (hh : ∀ c a, h c a = ∑ᶠ q : F ⧸ V,
          if hv : (Quotient.out q)⁻¹ * e c (Multiplicative.ofAdd a) * Quotient.out q ∈ V then
            (((ψ ⟨_, hv⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) - 1 else 0) :
    ((∑ i, ks i - ∑ i, ks1 i : ℤ) : ℂ_[p]) = ∑ c, κ c (h c) := by
  obtain ⟨M, hMo, hMn, hMV, hψM, H, hHo, hH0, -, hKM⟩ := exists_open_preservesSubgroupChar₂ ρ hyp V hVo ψ hψ
  have : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M) := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd ρ hyp.1 M hMo
  obtain ⟨Th, hTh⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OpenSubgroupSenOperator.th_exists p H0 F ρ hyp.1 M hMo
  have h1 := isotypicProjection_eq_sum_weights ρ V hVo ψ hψ M hMV hMo hMn hψM Th hTh H hHo hKM hW
  have h2 := isotypicProjection_eq_sum_weights ρ V hVo 1 ⟨IsLocallyConstant.const _, 0, fun v => by simp⟩ M hMV hMo hMn
    (fun _ _ => rfl) Th hTh H hHo hKM hW1
  have key := hκ V M hVo hMo hMn hMV ψ hψM Th hTh h hh
  rw [h1, h2] at key
  push_cast
  rw [key]
  ring
end

end
end AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
