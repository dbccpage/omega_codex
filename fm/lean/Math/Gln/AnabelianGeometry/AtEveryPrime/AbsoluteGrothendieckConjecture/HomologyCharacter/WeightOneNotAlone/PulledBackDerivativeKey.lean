import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.WeightOneNotAlone.PulledBackDerivativeKey
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {G F : Type} [Group G] [TopologicalSpace G] [Group F] [TopologicalSpace F]
  {H0 : Subgroup (padicInertiaSubgroup p)}

theorem derivative_on_pulledBack_forms_key_atEveryPrime [IsTopologicalGroup G] [IsTopologicalGroup F] (hWT : WeightVectorIsEigenvectorAtEveryPrime p) (p2 : 2 ≤ p)
    (ρ : H0 →* MulAut F) (ρt : H0 →* MulAut G) (pr : G →* F) (hpr : Continuous pr)
    (hequ : ∀ (σ : H0) (v : G), pr (ρt σ v) = ρ σ (pr v)) (hG1 : openSubgroupHomologyHodgeTate p H0 F ρ)
    (T : Module.End ℂ_[p] (G → ℂ_[p])) (hT : IsSen p (ac p ρt) T)
    (V : Subgroup F) (hV : IsOpen (V : Set F))
    (hOne : ∀ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : V → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
      φ ≠ 0 → isCyclotomicEigenHom p ρ V H k φ → k = 1)
    (hFn : ∀ j : ℕ, ∀ f ∈ Pol p (V.comap pr) j, f ∈ Fn p (ac p ρt)) :
    (∀ ψ : V → ℂ_[p], isContinuousHomToCp p V ψ → T (tw_pull p pr V ψ) = tw_pull p pr V ψ) ∧
      tw_pull p pr V (fun _ => 1) ∈ Fn p (ac p ρt) ∧ T (tw_pull p pr V (fun _ => 1)) = 0 := by
  obtain ⟨H, hHo, hH, hK, hdec⟩ := hG1 V hV
  have hind : tw_pull p pr V (fun _ => 1) ∈ Fn p (ac p ρt) := by
    refine hFn 1 _ (OrderOneCase.mem_Pol_one_of_left_invariant p _ _ (fun v hv y => ?_) (tw_pull_cont p pr hpr V hV _ continuous_const))
    have hv1 : pr v ∈ V := hv
    have hi : pr (v * y) ∈ V ↔ pr y ∈ V := by rw [map_mul]; exact V.mul_mem_cancel_left hv1
    by_cases hy : pr y ∈ V
    · rw [tw_pull_in p pr V _ hy, tw_pull_in p pr V _ (hi.2 hy)]
    · rw [tw_pull_out p pr V _ hy, tw_pull_out p pr V _ (fun h => hy (hi.1 h))]
  refine ⟨fun ψ hψ => ?_, hind, ?_⟩
  · obtain ⟨n, c, φ, k, hE, rfl⟩ := hdec ψ hψ
    have e : tw_pull p pr V (fun u => ∑ i, c i * φ i u) = ∑ i, c i • tw_pull p pr V (φ i) := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hy : pr y ∈ V
      · simp only [tw_pull_in p pr V _ hy]
      · simp only [tw_pull_out p pr V _ hy, mul_zero, Finset.sum_const_zero]
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 1
    by_cases h0 : φ i = 0
    · have e0 : tw_pull p pr V (φ i) = 0 := by
        funext y
        by_cases hy : pr y ∈ V
        · rw [tw_pull_in p pr V _ hy, h0]; rfl
        · rw [tw_pull_out p pr V _ hy]; rfl
      rw [e0, map_zero]
    · have hk : k i = 1 := hOne H (k i) (φ i) hHo hH h0 (hE i)
      have hP := tw_pull_pol p pr hpr V hV (φ i) (fun _ => 0) (fun _ => 0) (hE i).1.1
        (fun u v => by rw [(hE i).1.2, mul_zero, add_zero]) (fun _ _ => (add_zero _).symm)
      have e1 := hWT p2 G (ac p ρt) T hT _ (hFn 3 _ hP) H (k i) hHo
        (tw_wt p ρ ρt pr hequ V H hH hK (k i) (φ i) (hE i).2)
      rw [e1, hk, Int.cast_one, one_smul]
  · have e1 := hWT p2 G (ac p ρt) T hT _ hind H 0 hHo
      (tw_wt p ρ ρt pr hequ V H hH hK 0 (fun _ => 1) (fun σ _ u h => by
        simp only [cyclotomicCharPow, zpow_zero, Units.val_one, map_one, one_mul]
        exact (map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)).symm))
    rw [e1, Int.cast_zero, zero_smul]

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
