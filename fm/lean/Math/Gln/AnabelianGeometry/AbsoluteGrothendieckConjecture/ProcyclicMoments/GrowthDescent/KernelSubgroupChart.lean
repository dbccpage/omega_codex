import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.AdaptedBasis

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem norm_dotProduct_le_of_forall_norm_le {h : ℕ} (a w : Fin h → ℤ_[p]) {r : ℝ} (hr : 0 ≤ r)
    (hw : ∀ j, ‖w j‖ ≤ r) : ‖a ⬝ᵥ w‖ ≤ r := by
  refine padicInt_norm_sum_le p _ _ hr fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hw j)

theorem toZModPow_eq_zero_iff_norm_le_zpow (k : ℕ) (a : ℤ_[p]) :
    PadicInt.toZModPow k a = 0 ↔ ‖a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem chartSubgroupConstruction_holds : ChartSubgroupConstruction p := by
  intro F _ _ _ V h π A i₀ k z hVo hAb hch hz hA hA0 hAo
  classical
  have hr : (0 : ℝ) ≤ (p : ℝ) ^ (-(k : ℤ)) := by positivity
  set πv : F → Lat p (Fin h) := fun y j => π j y with hπv
  have hadd : ∀ x ∈ V, ∀ y ∈ V, πv (x * y) = πv x + πv y := fun x hx y hy => by
    funext j; exact (hch.1 j).2 x hx y hy
  have hone : πv 1 = 0 := by funext j; exact isHom_map_one₂ p (hch.1 j)
  have hinv : ∀ x ∈ V, πv x⁻¹ = -πv x := fun x hx => by
    funext j; exact isHom_map_inv₃ p (hch.1 j) hx
  let Vk : Subgroup F :=
    { carrier := {y | y ∈ V ∧ ∀ i, i ≠ i₀ → PadicInt.toZModPow k (A i ⬝ᵥ πv y) = 0}
      one_mem' := ⟨V.one_mem, fun i _ => by rw [hone, dotProduct_zero, map_zero]⟩
      mul_mem' := fun {x y} hx hy => ⟨V.mul_mem hx.1 hy.1, fun i hi => by
        rw [hadd x hx.1 y hy.1, dotProduct_add, map_add, hx.2 i hi, hy.2 i hi, add_zero]⟩
      inv_mem' := fun {x} hx => ⟨V.inv_mem hx.1, fun i hi => by
        rw [hinv x hx.1, dotProduct_neg, map_neg, hx.2 i hi, neg_zero]⟩ }
  have hmem : ∀ y, y ∈ Vk ↔ y ∈ V ∧ ∀ i, i ≠ i₀ →
      PadicInt.toZModPow k (A i ⬝ᵥ fun j => π j y) = 0 := fun y => Iff.rfl
  obtain ⟨K, hK1, hKo⟩ := exists_isOpen_subgroup_eq_levelSubgroup p hVo (hAb V hVo) k
  have hKVk : ∀ y ∈ K, y ∈ Vk := by
    intro y hy
    have hy' : y ∈ NN p k V := by rw [← hK1]; exact hy
    refine ⟨hy'.1, fun i _ => (toZModPow_eq_zero_iff_norm_le_zpow p k _).mpr
      (norm_dotProduct_le_of_forall_norm_le p _ _ hr fun j => hy'.2 _ (hch.1 j))⟩
  have hVk : IsOpen (Vk : Set F) := by
    apply Subgroup.isOpen_of_mem_nhds Vk (g := 1)
    exact Filter.mem_of_superset (hKo.mem_nhds K.one_mem) (fun y hy => hKVk y hy)
  have hVkV : ∀ y ∈ Vk, y ∈ V := fun y hy => hy.1
  obtain ⟨⟨h', ρ, hρ, hsurj, hrep⟩, -⟩ := hAb Vk hVk
  have hJ : ContinuousOn (fun y i => ρ i y) (Vk : Set F) := continuousOn_pi.mpr fun i => (hρ i).1
  have hlam : IsHom p Vk (fun y => A i₀ ⬝ᵥ πv y) := by
    refine ⟨?_, fun x hx y hy => ?_⟩
    · have : ContinuousOn πv (Vk : Set F) :=
        continuousOn_pi.mpr fun j => (hch.1 j).1.mono fun y hy => hVkV y hy
      exact (continuous_const.dotProduct continuous_id).comp_continuousOn this
    · show A i₀ ⬝ᵥ πv (x * y) = A i₀ ⬝ᵥ πv x + A i₀ ⬝ᵥ πv y
      rw [hadd x (hVkV x hx) y (hVkV y hy), dotProduct_add]
  obtain ⟨c, hc⟩ := hrep _ hlam
  refine ⟨Vk, hVk, h', ρ, hJ, c, hmem, ⟨hρ, hsurj, hrep⟩, fun y hy => hc y hy, fun y => ?_⟩
  constructor
  · rintro ⟨hy, hy1⟩
    have hyV := hVkV y hy
    have hzi : z⁻¹ * y ∈ V := V.mul_mem (V.inv_mem hz) hyV
    set w : Lat p (Fin h) := πv y - πv z with hw
    have hAw : ∀ i, ‖(A *ᵥ w) i‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
      intro i
      show ‖A i ⬝ᵥ w‖ ≤ _
      rw [hw, dotProduct_sub]
      by_cases hi : i = i₀
      · subst hi; rw [hA0]; exact hy1
      · rw [hAo i hi, sub_zero]; exact (toZModPow_eq_zero_iff_norm_le_zpow p k _).mp (hy.2 i hi)
    have hwA : w = A⁻¹ *ᵥ (A *ᵥ w) := by
      rw [mulVec_mulVec, nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp
        ((Matrix.isUnit_iff_isUnit_det A).mpr hA)), one_mulVec]
    have hwsmall : ∀ j, ‖w j‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := fun j => by
      rw [hwA]; exact norm_dotProduct_le_of_forall_norm_le p _ _ hr hAw
    have hπzy : πv (z⁻¹ * y) = w := by
      rw [hadd _ (V.inv_mem hz) y hyV, hinv z hz, hw]; ring
    refine ⟨hzi, fun lam hlamV => ?_⟩
    obtain ⟨d, hd⟩ := hch.2.2 lam hlamV
    rw [hd _ hzi]
    refine padicInt_norm_sum_le p _ _ hr fun j _ => ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ?_
    have := congrFun hπzy j
    simp only [hπv] at this
    rw [this]; exact hwsmall j
  · intro hy
    have hzi : z⁻¹ * y ∈ V := hy.1
    have hyV : y ∈ V := by
      have := V.mul_mem hz hzi
      simpa using this
    have hsm : ∀ j, ‖πv (z⁻¹ * y) j‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := fun j => hy.2 _ (hch.1 j)
    have hπy : πv y = πv z + πv (z⁻¹ * y) := by
      rw [hadd _ (V.inv_mem hz) y hyV, hinv z hz]; ring
    refine ⟨⟨hyV, fun i hi => ?_⟩, ?_⟩
    · rw [toZModPow_eq_zero_iff_norm_le_zpow]
      show ‖A i ⬝ᵥ πv y‖ ≤ _
      rw [hπy, dotProduct_add, hAo i hi, zero_add]
      exact norm_dotProduct_le_of_forall_norm_le p _ _ hr hsm
    · show ‖A i₀ ⬝ᵥ πv y - 1‖ ≤ _
      rw [hπy, dotProduct_add, hA0, add_sub_cancel_left]
      exact norm_dotProduct_le_of_forall_norm_le p _ _ hr hsm

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
