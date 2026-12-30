import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SkewSaturation.NormalForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Stability

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br DLe)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R : ℕ}
  {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin 2 → Finset (Fin h → ℤ_[p])}

def sa_e (β : Fin 2 → (Fin h → ℤ_[p]) → CC) (b : Fin h → ℤ_[p]) : PS 1 CC := ex fun i => β i (![0, b] i)

theorem sa_e_zero (S : thickLeafComponentSetting io β r Ξ) : sa_e β 0 = 1 := by
  rw [← expSeries_zero₂, sa_e]
  congr 1
  funext i
  fin_cases i <;> exact additiveForm_apply_zero (Set_add S) _

theorem e_mem_Hl (b : Fin h → ℤ_[p]) : sa_e β b ∈ HolomorphicFunctions β r := ⟨1, HLe_ex_one _⟩

theorem euler_e_mul (S : thickLeafComponentSetting io β r Ξ) (b : Fin h → ℤ_[p]) (f : PS 1 CC) :
    WeightedEulerOperator ![1, 0] (sa_e β b * f) = sa_e β b * WeightedEulerOperator ![1, 0] f := by
  have h0 : β 0 0 = 0 := additiveForm_apply_zero (Set_add S) _
  have : WeightedEulerOperator ![1, 0] (sa_e β b) = 0 := by
    rw [sa_e, seriesEuler_exp_eq_mul]
    have : ∑ i : Fin (1 + 1), (C (((![1, 0] : Fin 2 → ℤ) i : CC) * β i (![0, b] i)) : PS 1 CC) * X i = 0 := by
      rw [Fin.sum_univ_two]; simp [h0]
    rw [this, zero_mul]
  rw [seriesEuler_mul, this, zero_mul, zero_add]

theorem exists_eq_sum_e_mul_of_mem_Hl (S : thickLeafComponentSetting io β r Ξ) {f : PS 1 CC} (hf : f ∈ HolomorphicFunctions β r) :
    ∃ F : (Fin h → ℤ_[p]) → PS 1 CC, (∀ b, F b ∈ sa_O S) ∧ f = ∑ b ∈ Ξ 1, sa_e β b * F b := by
  classical
  have h0 : β 0 0 = 0 := additiveForm_apply_zero (Set_add S) _
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  obtain ⟨K, T, u, rfl, hu⟩ := hf
  choose π hπ _ using S.rep 1
  refine ⟨fun c => ∑ a ∈ T.filter (fun a => π (a 1 - a 0) = c),
    br β (a 0) * (sa_e β (a 1 - a 0 - π (a 1 - a 0)) * u a), fun c => ?_, ?_⟩
  · refine (sa_O S).sum_mem fun a ha => (sa_O S).mul_mem (br_mem_O S _) (mem_O_of_isRestricted S (isRestricted.mul r
      (gaussLe_expSeries_one (extendsPadicNorm_of_thickLeaf S) (Set_nn S) fun i => ?_).1 (hu a (Finset.mem_filter.mp ha).1).1))
    fin_cases i
    · show r 0 * ‖β 0 0‖ < _
      rwa [h0, norm_zero, mul_zero]
    · exact (hπ _).2
  · rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := Ξ 1) (g := fun a => π (a 1 - a 0)) (fun a _ => (hπ _).1)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2, ← mul_assoc, ← mul_assoc, sa_e, sa_e, br, expSeries_mul_expSeries, expSeries_mul_expSeries]
    congr 2
    funext i
    fin_cases i
    · show β 0 (a 0) = β 0 0 + β 0 (a 0) + β 0 0
      rw [h0, zero_add, add_zero]
    · show β 1 (a 1) = β 1 c + β 1 (a 0) + β 1 (a 1 - a 0 - c)
      rw [thickLeaf_beta_sub (Set_add S), thickLeaf_beta_sub (Set_add S)]; ring

theorem eq_zero_of_sum_e_mul_eq_zero (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) (hD : Dom p β r) (F : (Fin h → ℤ_[p]) → PS 1 CC)
    (hF : ∀ b, F b ∈ sa_O S) (h0 : ∑ b ∈ Ξ 1, sa_e β b * F b = 0) : ∀ b ∈ Ξ 1, F b = 0 := by
  choose g hg e using fun b => sa_nf S hD (hF b)
  have key := LeafAlmostInvariantDescent.ClosedDiscInduction.eq_zero_of_sum_exp_mul_eq_zero (extendsPadicNorm_of_thickLeaf S) S.pos (Ξ 1 ×ˢ Ξ 0) (fun x => (fun i => β i (![0, x.1] i)) + fun i => β i x.2)
    (fun x => g x.1 x.2) (fun x _ => hg _ _) (fun x hx y hy hne => by
      obtain ⟨hx1, hx0⟩ := Finset.mem_product.1 hx
      obtain ⟨hy1, hy0⟩ := Finset.mem_product.1 hy
      by_cases h2 : x.2 = y.2
      · refine ⟨1, ?_⟩
        show _ < r 1 * ‖β 1 x.1 + β 1 x.2 - (β 1 y.1 + β 1 y.2)‖
        rw [h2, add_sub_add_right_eq_sub]
        exact Set_sep S hG 1 hx1 hy1 fun h1 => hne (Prod.ext h1 h2)
      · refine ⟨0, ?_⟩
        show _ < r 0 * ‖β 0 0 + β 0 x.2 - (β 0 0 + β 0 y.2)‖
        rw [add_sub_add_left_eq_sub]
        exact Set_sep S hG 0 hx0 hy0 h2) (by
      rw [← h0, Finset.sum_product]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [expSeries_add, mul_assoc]; rfl)
  intro b hb
  rw [e b]
  exact Finset.sum_eq_zero fun c hc => by rw [key (b, c) (Finset.mem_product.2 ⟨hb, hc⟩), mul_zero]

theorem eq_component_zero_of_eq_sum_e_mul (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) (hD : Dom p β r) (F : (Fin h → ℤ_[p]) → PS 1 CC)
    (hF : ∀ b, F b ∈ sa_O S) {f : PS 1 CC} (hf : f ∈ sa_O S) (e : f = ∑ b ∈ Ξ 1, sa_e β b * F b) : f = F 0 := by
  classical
  have := eq_zero_of_sum_e_mul_eq_zero S hG hD (fun b => F b - if b = 0 then f else 0)
    (fun b => (sa_O S).sub_mem (hF b) (by split_ifs; exacts [hf, zero_mem _])) (by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
      rw [← e, Finset.sum_ite_eq', if_pos (S.zero 1), sa_e_zero S, one_mul, sub_self]) 0 (S.zero 1)
  simp only [if_true] at this
  exact (sub_eq_zero.1 this).symm

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation
