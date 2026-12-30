import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Components
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TwistNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.ConnectionRules

set_option autoImplicit false

namespace AbsoluteGrothendieck.HolonomyTower.Rg
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h : ℕ}

theorem coeff_res_apply_ite (f : PS 1 CC) (I : Fin 2 →₀ ℕ) :
    coeff I (res f) = if I 0 = 0 then coeff I f else 0 := rfl

theorem res_eq_tw_id (f : PS 1 CC) : res f = tw (RingHom.id CC) ![0, 1] f := by
  ext I
  rw [coeff_res_apply_ite, coeff_seriesTwist, Fin.prod_univ_two]
  split_ifs with h0
  · simp [h0]
  · simp [zero_pow h0]

def restrictionRingHom₂ : PS 1 CC →+* PS 1 CC := seriesTwistRingHom (RingHom.id CC) ![0, 1]

theorem resH_apply (f : PS 1 CC) : restrictionRingHom₂ f = res f := (res_eq_tw_id f).symm

theorem res_mul₂ (f g : PS 1 CC) : res (f * g) = res f * res g := by
  simp only [← resH_apply, map_mul]

theorem res_add₂ (f g : PS 1 CC) : res (f + g) = res f + res g := by
  simp only [← resH_apply, map_add]

theorem res_sub₂ (f g : PS 1 CC) : res (f - g) = res f - res g := by
  simp only [← resH_apply, map_sub]

theorem res_sum₂ {ι : Type} (s : Finset ι) (f : ι → PS 1 CC) : res (∑ a ∈ s, f a) = ∑ a ∈ s, res (f a) := by
  simp only [← resH_apply, map_sum]

theorem res_one₂ : res (1 : PS 1 CC) = 1 := by rw [← resH_apply, map_one]

theorem res_zero₂ : res (0 : PS 1 CC) = 0 := by rw [← resH_apply, map_zero]

theorem res_res₂ (f : PS 1 CC) : res (res f) = res f := by
  ext I; rw [coeff_res_apply_ite, coeff_res_apply_ite]; split_ifs <;> rfl

theorem res_C₂ (c : CC) : res (C c : PS 1 CC) = C c := by
  rw [res_eq_tw_id, seriesTwist_C]; rfl

theorem res_X1 : res (X 1 : PS 1 CC) = X 1 := by
  rw [res_eq_tw_id, seriesTwist_X]; simp

theorem res_ex₂ (y : Fin 2 → CC) : res (ex y : PS 1 CC) = ex ![0, y 1] := by
  rw [res_eq_tw_id, seriesTwist_expSeries]; congr 1; funext i; fin_cases i <;> simp

theorem res_tw_comm (γ : CC →+* CC) (u : Fin 2 → CC) (f : PS 1 CC) : res (tw γ u f) = tw γ u (res f) := by
  ext I; rw [coeff_res_apply_ite, coeff_seriesTwist, coeff_seriesTwist, coeff_res_apply_ite]; split_ifs <;> simp

theorem res_euler (w : Fin 2 → ℤ) (f : PS 1 CC) : res (WeightedEulerOperator w f) = WeightedEulerOperator w (res f) := by
  ext I; rw [coeff_res_apply_ite, coeff_seriesEuler, coeff_seriesEuler, coeff_res_apply_ite]; split_ifs <;> simp

theorem le_res_of_le₂ {r : Fin 2 → ℝ} (hr : ∀ i, 0 ≤ r i) {g : PS 1 CC} {K : ℝ} (hg : HasGaussNormLe r g K) :
    HasGaussNormLe r (res g) K := by
  have hn : ∀ I, ‖coeff I (res g)‖ ≤ ‖coeff I g‖ := fun I => by
    rw [coeff_res_apply_ite]; split_ifs <;> simp
  refine ⟨?_, fun I => (mul_le_mul_of_nonneg_right (hn I) (prod_pow_multiIndex_nonneg hr I)).trans (hg.2 I)⟩
  refine squeeze_zero (fun t => mul_nonneg (norm_nonneg _) ?_) (fun t => ?_) hg.1
  · rw [finsupp_prod_pow_eq_prod]; exact prod_pow_multiIndex_nonneg hr t
  · rw [finsupp_prod_pow_eq_prod]; exact mul_le_mul_of_nonneg_right (hn t) (prod_pow_multiIndex_nonneg hr t)

variable {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}

theorem hLe_sum_ex_mul [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) {ι : Type} (T : Finset ι)
    (b : ι → Fin 2 → Fin h → ℤ_[p]) (G : ι → PS 1 CC) {K : ℝ} (hG : ∀ a ∈ T, HasGaussNormLe r (G a) K) :
    HLe β r (∑ a ∈ T, ex (fun i => β i (b a i)) * G a) K := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (HLe_zero : HLe β r (0 : PS 1 CC) K)
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := HLe_add hr (HLe_ex (β := β) (b a) (hG a (Finset.mem_insert_self a T)))
      (ih fun x hx => hG x (Finset.mem_insert_of_mem hx))
    simpa using h1

theorem ex_zero_cons_eq_ex_lift (hβ0 : ∀ i, β i 0 = 0) (a : Fin h → ℤ_[p]) :
    (ex ![0, β 1 a] : PS 1 CC) = ex (fun i => β i ((![0, a] : Fin 2 → Fin h → ℤ_[p]) i)) := by
  congr 1; funext i; fin_cases i <;> simp [hβ0]

theorem HLe_res [IsUltrametricDist CC] [CharZero CC] (hr : ∀ i, 0 ≤ r i) {f : PS 1 CC} {K : ℝ}
    (hf : HLe β r f K) : ∃ (T : Finset (Fin h → ℤ_[p])) (g : (Fin h → ℤ_[p]) → PS 1 CC),
      res f = ∑ a ∈ T, ex ![0, β 1 a] * g a ∧ ∀ a ∈ T, HasGaussNormLe r (g a) K ∧ res (g a) = g a := by
  classical
  obtain ⟨T, g, rfl, hg⟩ := hf
  refine ⟨T.image (fun a => a 1), fun ξ => ∑ a ∈ T.filter (fun a => a 1 = ξ), res (g a), ?_, fun ξ hξ => ⟨?_, ?_⟩⟩
  · rw [res_sum₂]
    simp only [res_mul₂, res_ex₂, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => a 1) (t := T.image (fun a => a 1))
      (fun a ha => Finset.mem_image_of_mem _ ha)]
    refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]
  · obtain ⟨a0, ha0, -⟩ := Finset.mem_image.1 hξ
    exact gaussLe_sum hr _ _ (Le_nonneg hr (hg a0 ha0))
      fun a ha => le_res_of_le₂ hr (hg a (Finset.mem_of_mem_filter a ha))
  · rw [res_sum₂]; exact Finset.sum_congr rfl fun a _ => res_res₂ _

end
end AbsoluteGrothendieck.HolonomyTower.Rg
