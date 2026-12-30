import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.ClusterBound.PointBound
namespace AbsoluteGrothendieck.ConfigurationProductFibres.ClusterBound
open AbsoluteGrothendieck.ConfigurationProductFibres Finset
noncomputable section

variable {e : ℕ} {Y ι : Type} [Fintype Y] [Fintype ι]

theorem sum_card_mul_weight_le [DecidableEq Y] (hC : ChainTestVectorExists) (hY : 4 ≤ Fintype.card Y) {col : ι → Fin e}
    {I : ι → Finset Y} {a : ι → ℝ} {lam : Y → ℝ} (hcl : IsLaminarWeightedFamily col I a lam) {L : ℝ}
    (hL : ∀ y, lam y ≤ L) :
    ∑ k, ((I k).card : ℝ) * clusterWeight I a k ≤ Fintype.card Y * (e * (L * hh (Fintype.card Y))) := by
  have hk : ∀ k, ((I k).card : ℝ) * clusterWeight I a k = ∑ y, (if y ∈ I k then clusterWeight I a k else 0) :=
    fun k => by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_comm]
  calc _ ≤ ∑ _y : Y, (e * (L * hh (Fintype.card Y))) := Finset.sum_le_sum fun y _ => by
        refine (sum_ite_eq_sum_colour_fibres col (fun k => y ∈ I k) (clusterWeight I a)).trans_le ?_
        have := Finset.sum_le_card_nsmul univ (fun s => colourPointWeight col I a s y) _
          (fun s _ => colourPointWeight_le_of_laminar hC hY hcl hL s y)
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        exact this
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem card_sub_one_sq_le_of_laminar [DecidableEq Y] (hC : ChainTestVectorExists) (hY : 4 ≤ Fintype.card Y) {col : ι → Fin e}
    {I : ι → Finset Y} {a : ι → ℝ} {lam : Y → ℝ} (hcl : IsLaminarWeightedFamily col I a lam) :
    ((Fintype.card Y : ℝ) - 1) ^ 2 ≤
      (Fintype.card Y : ℝ) * (2 * e ^ 2 + e) * hh (Fintype.card Y) := by
  have hcl' := hcl
  obtain ⟨ha, hlam, ⟨y1, hy1⟩, hsz, -, hq⟩ := hcl'
  have : Nonempty Y := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨y0, hy0⟩ := Finite.exists_max lam
  have hL0 : 0 < lam y0 := hy1.trans_le (hy0 y1)
  have hn : (4:ℝ) ≤ Fintype.card Y := by exact_mod_cast hY
  have hn0 : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  have hq0 := hq (fun y => (if y = y0 then (1:ℝ) else 0) - 1 / Fintype.card Y)
    (fun y => (if y = y0 then (1:ℝ) else 0) - 1 / Fintype.card Y)
    (sum_indicator_sub_inv_card_eq_zero (by omega) y0) (sum_indicator_sub_inv_card_eq_zero (by omega) y0)
  have hlow := Finset.single_le_sum (f := fun y => lam y * (((if y = y0 then (1:ℝ) else 0) -
      1 / Fintype.card Y) * ((if y = y0 then (1:ℝ) else 0) - 1 / Fintype.card Y)))
    (fun y _ => mul_nonneg (hlam y) (mul_self_nonneg _)) (Finset.mem_univ y0)
  simp only [if_true] at hlow
  have hT : ∀ k, a k * ((∑ y ∈ I k, ((if y = y0 then (1:ℝ) else 0) - 1 / Fintype.card Y)) *
      ∑ y ∈ I k, ((if y = y0 then (1:ℝ) else 0) - 1 / Fintype.card Y)) ≤
      (if y0 ∈ I k then a k * (1 - ((I k).card : ℝ) / Fintype.card Y) ^ 2 else 0) +
        2 * (1 / (Fintype.card Y : ℝ) * (1 / Fintype.card Y)) * (((I k).card : ℝ) * clusterWeight I a k) := by
    intro k
    rw [sum_finset_indicator_sub_inv_card]
    unfold clusterWeight
    have h2 : ((I k).card : ℝ) * 2 ≤ Fintype.card Y := by exact_mod_cast (by linarith [(hsz k).2])
    exact cluster_term_indicator_sq_le (y0 ∈ I k) (a k) _ _ _ (ha k)
      (by rw [div_le_iff₀ (by linarith)]; linarith) (by ring)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ univ) => hT k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq0] at hsum
  have hr : ∑ k, (if y0 ∈ I k then a k * (1 - ((I k).card : ℝ) / Fintype.card Y) ^ 2 else 0) ≤
      e * ((2 * e - 1) * (lam y0 * hh (Fintype.card Y)) / Fintype.card Y) := by
    refine (sum_ite_eq_sum_colour_fibres col (fun k => y0 ∈ I k)
      (fun k => a k * (1 - ((I k).card : ℝ) / Fintype.card Y) ^ 2)).trans_le ?_
    have := Finset.sum_le_card_nsmul univ (fun s => ∑ k, (if col k = s ∧ y0 ∈ I k then
      a k * (1 - ((I k).card : ℝ) / Fintype.card Y) ^ 2 else 0)) _
      (fun s _ => sum_clusters_through_point_le hC hY hcl hy0 s)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hcw := sum_card_mul_weight_le hC hY hcl hy0
  have hmain := hlow.trans (hsum.trans (add_le_add hr
    (mul_le_mul_of_nonneg_left hcw (by positivity))))
  have h2 : lam y0 * ((Fintype.card Y : ℝ) - 1) ^ 2 ≤
      lam y0 * ((Fintype.card Y : ℝ) * (2 * e ^ 2 + e) * hh (Fintype.card Y)) := by
    calc lam y0 * ((Fintype.card Y : ℝ) - 1) ^ 2 = (Fintype.card Y : ℝ) ^ 2 * (lam y0 *
          ((1 - 1 / (Fintype.card Y : ℝ)) * (1 - 1 / Fintype.card Y))) := by
          field_simp
      _ ≤ (Fintype.card Y : ℝ) ^ 2 * _ := mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = _ := by field_simp; ring
  exact le_of_mul_le_mul_left h2 hL0

theorem laminar_cluster_bound_holds : WeightedClusterFamilyBound := by
  intro hC e Y ι _ _ col I a lam hY hcl
  classical
  exact card_sub_one_sq_le_of_laminar hC hY hcl

end
end AbsoluteGrothendieck.ConfigurationProductFibres.ClusterBound
