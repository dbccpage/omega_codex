import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.PartDimensions.LinearAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.ExponentialSmallDisc
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoboundaryNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.EulerOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.ConnectionRules

namespace AbsoluteGrothendieck.DiscClassDeformation.PartDimensions
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m h : ℕ}

theorem ultrametric_norm_add_le₂ {x y : CC} {μ : ℝ} (hx : ‖x‖ ≤ μ) (hy : ‖y‖ ≤ μ) : ‖x + y‖ ≤ μ :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem ultrametric_norm_add_lt₅ {x y : CC} {μ : ℝ} (hx : ‖x‖ < μ) (hy : ‖y‖ < μ) : ‖x + y‖ < μ :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

section
variable {β β' : (Fin h → ℤ_[p]) → CC} {μ : ℝ}

theorem additive_map_zero_eq_zero (hβ : ∀ a b, β (a + b) = β a + β b) : β 0 = 0 := by
  have := hβ 0 0; simpa using this

theorem near_of_norm_sub_le (hβ : ∀ a b, β (a + b) = β a + β b) {x y : CC} (hxy : ‖y - x‖ ≤ μ) : Near β μ x y :=
  ⟨0, by simpa [additive_map_zero_eq_zero hβ] using hxy⟩

theorem near_symm_of_additive (hβ : ∀ a b, β (a + b) = β a + β b) {x y : CC} (hxy : Near β μ x y) : Near β μ y x := by
  obtain ⟨a, ha⟩ := hxy
  have e : β (-a) = -β a := by
    have := hβ a (-a)
    rw [add_neg_cancel, additive_map_zero_eq_zero hβ] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  exact ⟨-a, by rw [e, show x - y - -β a = -(y - x - β a) by ring, norm_neg]; exact ha⟩

theorem near_trans_of_additive (hβ : ∀ a b, β (a + b) = β a + β b) {x y z : CC} (hxy : Near β μ x y)
    (hyz : Near β μ y z) : Near β μ x z := by
  obtain ⟨a, ha⟩ := hxy
  obtain ⟨b, hb⟩ := hyz
  exact ⟨a + b, by rw [hβ]; convert ultrametric_norm_add_le₂ ha hb using 2; ring⟩

theorem near_add_apply (hμ : 0 ≤ μ) (x : CC) (a : Fin h → ℤ_[p]) : Near β μ x (x + β a) :=
  ⟨a, by simpa using hμ⟩

theorem near_of_near_of_norm_sub_le (hc : ∀ a, ‖β' a - β a‖ ≤ μ) {x y : CC} (hxy : Near β' μ x y) : Near β μ x y := by
  obtain ⟨a, ha⟩ := hxy
  exact ⟨a, by convert ultrametric_norm_add_le₂ ha (hc a) using 2; ring⟩
end

theorem expConvergenceRadius_pos₆ : 0 < expConvergenceRadius p := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

variable {β β' : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem mul_norm_sub_lt_expConvergenceRadius_of_close (hr : ∀ i, 0 ≤ r i) (hc : ∀ i a, r i * ‖β' i a - β i a‖ < expConvergenceRadius p) (i : Fin (m + 1))
    (a b : Fin h → ℤ_[p]) (hab : r i * ‖β i a - β i b‖ < expConvergenceRadius p) : r i * ‖β' i a - β' i b‖ < expConvergenceRadius p := by
  have e : β' i a - β' i b = (β' i a - β i a) + ((β i a - β i b) + -(β' i b - β i b)) := by ring
  have h1 := IsUltrametricDist.norm_add_le_max (β' i a - β i a) ((β i a - β i b) + -(β' i b - β i b))
  have h2 := IsUltrametricDist.norm_add_le_max (β i a - β i b) (-(β' i b - β i b))
  rw [norm_neg] at h2
  rw [e]
  refine (mul_le_mul_of_nonneg_left (h1.trans (max_le_max le_rfl h2)) (hr i)).trans_lt ?_
  rw [mul_max_of_nonneg _ _ (hr i), mul_max_of_nonneg _ _ (hr i)]
  exact max_lt (hc i a) (max_lt hab (hc i b))

theorem representativeSystem_of_close (hr : ∀ i, 0 ≤ r i) (hc : ∀ i a, r i * ‖β' i a - β i a‖ < expConvergenceRadius p)
    {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])} (hS : Sys β r Ξ) : Sys β' r Ξ := fun i a => by
  obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ := hS i a
  exact ⟨ξ, ⟨h1, mul_norm_sub_lt_expConvergenceRadius_of_close hr hc i a ξ h2⟩, fun ξ' h' =>
    h3 ξ' ⟨h'.1, mul_norm_sub_lt_expConvergenceRadius_of_close hr (fun i a => by rw [norm_sub_rev]; exact hc i a) i a ξ' h'.2⟩⟩

theorem exists_common_denominator_pow_s (hr : ∀ i, 0 ≤ r i) {α : Type} [Fintype α] (x : α → LeafSeriesFractionField m CC) (hx : ∀ a, MemLocalizationAwayS β r (x a)) :
    ∃ (B : ℕ) (g : α → PS m CC), ∀ a, x a * sK m CC ^ B = ik (g a) ∧ ∃ K, 0 ≤ K ∧ HLe β r (g a) K := by
  choose K A g e hg using hx
  refine ⟨∑ a, A a, fun a => MvPowerSeries.X 0 ^ (∑ b, A b - A a) * g a, fun a => ?_⟩
  have h1 := NLe_shift hr (e a) (hg a) (∑ b, A b - A a)
  have h2 : A a ≤ ∑ b, A b := Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  rw [Nat.add_sub_cancel' h2] at h1
  exact ⟨h1.1, _, le_max_right _ 0, HLe_mono h1.2 (le_max_left _ _)⟩

theorem exists_restricted_linear_relation (hr : ∀ i, 0 ≤ r i) (T : Finset (Fin (m + 1) → Fin h → ℤ_[p]))
    (hT : ∀ (g0 : PS m CC) (K : ℝ), 0 ≤ K → HLe β r g0 K → ∃ g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC,
      g0 = ∑ a ∈ T, br β a * g a ∧ ∀ a, HasGaussNormLe r (g a) K)
    {α ι : Type} [Fintype α] [Fintype ι] (hc : Fintype.card ι * T.card < Fintype.card α)
    (x : α → ι → LeafSeriesFractionField m CC) (hx : ∀ a i, MemLocalizationAwayS β r (x a i)) :
    ∃ c : α → PS m CC, (∀ a, MvPowerSeries.IsRestricted r (c a)) ∧ (∃ a, c a ≠ 0) ∧
      ∀ i, ∑ a, ik (c a) * x a i = 0 := by
  obtain ⟨B, g, hg⟩ := exists_common_denominator_pow_s hr (fun z : α × ι => x z.1 z.2) fun z => hx _ _
  choose e K hK hH using hg
  choose G e' hG using fun z => hT (g z) (K z) (hK z) (hH z)
  obtain ⟨c, ⟨a0, h0⟩, hrel⟩ := exists_nontrivial_relation_of_card_lt (P := MvPowerSeries.IsRestricted.subring r) (α := α) (ι := ι × T)
    (by simpa using hc) fun a z => ⟨G (a, z.1) z.2, (hG (a, z.1) z.2).1⟩
  refine ⟨fun a => c a, fun a => (c a).2, ⟨a0, fun h' => h0 (Subtype.ext h')⟩, fun i => ?_⟩
  have h1 : ∀ t ∈ T, ∑ a, (c a : PS m CC) * G (a, i) t = 0 := fun t ht => by
    have := congrArg Subtype.val (hrel (i, ⟨t, ht⟩))
    simpa using this
  have h2 : ∑ a, (c a : PS m CC) * g (a, i) = 0 := by
    simp only [e', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t ht => ?_
    have : ∑ a, (c a : PS m CC) * (br β t * G (a, i) t) = br β t * ∑ a, (c a : PS m CC) * G (a, i) t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, h1 t ht, mul_zero]
  have h3 : (∑ a, ik (c a : PS m CC) * x a i) * sK m CC ^ B = 0 := by
    rw [Finset.sum_mul, ← map_zero (ik : PS m CC →+* LeafSeriesFractionField m CC), ← h2, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc, e (a, i), map_mul]
  exact (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ fractionCoord_ne_zero)

end
end AbsoluteGrothendieck.DiscClassDeformation.PartDimensions
