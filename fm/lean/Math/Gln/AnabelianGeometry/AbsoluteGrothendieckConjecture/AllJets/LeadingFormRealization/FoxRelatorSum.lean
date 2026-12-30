import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.LeadingFormRealization.BoundedDegreeFunctions

namespace AbsoluteGrothendieck.DepthThreeToAllJets.LeadingFormRealization₂
open AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable {G K : Type} [Group G] [Field K] {g : ℕ} (b : Fin g × Bool → G) (P : Fin g → G)

def foxRelatorSum (m : Fin g × Bool → G → K) (w : G) : K :=
  ∑ i : Fin g, (m (i, false) (w * P i) + m (i, true) (w * P i * b (i, false)) -
    m (i, false) (w * P i * b (i, false) * b (i, true) * (b (i, false))⁻¹) -
    m (i, true) (w * P i * (b (i, false) * b (i, true) * (b (i, false))⁻¹ * (b (i, true))⁻¹)))

theorem leftDifference_foxRelatorSum (m : Fin g × Bool → G → K) (l : List G) (y : G) :
    iteratedDifferenceAt₂ l (foxRelatorSum b P m) y = foxRelatorSum b P (fun r => iteratedDifferenceAt₂ l (m r)) y := by
  simp only [iteratedDifferenceAt₂, foxRelatorSum, iteratedDifference_sum, iteratedDifference_sub₂, iteratedDifference_add₂, mul_assoc]

theorem foxRelatorSum_Q {m : Fin g × Bool → G → K} {j : ℕ} (H : ∀ r, iteratedDifferenceDegreeLT (j + 1) (m r)) : iteratedDifferenceDegreeLT j (foxRelatorSum b P m) := by
  intro l hl y
  rw [leftDifference_foxRelatorSum]
  simp [foxRelatorSum, leftDifference_const_of_boundedDegree (H _) hl]

theorem foxRelatorSum_lead {m : Fin g × Bool → G → K} {j : ℕ} (H : ∀ r, iteratedDifferenceDegreeLT (j + 2) (m r)) {l : List G} (hl : l.length = j) :
    dif l (foxRelatorSum b P m) =
      ∑ i : Fin g, (dif (l ++ [b (i, false)]) (m (i, true)) - dif (l ++ [b (i, true)]) (m (i, false))) := by
  have h1 : ∀ r v y, iteratedDifferenceAt₂ l (m r) (v * y) = iteratedDifferenceAt₂ l (m r) v + iteratedDifferenceAt₂ l (m r) y - iteratedDifferenceAt₂ l (m r) 1 := fun r v y => by
    linear_combination iteratedDifferenceAt_mul_sub (H r) hl v y
  have h2 : ∀ r v, iteratedDifferenceAt₂ l (m r) v⁻¹ = 2 * iteratedDifferenceAt₂ l (m r) 1 - iteratedDifferenceAt₂ l (m r) v := fun r v => by
    have := h1 r v v⁻¹
    rw [mul_inv_cancel] at this
    linear_combination -this
  rw [← leftDifference_apply_one, leftDifference_foxRelatorSum, foxRelatorSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← leftDifference_apply_one, ← leftDifference_apply_one, leftDifference_append_singleton, leftDifference_append_singleton]
  simp only [h1, h2]
  ring

theorem foxRelatorSum_sub (m m' : Fin g × Bool → G → K) (w : G) :
    foxRelatorSum b P (fun r z => m r z - m' r z) w = foxRelatorSum b P m w - foxRelatorSum b P m' w := by
  simp only [foxRelatorSum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem additive_map_one_and_map_inv {x : G → K} (hx : ∀ u v, x (u * v) = x u + x v) : x 1 = 0 ∧ ∀ u, x u⁻¹ = -x u := by
  have h1 : x 1 = 0 := by simpa using hx 1 1
  refine ⟨h1, fun u => ?_⟩
  have := hx u u⁻¹
  rw [mul_inv_cancel, h1] at this
  linear_combination -this

theorem boundedDegree_three_quadratic {φ x : G → K} (hφ : ∀ u v, φ (u * v) = φ u + φ v) (hx : ∀ u v, x (u * v) = x u + x v) (s t : K) :
    iteratedDifferenceDegreeLT 3 fun w => φ w * x w - s * x w ^ 2 + t * x w := by
  intro l hl y
  obtain ⟨a, a', a'', rfl⟩ := List.length_eq_three.1 hl
  simp only [iteratedDifferenceAt₂, dif, hφ, hx]
  ring

theorem boundedDegree_two_linear {x : G → K} (hx : ∀ u v, x (u * v) = x u + x v) (t : K) : iteratedDifferenceDegreeLT 2 fun w => t * x w := by
  intro l hl y
  obtain ⟨a, a', rfl⟩ := List.length_eq_two.1 hl
  simp only [iteratedDifferenceAt₂, dif, hx]
  ring

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace K] [IsTopologicalRing K] {N : Subgroup G}

theorem continuousRightInvariant_foxRelatorSum [N.Normal] {m : Fin g × Bool → G → K} (H : ∀ r, continuousRightInvariant N (m r)) : continuousRightInvariant N (foxRelatorSum b P m) := by
  have h1 := fun r v => continuousRightInvariant_comp_mul_right (H r) v
  refine ⟨continuous_finsetSum _ fun i _ => ?_, fun w n hn => Finset.sum_congr rfl fun i _ => ?_⟩
  · simp only [mul_assoc]
    exact (((h1 _ _).1.add (h1 _ _).1).sub (h1 _ _).1).sub (h1 _ _).1
  · have h2 : ∀ r v, m r (w * (n * v)) = m r (w * v) := fun r v => by
      rw [← mul_assoc]; exact (h1 r v).2 w n hn
    simp only [mul_assoc, h2]

omit [IsTopologicalGroup G] in
theorem exists_primitive_of_degree_le_one [CharZero K] {e x : G → K} {k : ℕ} (hk : k ≤ 2) (he : continuousRightInvariant N e) (H : iteratedDifferenceDegreeLT k e) (hx0 : continuousRightInvariant N x)
    (hx : ∀ u v, x (u * v) = x u + x v) {a : G} (ha : x a = 1) :
    ∃ F : G → K, continuousRightInvariant N F ∧ iteratedDifferenceDegreeLT (k + 1) F ∧ (∀ w, F (w * a) - F w = e w) ∧
      ∀ w u v, F (w * (u * v * u⁻¹ * v⁻¹)) = F w := by
  have H2 : iteratedDifferenceDegreeLT 2 e := by
    interval_cases k
    exacts [boundedDegree_succ (boundedDegree_succ H), boundedDegree_succ H, H]
  have hφ : ∀ u v, e (u * v) - e 1 = (e u - e 1) + (e v - e 1) := fun u v => by
    have := iteratedDifferenceAt_mul_sub (j := 0) H2 (l := []) rfl u v
    simp only [iteratedDifferenceAt₂, dif, one_mul] at this
    linear_combination this
  obtain ⟨φ, hφe⟩ : ∃ φ : G → K, ∀ u, φ u = e u - e 1 := ⟨_, fun _ => rfl⟩
  simp only [← hφe] at hφ
  refine ⟨fun w => φ w * x w - φ a / 2 * x w ^ 2 + (e 1 - φ a / 2) * x w, ⟨?_, fun w n hn => ?_⟩, ?_,
    fun w => ?_, fun w u v => ?_⟩
  · have := he.1
    have := hx0.1
    simp only [hφe]
    fun_prop
  · simp only [hφe, he.2 w n hn, hx0.2 w n hn]
  · interval_cases k
    · have h0 : ∀ u, e u = 0 := fun u => by simpa [iteratedDifferenceAt₂, dif] using H [] rfl u
      intro l _ y
      simp only [iteratedDifferenceAt₂, hφe, h0, sub_self, zero_mul, zero_div, add_zero, iteratedDifference_zero₂]
    · have h0 : ∀ u, φ u = 0 := fun u => by
        have := leftDifference_const_of_boundedDegree H (l := []) rfl u
        simp only [iteratedDifferenceAt₂, dif, one_mul] at this
        rw [hφe, this, sub_self]
      simpa only [h0, zero_mul, zero_div, sub_zero, zero_add] using boundedDegree_two_linear hx (e 1)
    · exact boundedDegree_three_quadratic hφ hx _ _
  · simp only [hφ, hx, ha]
    rw [show e w = φ w + e 1 by rw [hφe, sub_add_cancel]]
    ring
  · simp only [hφ, hx, (additive_map_one_and_map_inv hφ).2, (additive_map_one_and_map_inv hx).2]
    ring
end
end AbsoluteGrothendieck.DepthThreeToAllJets.LeadingFormRealization₂
