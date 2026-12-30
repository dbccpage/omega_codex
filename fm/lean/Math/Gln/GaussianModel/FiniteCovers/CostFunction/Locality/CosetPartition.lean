import Gln.GaussianModel.FiniteCovers.CostFunction.FineFunctions

noncomputable section
namespace FiniteCoverTheory.Cost.Locality
open GaussianFoundations MeasureTheory Set Filter Metric

variable (Z : Flow) [Linear Z]

theorem exists_net : ∃ C : ℕ, ∀ r ∈ Ioc (0 : ℝ) 1, ∃ (n : ℕ) (p : Fin n → Z), n ≤ 3 * (C / r) ^ C ∧ ∀ z, |Z.pos z| ≤ 2 → ∃ i, dist z (p i) ≤ 2 * r := by
  obtain ⟨C, h⟩ := Linear.exists_cells Z
  refine ⟨C, fun r m => ?_⟩
  obtain ⟨n, U, l, -, a, d⟩ := h r m 0 3 (by norm_num)
  refine ⟨n, fun i => Classical.epsilon (· ∈ U i), l, fun z b => ?_⟩
  obtain ⟨y, ⟨i, u⟩, k⟩ := (Measure.dense_of_ae a).exists_dist_lt z m.1
  have := d i y u _ (Classical.epsilon_spec (p := (· ∈ U i)) ⟨y, u⟩) (by have := Z.abs_pos_sub_le z y; grind)
  exact ⟨i, by grw [dist_triangle z y]; linarith⟩

theorem exists_cosets : ∃ C : ℕ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ S : Subgroup Z, ∃ (n : ℕ) (V : Fin n → Set Z),
    IsFine (Z.pos ⁻¹' Icc (-2) 2) (240 * (C / r) ^ C / r) V ∧ (∀ j, ∀ z ∈ V j, ∀ s ∈ S, z * s ∈ V j) ∧
      ∀ j, ∀ z ∈ V j, ∀ y ∈ V j, |Z.pos z| ≤ 2 → ∃ s ∈ S, dist z (y * s) ≤ 5 * r := by
  obtain ⟨C, h⟩ := exists_net Z
  refine ⟨C, fun r m S => ?_⟩
  obtain ⟨n, p, l, net⟩ := h r m
  obtain ⟨k, V, fine, near, same⟩ := exists_grid (fun i z => infDist z {y | (p i)⁻¹ * y ∈ S}) (fun _ => continuous_infDist_pt _)
    (Z.isCompact_preimage_pos (isCompact_Icc (a := -2) (b := 2))).isBounded m.1 m.2
    fun i x _ y _ => (lipschitz_infDist_pt _).dist_le_mul y x
  refine ⟨k, V, fine.mono subset_rfl ?_, fun j z v s u => same j z v _ fun i => ?_, fun j z v y w b => ?_⟩
  · rw [measureReal_def, Z.volume_preimage_pos measurableSet_Icc]
    exact div_le_div_of_nonneg_right (by norm_num; linarith) m.1.le
  · rw [← infDist_image (isometry_mul_right s)]; congr 1; ext y
    simp [← mul_assoc, mul_mem_cancel_right (inv_mem u)]
  obtain ⟨i, d⟩ := net z b
  have self : p i ∈ {y | (p i)⁻¹ * y ∈ S} := by simp
  obtain ⟨q, u, e⟩ := (infDist_lt_iff (x := y) (r := 3 * r) ⟨_, self⟩).1
    (by linarith [infDist_le_dist_of_mem (x := z) self, (abs_lt.1 (near j z v y w i)).1])
  refine ⟨_, inv_mem u, ?_⟩
  rw [← dist_mul_right y q ((p i)⁻¹ * q)⁻¹, show q * ((p i)⁻¹ * q)⁻¹ = p i by group] at e
  grw [dist_triangle_right _ _ (p i)]; linarith

theorem exists_tubes : ∃ C : ℕ, 1 ≤ C ∧ ∀ y : ℕ, 1 ≤ y → ∃ c : Z → Z, Fine 2 (C * y) c ∧ ∀ S : Subgroup Z, ∃ t : Z → Set Z,
    (∀ z z', |Z.pos z| ≤ 1 → |Z.pos z'| ≤ 1 → t (c z) = t (c z') → ∃ s ∈ S, dist z (z' * s) ≤ 7 * 2⁻¹ ^ y) ∧
      ∀ u ∈ S, volume {z | |Z.pos z| ≤ 1 ∧ |Z.pos (z * u)| ≤ 1 ∧ t (c z) ≠ t (c (z * u))} ≤ .ofReal (2⁻¹ ^ y) := by
  obtain ⟨C, h⟩ := exists_cosets Z
  obtain ⟨D, centres⟩ := exists_centres Z
  refine ⟨C + 2 + (960 * C ^ C + 2 + D), by omega, fun y one => ?_⟩
  obtain ⟨c, fine, near⟩ := centres 2 (y * (C + 2) + 960 * C ^ C)
  refine ⟨c, fine.mono (by simp) (by norm_cast; nlinarith [Nat.zero_le (C ^ C), Nat.zero_le D]), fun S => ?_⟩
  have r : (2⁻¹ : ℝ) ^ y ∈ Ioc 0 1 := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  set ρ := (2⁻¹ : ℝ) ^ (y * (C + 2) + 960 * C ^ C) with e
  have p : 0 < ρ := by positivity
  have l : ρ ≤ 2⁻¹ ^ y := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_add_right (Nat.le_mul_of_pos_right _ (by omega)))
  replace near {z} (b : |Z.pos z| ≤ 1) := near z (b.trans (by norm_num))
  obtain ⟨n, V, F, inv, diam⟩ := h _ r S
  have uniq {i j z} (a : z ∈ V i) (b : z ∈ V j) : i = j := by_contra fun n => (F.disjoint n).notMem_of_mem_left a b
  refine ⟨fun z => {z' | z' = z ∨ ∃ j, z ∈ V j ∧ z' ∈ V j}, fun z z' b b' e => ?_, fun u m => ?_⟩
  · obtain ⟨s, m, d⟩ : ∃ s ∈ S, dist (c z) (c z' * s) ≤ 5 * 2⁻¹ ^ y := by
      obtain e | ⟨j, v, w⟩ := (Set.ext_iff.1 e (c z')).2 (.inl rfl)
      exacts [⟨1, one_mem _, by simp [e]⟩, diam j _ v _ w (by have := near b; have := Z.abs_pos_sub_le (c z) z; grind)]
    refine ⟨s, m, ?_⟩
    grw [dist_triangle4 z (c z) (c z' * s), dist_mul_right, dist_comm z, near b, near b']; linarith
  let E := Z.pos ⁻¹' Icc (-2) 2 ∩ edge V (2 * ρ)
  have inside {z} (b : |Z.pos z| ≤ 1) (n : z ∉ E) : ∃ j, z ∈ V j ∧ c z ∈ V j := by
    obtain ⟨j, s⟩ := not_forall_not.1 fun k => n ⟨abs_le.1 (b.trans one_le_two), k⟩
    exact ⟨j, s (mem_ball_self (by positivity)), s ((near b).trans_lt (by linarith))⟩
  refine le_trans (measure_mono (t := E ∪ (· * u) ⁻¹' E) fun z ⟨b, b', k⟩ => by_contra fun n => k ?_) ?_
  · obtain ⟨i, a, a'⟩ := inside b (n <| .inl ·)
    obtain ⟨j, d, d'⟩ := inside b' (n <| .inr ·)
    obtain rfl := uniq (inv i z a u m) d
    have k {z} (v : z ∈ V i) : {z' | z' = z ∨ ∃ j, z ∈ V j ∧ z' ∈ V j} = V i :=
      Set.ext fun z' => ⟨by rintro (rfl | ⟨j, a, b⟩); exacts [v, uniq a v ▸ b], fun w => .inr ⟨i, v, w⟩⟩
    exact (k a').trans (k d').symm
  grw [measure_union_le, measure_preimage_mul_right, show volume E ≤ _ from F.le _ (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have k : (960 * C ^ C : ℝ) * 2⁻¹ ^ (960 * C ^ C) ≤ 1 := by
    rw [inv_pow]; exact mul_inv_le_one_of_le₀ (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left r.1.le k)
  rw [e, pow_add, pow_mul _ y, div_pow]
  generalize (2⁻¹ : ℝ) ^ (960 * C ^ C) = a
  generalize (2⁻¹ : ℝ) ^ y = b at r
  have := r.1; field_simp; ring

end FiniteCoverTheory.Cost.Locality
