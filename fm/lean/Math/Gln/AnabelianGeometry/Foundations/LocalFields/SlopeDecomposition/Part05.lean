import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.TailEstimate
import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.Part04
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K}
open scoped ZeroAtInfty

theorem s5_holds : S5 := by
  intro K _ _ _ si hs Φ hΦ
  obtain ⟨D, la, G, li, nl, -, hS⟩ := s4_holds K si hs Φ hΦ
  obtain ⟨φ, f1, f2⟩ := exists_semilinear_operator_of_hasDecayingEntries hs hΦ
  obtain ⟨h0, v, v0, v1⟩ := exists_dual_sequences_of_linearIndependent li
  choose l hl using fun i => exists_linearForm_eq_tsum_of_isNullSequence (nl i)
  let w : Fin D → C₀(ℕ, K) := fun j => zeroAtInftyOfNull (v j) (Nul_iff_eventually_norm_le.2 fun ε he =>
    ⟨h0, fun n hn => by rw [v0 j n hn]; simpa using he.le⟩)
  have lw : ∀ i j, l i (w j) = if i = j then 1 else 0 := fun i j => (hl _ _).trans (v1 i j)
  have S : ∀ m, Tendsto (fun n => φ^[n] m) atTop (nhds 0) ↔ ∀ i, l i m = 0 := fun m => by
    rw [← Sm_iff_tendsto_iterate_zero f1, hS _ (zeroAtInfty_null m)]; simp only [hl]
  let p : C₀(ℕ, K) →ₗ[K] C₀(ℕ, K) := LinearMap.id - ∑ j, (l j).smulRight (w j)
  have pa : ∀ m, p m = m - ∑ j, l j m • w j := fun m => by simp [p]
  have pS := fun m => (S (p m)).2 fun i => by simp [pa, map_sum, lw]
  set B := ∑ j, ‖φ (w j)‖ with hB
  have B0 : 0 ≤ B := by positivity
  have e0 : 0 < 1 / (2 * (1 + B)) := by positivity
  obtain ⟨h1, hh1⟩ := hΦ _ e0
  choose N hN using fun i => Nul_iff_eventually_norm_le.1 (nl i) _ e0
  obtain ⟨h2, hh2⟩ := (Set.finite_range N).bddAbove
  obtain ⟨a, a0, ha⟩ := exists_uniform_norm_iterate_le hs φ f2 (Finset.range (h1 + h2)) (fun u => p (zeroAtInftySingle u)) (fun _ => pS _)
    fun m hm => by
      set t := m - ∑ u ∈ Finset.range (h1 + h2), m u • zeroAtInftySingle u with ht
      have ta : ∀ n, t n = if n < h1 + h2 then 0 else m n := fun n => by
        rw [ht, ZeroAtInftyContinuousMap.sub_apply, zeroAtInfty_finset_sum_apply]
        simp only [ZeroAtInftyContinuousMap.smul_apply, zeroAtInftySingle_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_range]
        split_ifs <;> simp
      have t1 : ∀ n, ‖t n‖ ≤ ‖m‖ := fun n => by
        rw [ta]; split_ifs; exacts [by simp, zeroAtInfty_norm_apply_le _ _]
      refine ⟨m, p t, zeroAtInfty_norm_apply_le m, ?_, ?_, pS _⟩
      · simp only [ht, map_sub, map_sum, map_smul, sub_add_cancel]
        simp [pa, (S m).1 hm]
      · rw [pa, map_sub, map_sum, show ‖m‖ / 2 = 1 / (2 * (1 + B)) * ‖m‖ + 1 / (2 * (1 + B)) * ‖m‖ * B by
          field_simp]
        refine norm_sub_le_of_le (zeroAtInfty_norm_le_of_forall_le _ (by positivity) fun u => ?_) ?_
        · rw [f1]
          exact norm_tsum_mul_tail_le (h := h1 + h2) e0.le (fun n hn => (hh1 n (by omega) u).2)
            (fun n => (hs _).trans_le (t1 n)) fun n hn => by rw [ta, if_pos hn, map_zero]
        · refine (norm_sum_le_of_le _ fun j _ => ?_).trans_eq (Finset.mul_sum ..).symm
          rw [f2, norm_smul, hs, hl]
          gcongr
          exact norm_tsum_mul_tail_le (h := h1 + h2) e0.le
            (fun n hn => hN j n ((hh2 ⟨j, rfl⟩).trans (by omega))) t1 fun n hn => by rw [ta, if_pos hn]
  obtain ⟨n, hn⟩ := eventually_atTop.1 (a0.eventually (ge_mem_nhds one_pos))
  refine ⟨n, fun i hi m hm h u => ?_⟩
  have := (zeroAtInfty_norm_apply_le _ u).trans (ha i (zeroAtInftyOfNull m hm.1) ((Sm_iff_tendsto_iterate_zero f1 _).1 hm))
  rw [coe_iterate_eq_iterate_ap f1] at this
  exact this.trans (mul_le_one₀ (hn i hi) (norm_nonneg _) (zeroAtInfty_norm_le_of_forall_le _ zero_le_one h))

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
