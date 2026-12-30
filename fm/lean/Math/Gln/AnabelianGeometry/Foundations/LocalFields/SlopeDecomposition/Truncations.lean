import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.BoundedRadius
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {si : K ≃+* K} {π : K}
open scoped ZeroAtInfty

theorem truncation_approx_blockTriangular [CompleteSpace K] (s4 : S4) (s5 : S5) (hs : ∀ x, ‖si x‖ = ‖x‖) (h0 : π ≠ 0) (h1 : ‖π‖ < 1)
    (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n) {Φ : ℕ → ℕ → K} (hΦ : HasDecayingEntries Φ) :
    ∃ (D : ℕ) (G : GL (Fin D) K) (C : ℝ), 1 ≤ C ∧ ∀ ε > 0, ∃ h1, ∀ h, h1 ≤ h →
      ∃ (n : ℕ) (Q1 : Matrix (Fin h) (Fin D) K) (Q2 : Matrix (Fin h) (Fin n) K) (R1 : Matrix (Fin D) (Fin h) K)
        (R2 : Matrix (Fin n) (Fin h) K),
        fromCols Q1 Q2 * fromRows R1 R2 = 1 ∧ fromRows R1 R2 * fromCols Q1 Q2 = 1 ∧
        (∀ i j, ‖Q1 i j‖ ≤ C) ∧ (∀ i j, ‖Q2 i j‖ ≤ C) ∧ (∀ i j, ‖R1 i j‖ ≤ C) ∧ (∀ i j, ‖R2 i j‖ ≤ C) ∧
        (∀ i j, ‖(R1 * (Matrix.of fun u w : Fin h => Φ u w) - G.val * R1.map si) i j‖ ≤ ε) ∧
        ∀ i j, ‖(R2 * (Matrix.of fun u w : Fin h => Φ u w) * Q2.map si) i j‖ ≤ 1 := by
  obtain ⟨D, la, G, li, nl, hG, hS⟩ := s4 K si hs Φ hΦ
  obtain ⟨φ, f1, f2⟩ := exists_semilinear_operator_of_hasDecayingEntries hs hΦ
  obtain ⟨r, r0, hr⟩ := exists_radius_norm_iterate_le_one hs hΦ f1 (s5 K si hs Φ hΦ)
  obtain ⟨k0, v, v0, v1⟩ := exists_dual_sequences_of_linearIndependent li
  choose bl _ hbl using fun i => exists_norm_le_of_isNullSequence (nl i)
  choose bv _ hbv using fun j => exists_norm_le_of_isNullSequence (m := v j) (Nul_iff_eventually_norm_le.2 fun ε he =>
    ⟨k0, fun n hn => by rw [v0 j n hn]; simpa using he.le⟩)
  obtain ⟨b', hb'⟩ := (Set.finite_range fun i => max (bl i) (bv i)).bddAbove
  obtain ⟨b, b1, lb, vb⟩ : ∃ b : ℝ, 1 ≤ b ∧ (∀ i u, ‖la i u‖ ≤ b) ∧ ∀ i u, ‖v i u‖ ≤ b :=
    ⟨max 1 b', le_max_left _ _,
      fun i u => le_max_of_le_right ((hbl i u).trans ((le_max_left _ _).trans (hb' ⟨i, rfl⟩))),
      fun i u => le_max_of_le_right ((hbv i u).trans ((le_max_right _ _).trans (hb' ⟨i, rfl⟩)))⟩
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm K (b * b / r)
  refine ⟨D, G, max b ‖c‖, le_max_of_le_left b1, fun ε he => ?_⟩
  obtain ⟨η, η0, η1, η2⟩ : ∃ η > 0, b * (b * η * 1) ≤ r ∧ b * η ≤ ε := by
    refine ⟨min (r / (b * b)) (ε / b), by positivity, ?_, ?_⟩
    · rw [mul_one, ← mul_assoc, ← le_div_iff₀' (by positivity)]; exact min_le_left _ _
    · rw [← le_div_iff₀' (by positivity)]; exact min_le_right _ _
  obtain ⟨k1, hk⟩ := hΦ η η0
  refine ⟨k0 + k1, fun h hh => ?_⟩
  obtain ⟨ex, x1, x2⟩ := exists_zeroAtInfty_extendByZero (K := K) h
  let Q1 : Matrix (Fin h) (Fin D) K := Matrix.of fun u j => v j u
  let R1 : Matrix (Fin D) (Fin h) K := Matrix.of fun i u => la i u
  set F := Matrix.of fun u w : Fin h => Φ u w with hF
  have xb : ∀ x {a : ℝ}, 0 ≤ a → (∀ u, ‖x u‖ ≤ a) → ∀ u, ‖ex x u‖ ≤ a := fun x a ha hx u => by
    by_cases hu : u < h
    · exact (x1 x ⟨u, hu⟩).symm ▸ hx _
    · rw [x2 x u (by omega)]; simpa
  have xS : ∀ x, R1 *ᵥ x = 0 → HasNullIterates si Φ (ex x) := fun x hx => (hS _ (zeroAtInfty_null _)).2 fun i => by
    rw [tsum_eq_sum_fin_of_eq_zero (h := h) _ fun u hu => by rw [x2 x u hu, mul_zero]]
    simp only [x1]; exact congrFun hx i
  have e11 : R1 * Q1 = 1 := by
    ext i j
    rw [Matrix.one_apply, ← v1, tsum_eq_sum_fin_of_eq_zero (h := h) _ fun u hu => by rw [v0 j u (by omega), mul_zero]]
    rfl
  obtain ⟨n, Q2, R2, q1, q2, cl, k, bR⟩ := exists_complement_basis_lattice h0 h1 hd
    (fun x => R1 *ᵥ x = 0 ∧ ∀ i u, ‖φ^[i] (ex x) u‖ ≤ 1)
    (fun x y hx hy => ⟨by rw [mulVec_add, hx.1, hy.1, add_zero], fun i u => by
      rw [map_add, iterate_map_add]; exact ultrametric_norm_add_le₆ (hx.2 i u) (hy.2 i u)⟩)
    (fun c x hc hx => ⟨by rw [mulVec_smul, hx.1, smul_zero], fun i u => by
      rw [map_smul, iterate_smul_of_semilinear φ f2, ZeroAtInftyContinuousMap.smul_apply, norm_smul, norm_iterate_eq hs]
      exact mul_le_one₀ hc (norm_nonneg _) (hx.2 i u)⟩)
    (fun x hx u => x1 x u ▸ hx.2 0 u) Q1 R1 e11 (fun x hx => hx.1) r0
    (fun x hx hb => ⟨hx, hr _ (xS x hx) (xb x r0.le hb)⟩) b1 (fun u j => vb j u) (fun i u => lb i u) hc
  have bq : ∀ i j, ‖Q2 i j‖ ≤ 1 := fun i j => (x1 (Q2.col j) i ▸ (cl j).2 0 i : ‖Q2.col j i‖ ≤ 1)
  have E : ∀ i j, ‖(R1 * F - G.val * R1.map si) i j‖ ≤ b * η := fun i w => by
    have s := (summable_mul_of_bounded_of_null (lb i) (b := fun u => Φ u w) (Nul_iff_eventually_norm_le.2 fun ε he => by
      obtain ⟨k, hk⟩ := hΦ ε he; exact ⟨k, fun u hu => (hk u hu w).1⟩)).sum_add_tsum_nat_add h
    rw [hG, ← Fin.sum_univ_eq_sum_range (fun u => la i u * Φ u w)] at s
    have : (R1 * F - G.val * R1.map si) i w = -∑' u, la i (u + h) * Φ (u + h) w := by
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_eq_iff_eq_add, eq_neg_add_iff_add_eq, add_comm]
      exact s
    rw [this, norm_neg]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun u => ?_
    rw [norm_mul]; exact mul_le_mul (lb _ _) (hk _ (by omega) _).1 (norm_nonneg _) (by linarith)
  refine ⟨n, Q1, Q2, R1, R2, q1, q2, fun i j => le_max_of_le_left (vb j i),
    fun i j => le_max_of_le_left ((bq i j).trans b1), fun i j => le_max_of_le_left (lb i j),
    fun i j => le_max_of_le_right (bR i j), fun i j => (E i j).trans η2, fun i j => ?_⟩
  rw [Matrix.mul_assoc]
  set y := F *ᵥ fun w => si (Q2.col j w) with hy
  have pr : R1 *ᵥ (y - Q1 *ᵥ (R1 *ᵥ y)) = 0 := by
    rw [mulVec_sub, mulVec_mulVec (R1 *ᵥ y), e11, one_mulVec, sub_self]
  refine k y ⟨pr, fun m u => ?_⟩ i
  have ry : R1 *ᵥ y = (R1 * F - G.val * R1.map si) *ᵥ fun w => si (Q2.col j w) := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← map_mulVec_eq_map_mulVec_map₂, (cl j).1]
    simp [hy, ← Pi.zero_def]
  have S : HasNullIterates si Φ ⇑(φ (ex (Q2.col j)) - ex (y - Q1 *ᵥ (R1 *ᵥ y))) := by
    have := ((tendsto_add_atTop_iff_nat 1).2 ((Sm_iff_tendsto_iterate_zero f1 _).1 (xS _ (cl j).1))).sub
      ((Sm_iff_tendsto_iterate_zero f1 _).1 (xS _ pr))
    rw [Sm_iff_tendsto_iterate_zero f1]
    simpa only [iterate_map_sub, sub_zero, Function.iterate_succ_apply] using this
  have := ultrametric_norm_sub_le₆ ((cl j).2 (m + 1) u) (hr _ S (fun u => ?_) m u)
  · rwa [iterate_map_sub, Function.iterate_succ_apply, ZeroAtInftyContinuousMap.sub_apply, sub_sub_cancel] at this
  rw [ZeroAtInftyContinuousMap.sub_apply, f1]
  by_cases hu : u < h
  · have : ap si Φ (ex (Q2.col j)) u = y ⟨u, hu⟩ := by
      rw [ap, tsum_eq_sum_fin_of_eq_zero (h := h) _ fun u hu => by rw [x2 _ u hu, map_zero, mul_zero]]
      simp only [x1]; rfl
    rw [this, x1 _ ⟨u, hu⟩, Pi.sub_apply, sub_sub_cancel]
    refine (ultrametric_norm_mulVec_apply_le _ _ (by linarith) (by positivity) _ (fun k => vb k u) fun k => ?_).trans η1
    rw [ry]
    exact ultrametric_norm_mulVec_apply_le _ _ (by positivity) zero_le_one _ (E k) fun w => (hs _).trans_le (bq w j)
  · rw [x2 _ u (by omega), sub_zero]
    refine (norm_ap_le hs Φ u (fun w => (hk u (by omega) w).1) _).trans ?_
    have := zeroAtInfty_norm_le_of_forall_le _ zero_le_one ((cl j).2 0)
    have b2 : 1 ≤ b * b := by nlinarith
    simp only [Function.iterate_zero_apply] at this
    nlinarith

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
