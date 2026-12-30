import Gln.ForMathlib.Lie.CompactGroups.Proof.Closed

open Matrix Filter Topology

namespace Science.CompactGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "⟪" X ", " Y "⟫" => traceInner X Y

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem le_of_clusters {l : ι → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ J : Finset ι, (∀ j ∈ J, ∀ k ∉ J, ε < |l j - l k|) → ∑ j ∈ J, l j = 0) (j : ι) :
    l j ≤ (Fintype.card ι + 1) * ε := by
  by_contra! hj
  obtain ⟨k, hk, hk'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := Finset.univ.image fun i => ⌊l i / ε⌋₊)
    (t := Finset.range (Fintype.card ι + 1)) (by rw [Finset.card_range]; exact Nat.lt_succ_of_le Finset.card_image_le)
  · have hk : (k : ℝ) + 1 ≤ Fintype.card ι + 1 := by exact_mod_cast Finset.mem_range.1 hk
    have k0 : (0 : ℝ) ≤ k := by positivity
    have z := h (Finset.univ.filter fun i => (k + 1) * ε ≤ l i) fun a ha b hb => by
      have ha := (Finset.mem_filter.1 ha).2
      have hb : l b < (k + 1) * ε := by simpa using hb
      have : l b < k * ε := by
        by_contra! c
        exact hk' (Finset.mem_image.2 ⟨b, Finset.mem_univ _, (Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) c)
          hε.le)).2 ⟨(le_div_iff₀ hε).2 c, (div_lt_iff₀ hε).2 hb⟩⟩)
      exact lt_abs.2 (.inl (by linarith))
    exact (Finset.sum_pos (fun i hi => lt_of_lt_of_le (by positivity) (Finset.mem_filter.1 hi).2)
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by nlinarith⟩⟩).ne' z

theorem traceInner_self_le_of_lie {𝔨 : LieSubalgebra ℝ (Matrix ι ι ℝ)} (sk : ∀ X ∈ 𝔨, Xᵀ = -X)
    (center : ∀ Z ∈ 𝔨, (∀ X ∈ 𝔨, ⁅X, Z⁆ = 0) → Z = 0) {X : Matrix ι ι ℝ} (hX : X ∈ 𝔨)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ Y ∈ 𝔨, ⟪⁅X, Y⁆, ⁅X, Y⁆⟫ ≤ ε ^ 2 * ⟪Y, Y⟫) :
    ⟪X, X⟫ ≤ Fintype.card ι * ((Fintype.card ι + 1) * ε) ^ 2 := by
  let c : Matrix ι ι ℝ →ₐ[ℝ] Matrix ι ι ℂ := Complex.ofRealAm.mapMatrix
  have hA : (Complex.I • c X).IsHermitian := by
    ext i j
    have := congrFun₂ (sk X hX) i j
    simp only [transpose_apply, Matrix.neg_apply] at this
    simp [c, conjTranspose_apply, this]
  set l := hA.eigenvalues
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.1
  have u1 : star U * U = 1 := hA.eigenvectorUnitary.2.1
  have u2 : U * star U = 1 := hA.eigenvectorUnitary.2.2
  let T : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun Y := star U * c Y * U
      map_add' a b := by rw [map_add, mul_add, add_mul]
      map_smul' r a := by simp }
  have Tm (Y Z) : T (Y * Z) = T Y * T Z := by
    change star U * c (Y * Z) * U = star U * c Y * U * (star U * c Z * U)
    simp only [map_mul, mul_assoc, ← mul_assoc U, u2, one_mul]
  have TX : T X = diagonal fun i => -Complex.I * l i := by
    have := hA.conjStarAlgAut_star_eigenvectorUnitary
    have e : Complex.I • T X = diagonal (RCLike.ofReal ∘ l) := by simpa [T] using this
    ext i j
    have := congrFun₂ e i j
    simp only [Matrix.smul_apply, smul_eq_mul, diagonal_apply, Function.comp_apply] at this ⊢
    have t : T X i j = -Complex.I * (Complex.I * T X i j) := by rw [← mul_assoc]; simp
    rw [t, this]
    split_ifs <;> simp
  have ad (Y j k) : T ⁅X, Y⁆ j k = -Complex.I * (l j - l k) * T Y j k := by
    rw [Ring.lie_def, map_sub, Tm, Tm, TX, Matrix.sub_apply, diagonal_mul, mul_diagonal]
    ring
  have bd (Y j k) : ‖T Y j k‖ ≤ Fintype.card ι ^ 2 * √⟪Y, Y⟫ := by
    have e (a b) : |Y a b| ≤ √⟪Y, Y⟫ := Real.abs_le_sqrt (by
      rw [show ⟪Y, Y⟫ = ∑ a, ∑ b, Y a b * Y a b by
        simp only [traceInner_apply, trace, diag, mul_apply, transpose_apply]; exact Finset.sum_comm, sq]
      exact (Finset.single_le_sum (f := fun b => Y a b * Y a b) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, Y a b * Y a b)
          (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)))
    have u (a b) : ‖U a b‖ ≤ 1 := entry_norm_bound_of_unitary hA.eigenvectorUnitary.2 a b
    change ‖(star U * c Y * U) j k‖ ≤ _
    simp only [mul_apply, Finset.sum_mul]
    refine (norm_sum_le_of_le _ fun b _ => norm_sum_le_of_le (n := fun _ => √⟪Y, Y⟫) _ fun a _ => ?_).trans
      (by simp [sq, mul_assoc])
    rw [norm_mul, norm_mul, star_apply, norm_star]
    have : ‖c Y a b‖ ≤ √⟪Y, Y⟫ := by simpa [c] using e a b
    exact (mul_le_of_le_one_right (by positivity) (u _ _)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (u _ _)).trans this)
  have van (Y) (hY : Y ∈ 𝔨) (j k) (hjk : ε < |l j - l k|) : T Y j k = 0 := by
    have it (m : ℕ) : ∃ Z ∈ 𝔨, √⟪Z, Z⟫ ≤ ε ^ m * √⟪Y, Y⟫ ∧ ‖T Z j k‖ = |l j - l k| ^ m * ‖T Y j k‖ := by
      induction m with
      | zero => exact ⟨Y, hY, by simp, by simp⟩
      | succ m ih =>
        obtain ⟨Z, hZ, a, b⟩ := ih
        refine ⟨_, 𝔨.lie_mem hX hZ, (Real.sqrt_le_sqrt (h Z hZ)).trans ?_, ?_⟩
        · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε.le, pow_succ', mul_assoc]
          gcongr
        · rw [ad, norm_mul, norm_mul, b, ← Complex.ofReal_sub, Complex.norm_real, pow_succ']
          simp [mul_assoc]
    have p : 0 < |l j - l k| := hε.trans hjk
    refine norm_le_zero_iff.1 (ge_of_tendsto' (x := atTop)
      (f := fun m : ℕ => (ε / |l j - l k|) ^ m * (Fintype.card ι ^ 2 * √⟪Y, Y⟫)) ?_ fun m => ?_)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one p).2 hjk)).mul_const _
    · obtain ⟨Z, -, a, b⟩ := it m
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, ← b, mul_left_comm]
      exact (bd Z j k).trans (by gcongr)
  have cl (J : Finset ι) (hJ : ∀ j ∈ J, ∀ k ∉ J, ε < |l j - l k|) : ∑ j ∈ J, l j = 0 := by
    let f : Matrix ι ι ℝ →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ ∑ j ∈ J, (entryLinearMap ℝ ℂ j j) ∘ₗ T
    have : f X = 0 := (Submodule.span_le (p := LinearMap.ker f)).2 (by
      rintro _ ⟨Y, hY, Z, hZ, rfl⟩
      have e {Y Z} (hY : Y ∈ 𝔨) : ∑ j ∈ J, (T Y * T Z) j j = ∑ j ∈ J, ∑ k ∈ J, T Y j k * T Z k j :=
        Finset.sum_congr rfl fun j hj => (Finset.sum_subset J.subset_univ fun k _ hk =>
          mul_eq_zero_of_left (van Y hY j k (hJ j hj k hk)) _).symm
      have : ∑ j ∈ J, T ⁅Y, Z⁆ j j = 0 := by
        simp only [Ring.lie_def, map_sub, Tm, Matrix.sub_apply, Finset.sum_sub_distrib, e hY, e hZ]
        rw [Finset.sum_comm, sub_eq_zero]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
      simpa [f] using congrArg Complex.im this) (mem_span_lie sk center hX)
    simpa [f, TX] using this
  have e : ⟪X, X⟫ = ∑ j, l j ^ 2 := by
    have a : (T (X * X)).trace = (c (X * X)).trace := by
      change (star U * c (X * X) * U).trace = _
      rw [trace_mul_cycle, u2, one_mul]
    rw [Tm, TX, diagonal_mul_diagonal, trace_diagonal] at a
    have b : ((X * X).trace : ℂ) = (c (X * X)).trace := by simp [c, trace]
    rw [traceInner_apply, sk X hX, neg_mul, trace_neg, neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
    refine Complex.ofReal_injective ((b.trans a.symm).trans ?_)
    push_cast
    exact Finset.sum_congr rfl fun j _ => by linear_combination (l j : ℂ) ^ 2 * Complex.I_mul_I
  rw [e, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => sq_le_sq' ?_ (le_of_clusters hε cl j)
  exact neg_le.1 (le_of_clusters (l := fun j => -l j) hε (fun J hJ => by
    rw [Finset.sum_neg_distrib, cl J fun a ha b hb => by simpa [abs_sub_comm, neg_add_eq_sub] using hJ a ha b hb,
      neg_zero]) j)

end Science.CompactGroups
