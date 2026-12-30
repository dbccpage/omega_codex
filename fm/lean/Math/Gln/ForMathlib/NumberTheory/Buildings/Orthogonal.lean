import Gln.ForMathlib.NumberTheory.Buildings.Norm

open Module

namespace Science.Buildings

universe u

variable {K : Type*} [NormedField K]

theorem Generates.pos {ϖ : K} (h : Generates ϖ) : 0 < ‖ϖ‖ := norm_pos_iff.2 h.ne_zero

private theorem exists_generates [IsUltrametricDist K]
    [(NormedField.valuation (K := K)).IsRankOneDiscrete] : ∃ ϖ : K, Generates ϖ := by
  let v := NormedField.valuation (K := K)
  obtain ⟨ϖ, hϖ⟩ := Valuation.IsRankOneDiscrete.generator_mem_range K v
  have h₀ : v ϖ ≠ 0 := hϖ ▸ Units.ne_zero _
  have h₁ : v ϖ < 1 := hϖ ▸ Valuation.IsRankOneDiscrete.generator_lt_one v
  refine ⟨ϖ, by simpa using h₀, h₁, fun a ha => ?_⟩
  have h₂ : Units.mk0 (v a) (by simpa using ha) ∈
      Subgroup.zpowers (Valuation.IsRankOneDiscrete.generator v) := by
    rw [Valuation.IsRankOneDiscrete.generator_zpowers_eq_valueGroup]
    exact MonoidWithZeroHom.mem_valueGroup _ ⟨a, rfl⟩
  obtain ⟨m, hm⟩ := h₂
  have := congrArg (fun u : NNRealˣ => ((u : NNReal) : ℝ)) hm
  simp only [Units.val_zpow_eq_zpow_val, ← hϖ, NNReal.coe_zpow] at this
  exact ⟨m, this.symm⟩

private theorem finite_zpow {q a b t : ℝ} (h₀ : 0 < q) (h₁ : q < 1) (ha : 0 < a) (ht : 0 < t) :
    {m : ℤ | a ≤ q ^ m * t ∧ q ^ m * t ≤ b}.Finite := by
  obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one (div_pos ha ht) h₁
  obtain ⟨m₂, hm₂⟩ := pow_unbounded_of_one_lt (b / t) ((one_lt_inv₀ h₀).2 h₁)
  refine (Set.finite_Icc (-m₂ : ℤ) m₁).subset fun m hm => ⟨?_, ?_⟩
  · rw [inv_pow, ← zpow_natCast, ← zpow_neg] at hm₂
    exact ((zpow_lt_zpow_iff_right_of_lt_one₀ h₀ h₁).1
      (((le_div_iff₀ ht).2 hm.2).trans_lt hm₂)).le
  · rw [← zpow_natCast] at hm₁
    exact ((zpow_lt_zpow_iff_right_of_lt_one₀ h₀ h₁).1
      (hm₁.trans_le ((div_le_iff₀ ht).2 hm.1))).le

namespace UltraNorm

section

variable {V : Type*} [AddCommGroup V] [Module K V]

@[simp] theorem restrict_apply (x : UltraNorm K V) (H : Submodule K V) (v : H) :
    x.restrict H v = x v := rfl

theorem FormsBounded.restrict {x : UltraNorm K V} (h : x.FormsBounded) (H : Submodule K V) :
    (x.restrict H).FormsBounded := fun φ => by
  obtain ⟨ψ, rfl⟩ := φ.exists_extend
  obtain ⟨C, hC, h⟩ := h ψ
  exact ⟨C, hC, fun v => h v⟩

theorem IsOrthogonal.formsBounded {ι : Type*} [Finite ι] {x : UltraNorm K V} {b : Basis ι K V}
    (h : x.IsOrthogonal b) : x.FormsBounded := fun φ => by
  have := Fintype.ofFinite ι
  refine ⟨∑ i, ‖φ (b i)‖ / x (b i) + 1, by positivity, fun v => ?_⟩
  conv_lhs => rw [← b.sum_repr v, map_sum]
  rw [add_mul, Finset.sum_mul]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans
    (le_add_of_nonneg_right (by positivity))
  rw [_root_.map_smul, norm_smul, div_mul_eq_mul_div, le_div_iff₀ (x.basis_pos b i),
    mul_right_comm, mul_comm]
  gcongr
  exact h.repr_le v i

theorem formsBounded_of_completeSpace [CompleteSpace K] [Module.Finite K V] {ϖ : K}
    (hϖ : Generates ϖ) (x : UltraNorm K V) : x.FormsBounded := fun φ => by
  let _ : NontriviallyNormedField K := .ofNormNeOne ⟨ϖ, hϖ.ne_zero, hϖ.lt_one.ne⟩
  let _ : NormedAddCommGroup V := AddGroupNorm.toNormedAddCommGroup
    ⟨x.toAddGroupSeminorm, x.eq_zero_of_map_eq_zero'⟩
  let _ : NormedSpace K V := ⟨fun c v => (x.map_smul c v).le⟩
  exact (⟨φ, φ.continuous_of_finiteDimensional⟩ : V →L[K] K).bound

private theorem exists_cons {n : ℕ} {φ : V →ₗ[K] K} {v : V} (hv : φ v = 1)
    (b : Basis (Fin n) K (LinearMap.ker φ)) : ∃ B : Basis (Fin (n + 1)) K V,
      ∀ x : UltraNorm K V, (∀ w, ‖φ w‖ * x v ≤ x w) → (x.restrict _).IsOrthogonal b →
        x.IsOrthogonal B := by
  let B : Basis (Fin (n + 1)) K V := Basis.mkFinCons v b
    (fun c w hw h => by simpa [hv, LinearMap.mem_ker.1 hw] using congrArg φ h)
    fun w => ⟨-φ w, by simp [hv]⟩
  have hB : ⇑B = Fin.cons v ((↑) ∘ b) := Basis.coe_mkFinCons ..
  refine ⟨B, fun x hx hb => isOrthogonal_iff.2 fun w i => ?_⟩
  let h : LinearMap.ker φ := ⟨w - φ w • v, by simp [hv]⟩
  have hw : ∑ i, (Fin.cons (φ w) (b.repr h) : Fin (n + 1) → K) i • B i = w := by
    have := congrArg Subtype.val (b.sum_repr h)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    simp [hB, Fin.sum_univ_succ, this, h]
  have hr : ⇑(B.repr w) = Fin.cons (φ w) (b.repr h) := by
    conv_lhs => rw [← hw, B.repr_sum_self]
  rw [hr, hB]
  refine Fin.cases (hx w) (fun i => (hb.repr_le h i).trans ?_) i
  exact (x.sub_le_max _ _).trans (max_le le_rfl ((x.map_smul _ _).trans_le (hx w)))

private theorem finrank_ker {n : ℕ} [Module.Finite K V] (hV : finrank K V = n + 1)
    {φ : V →ₗ[K] K} {v : V} (hv : φ v = 1) : finrank K (LinearMap.ker φ) = n := by
  have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := φ) (fun h => by simp [h] at hv)
  omega

end

variable {ϖ : K}

private theorem exists_fin (hϖ : Generates ϖ) (n : ℕ) : ∀ (V : Type u) [AddCommGroup V] [Module K V]
    [Module.Finite K V] (_ : finrank K V = n) (x : UltraNorm K V) (_ : x.FormsBounded),
    ∃ b : Basis (Fin n) K V, x.IsOrthogonal b := by
  induction n with
  | zero => exact fun V _ _ _ hV x _ =>
      ⟨finBasisOfFinrankEq K V hV, isOrthogonal_iff.2 fun _ i => i.elim0⟩
  | succ n ih =>
    intro V _ _ _ hV x hx
    let e := finBasisOfFinrankEq K V hV
    let φ := e.coord 0
    have h₀ : φ (e 0) = 1 := by simp [φ]
    obtain ⟨b, hb⟩ := ih _ (finrank_ker hV h₀) _ (hx.restrict _)
    obtain ⟨v, hv, hmin⟩ : ∃ v, φ v = 1 ∧ ∀ w, φ w = 1 → x v ≤ x w := by
      by_contra! hno
      obtain ⟨C, hC, hφ⟩ := hx φ
      have hfin : (x '' {w | φ w = 1 ∧ x w ≤ x (e 0)}).Finite := by
        refine (Set.finite_iUnion fun i => (finite_zpow (b := x (e 0)) hϖ.pos hϖ.lt_one
          (inv_pos.2 hC) (x.pos (v := b i) (by simpa using b.ne_zero i))).image
            fun m => ‖ϖ‖ ^ m * x (b i)).subset ?_
        rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
        obtain ⟨w', h₁, h₂⟩ := hno w hw
        have h₃ : C⁻¹ ≤ x w := by
          rw [inv_le_iff_one_le_mul₀' hC]
          simpa [hw] using hφ w
        let h : LinearMap.ker φ := ⟨w - w', by simp [hw, h₁]⟩
        have h₄ : x.restrict _ h = x w := x.sub_eq_left h₂
        have h₅ : h ≠ 0 := fun h0 => by
          rw [h0, map_zero] at h₄
          exact (inv_pos.2 hC).not_ge (h₄ ▸ h₃)
        have : Nonempty (Fin n) := not_isEmpty_iff.1 fun _ => h₅ (b.ext_elem fun i => isEmptyElim i)
        obtain ⟨i, hi⟩ := hb.exists_eq h
        obtain ⟨m, hm⟩ := hϖ.exists_zpow (b.repr h i) fun h0 => by
          rw [h0, norm_zero, zero_mul] at hi
          exact h₅ (eq_zero_of_map_eq_zero _ hi)
        rw [h₄, hm, restrict_apply] at hi
        exact Set.mem_iUnion.2 ⟨i, m, ⟨hi ▸ h₃, hi ▸ hw'⟩, hi.symm⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, hmin⟩ := Set.exists_min_image _ id hfin ⟨_, e 0, ⟨h₀, le_rfl⟩, rfl⟩
      obtain ⟨w', h₁, h₂⟩ := hno w hw.1
      exact (hmin _ ⟨w', ⟨h₁, h₂.le.trans hw.2⟩, rfl⟩).not_gt h₂
    obtain ⟨B, hB⟩ := exists_cons hv b
    refine ⟨B, hB x (fun w => ?_) hb⟩
    rcases eq_or_ne (φ w) 0 with h | h
    · simp [h]
    · have := hmin ((φ w)⁻¹ • w) (by simp [h])
      rwa [x.map_smul, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.2 h)] at this

private theorem exists_fin_pair (hϖ : Generates ϖ) (n : ℕ) : ∀ (V : Type u) [AddCommGroup V]
    [Module K V] [Module.Finite K V] (_ : finrank K V = n) (x y : UltraNorm K V)
    (_ : x.FormsBounded) (_ : y.FormsBounded),
    ∃ b : Basis (Fin n) K V, x.IsOrthogonal b ∧ y.IsOrthogonal b := by
  induction n with
  | zero => exact fun V _ _ _ hV x y _ _ => ⟨finBasisOfFinrankEq K V hV,
      isOrthogonal_iff.2 fun _ i => i.elim0, isOrthogonal_iff.2 fun _ i => i.elim0⟩
  | succ n ih =>
    intro V _ _ _ hV x y hx hy
    obtain ⟨e, he⟩ := exists_fin hϖ _ V hV x hx
    obtain ⟨f, hf⟩ := exists_fin hϖ _ V hV y hy
    obtain ⟨⟨i, j⟩, hij⟩ := Finite.exists_max fun p : Fin (n + 1) × Fin (n + 1) =>
      ‖f.repr (e p.2) p.1‖ * y (f p.1) / x (e p.2)
    set a := f.repr (e j) i with ha
    set M := ‖a‖ * y (f i) / x (e j) with hM
    have hle : ∀ v, y v ≤ M * x v := he.le_mul y (by positivity) fun k =>
      y.le_of_repr f (by positivity) fun l => (div_le_iff₀ (x.basis_pos e k)).1 (hij (l, k))
    have hMx : M * x (e j) = ‖a‖ * y (f i) := div_mul_cancel₀ _ (x.basis_pos e j).ne'
    have hM₀ : 0 < M := (pos_iff_pos_of_mul_pos ((y.basis_pos e j).trans_le (hle _))).2
      (x.basis_pos e j)
    have ha₀ : a ≠ 0 := fun h => by simp [hM, h] at hM₀
    let φ := a⁻¹ • f.coord i
    have h₀ : φ (e j) = 1 := by simp [φ, ← ha, ha₀]
    have key (w) : ‖φ w‖ * (M * x (e j)) ≤ y w := by
      rw [hMx, ← mul_assoc, ← norm_mul, show φ w * a = f.repr w i by simp [φ, field]]
      exact hf.repr_le w i
    obtain ⟨b, hb, hb'⟩ := ih _ (finrank_ker hV h₀) _ _ (hx.restrict _) (hy.restrict _)
    obtain ⟨B, hB⟩ := exists_cons h₀ b
    refine ⟨B, hB x (fun w => ?_) hb, hB y (fun w => le_trans ?_ (key w)) hb'⟩
    · have := (key w).trans (hle w)
      rwa [mul_left_comm, mul_le_mul_iff_right₀ hM₀] at this
    · exact mul_le_mul_of_nonneg_left (hle _) (norm_nonneg _)

theorem exists_isOrthogonal_pair_of_formsBounded (hϖ : Generates ϖ) {V : Type*} [AddCommGroup V]
    [Module K V] {ι : Type*} [Finite ι] (b₀ : Basis ι K V) {x y : UltraNorm K V}
    (hx : x.FormsBounded) (hy : y.FormsBounded) :
    ∃ b : Basis ι K V, x.IsOrthogonal b ∧ y.IsOrthogonal b := by
  have := Module.Finite.of_basis b₀
  obtain ⟨b, h, h'⟩ := exists_fin_pair hϖ _ V rfl x y hx hy
  exact ⟨b.reindex (b.indexEquiv b₀), h.reindex _, h'.reindex _⟩

end UltraNorm

theorem exists_isOrthogonal_pair {K V : Type*} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup V] [Module K V] [CompleteSpace K]
    [(NormedField.valuation (K := K)).IsRankOneDiscrete] {ι : Type*} [Finite ι]
    (b₀ : Basis ι K V) (x y : UltraNorm K V) :
    ∃ b : Basis ι K V, x.IsOrthogonal b ∧ y.IsOrthogonal b :=
  have := Module.Finite.of_basis b₀
  let ⟨_, hϖ⟩ := exists_generates (K := K)
  UltraNorm.exists_isOrthogonal_pair_of_formsBounded hϖ b₀
    (x.formsBounded_of_completeSpace hϖ) (y.formsBounded_of_completeSpace hϖ)

end Science.Buildings
