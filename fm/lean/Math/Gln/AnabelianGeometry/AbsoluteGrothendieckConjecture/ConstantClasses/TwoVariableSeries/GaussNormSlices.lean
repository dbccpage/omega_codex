import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TwoVariableSeries.GaussNormRing

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm Filter Topology Matrix
noncomputable section

section Gauss
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {r ρ : ℝ}

theorem planeCoeff_C (f : PowerSeries K) (i j : ℕ) :
    co (PowerSeries.C f : IteratedPowerSeries K) i j = if i = 0 then PowerSeries.coeff j f else 0 := by
  rcases i with _ | i <;> simp [co, PowerSeries.coeff_C]

theorem g1_nonneg (hρ : 0 ≤ ρ) (g : PowerSeries K) : 0 ≤ g1 ρ g :=
  Real.iSup_nonneg fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hρ j)

theorem T2_C (hr : 0 < r) (hρ : 0 < ρ) (f : PowerSeries K) :
    (T2 r ρ (PowerSeries.C f : IteratedPowerSeries K) ↔ Conv ρ f) ∧ g2 r ρ (PowerSeries.C f : IteratedPowerSeries K) = g1 ρ f := by
  have hw : ∀ i j : ℕ, ‖co (PowerSeries.C f : IteratedPowerSeries K) i j‖ * r ^ i * ρ ^ j =
      if i = 0 then ‖PowerSeries.coeff j f‖ * ρ ^ j else 0 := by
    intro i j; rcases i with _ | i <;> simp [planeCoeff_C]
  constructor
  · constructor
    · intro h
      have hinj : Function.Injective (fun j : ℕ => ((0 : ℕ), j)) := fun a b h => by simpa using h
      have := Filter.Tendsto.comp h hinj.tendsto_cofinite
      rw [Nat.cofinite_eq_atTop] at this
      refine this.congr fun j => ?_
      simp only [Function.comp_apply]
      rw [hw]; simp
    · intro h
      unfold Conv at h
      rw [← Nat.cofinite_eq_atTop] at h
      have h' := (tendsto_cofinite_zero_iff_finite _ (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le j))).1 h
      refine (tendsto_cofinite_zero_iff_finite _ (norm_planeCoeff_mul_pow_nonneg hr.le hρ.le _)).2 fun ε hε => ?_
      refine ((h' ε hε).image (fun j => ((0 : ℕ), j))).subset ?_
      rintro ⟨i, j⟩ hq
      simp only [Set.mem_setOf_eq] at hq
      rw [hw] at hq
      split_ifs at hq with hi
      · subst hi; exact ⟨j, hq, rfl⟩
      · exact absurd hq (not_le.mpr hε)
  · unfold g2 g1
    refine iSup_eq_iSup_of_zero_or_mem_range _ _ (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le j)) ?_ ?_
    · rintro ⟨i, j⟩
      show (_ = 0) ∨ ∃ y, _ = ‖co (PowerSeries.C f : IteratedPowerSeries K) i j‖ * r ^ i * ρ ^ j
      rw [hw]
      split_ifs with hi
      · exact Or.inr ⟨j, rfl⟩
      · exact Or.inl rfl
    · intro j; exact ⟨(0, j), by show ‖co (PowerSeries.C f : IteratedPowerSeries K) 0 j‖ * r ^ 0 * ρ ^ j = _; rw [hw]; simp⟩

theorem slice_w (f : IteratedPowerSeries K) (i j : ℕ) :
    ‖co f i j‖ * r ^ i * ρ ^ j = (‖PowerSeries.coeff j (PowerSeries.coeff i f)‖ * ρ ^ j) * r ^ i := by
  rw [co]; ring

theorem slice_tendsto (hr : 0 < r) (f : IteratedPowerSeries K) (i : ℕ) :
    Conv ρ (PowerSeries.coeff i f) ↔ Tendsto (fun j => ‖co f i j‖ * r ^ i * ρ ^ j) cofinite (𝓝 0) := by
  unfold Conv
  rw [← Nat.cofinite_eq_atTop]
  have hri : r ^ i ≠ 0 := pow_ne_zero _ hr.ne'
  constructor
  · intro h
    have := h.mul_const (r ^ i)
    rw [show (0 : ℝ) * r ^ i = 0 from zero_mul _] at this
    exact this.congr fun j => (slice_w f i j).symm
  · intro h
    have := h.mul_const ((r ^ i)⁻¹)
    rw [show (0 : ℝ) * (r ^ i)⁻¹ = 0 from zero_mul _] at this
    refine this.congr fun j => ?_
    rw [slice_w, mul_inv_cancel_right₀ hri]

theorem g1_slice (hr : 0 < r) (f : IteratedPowerSeries K) (i : ℕ) :
    g1 ρ (PowerSeries.coeff i f) * r ^ i = ⨆ j, ‖co f i j‖ * r ^ i * ρ ^ j := by
  unfold g1
  rw [Real.iSup_mul_of_nonneg (pow_nonneg hr.le i)]
  congr 1; funext j; rw [slice_w]

theorem T2_slice (hr : 0 < r) (hρ : 0 < ρ) (f : IteratedPowerSeries K) : T2 r ρ f ↔ (∀ i, Conv ρ (PowerSeries.coeff i f)) ∧
    Tendsto (fun i : ℕ => g1 ρ (PowerSeries.coeff i f) * r ^ i) atTop (𝓝 0) := by
  have hs0 : ∀ i, 0 ≤ g1 ρ (PowerSeries.coeff i f) * r ^ i :=
    fun i => mul_nonneg (g1_nonneg hρ.le _) (pow_nonneg hr.le i)
  constructor
  · intro hf
    refine ⟨fun i => (slice_tendsto hr f i).2 ?_, ?_⟩
    · have hinj : Function.Injective (fun j : ℕ => (i, j)) := fun a b h => by simpa using h
      have := Filter.Tendsto.comp hf hinj.tendsto_cofinite
      refine this.congr fun j => ?_
      simp only [Function.comp_apply]
    · rw [← Nat.cofinite_eq_atTop]
      refine (tendsto_cofinite_zero_iff_finite _ hs0).2 fun ε hε => ?_
      have hfin := (tendsto_cofinite_zero_iff_finite _ (norm_planeCoeff_mul_pow_nonneg hr.le hρ.le f)).1 hf (ε / 2) (half_pos hε)
      refine (hfin.image Prod.fst).subset ?_
      intro i hi
      simp only [Set.mem_setOf_eq] at hi
      rw [g1_slice hr] at hi
      have hbdd : BddAbove (Set.range fun j => ‖co f i j‖ * r ^ i * ρ ^ j) := by
        obtain ⟨M, hM⟩ := T2_bdd hf
        exact ⟨M, by rintro _ ⟨j, rfl⟩; exact hM ⟨(i, j), rfl⟩⟩
      obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup (lt_of_lt_of_le (half_lt_self hε) hi)
      exact ⟨(i, j), hj.le, rfl⟩
  · rintro ⟨ha, hb⟩
    refine (tendsto_cofinite_zero_iff_finite _ (norm_planeCoeff_mul_pow_nonneg hr.le hρ.le f)).2 fun ε hε => ?_
    rw [← Nat.cofinite_eq_atTop] at hb
    have hI := (tendsto_cofinite_zero_iff_finite _ hs0).1 hb ε hε
    have hJ : ∀ i, {j | ε ≤ ‖co f i j‖ * r ^ i * ρ ^ j}.Finite := fun i =>
      (tendsto_cofinite_zero_iff_finite _ (fun j => norm_planeCoeff_mul_pow_nonneg hr.le hρ.le f (i, j))).1 ((slice_tendsto hr f i).1 (ha i)) ε hε
    refine (hI.biUnion fun i _ => (hJ i).image (fun j => (i, j))).subset ?_
    rintro ⟨i, j⟩ hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
    refine ⟨i, ?_, j, hq, rfl⟩
    rw [g1_slice hr]
    have hbdd : BddAbove (Set.range fun j => ‖co f i j‖ * r ^ i * ρ ^ j) :=
      Filter.Tendsto.bddAbove_range_of_cofinite ((slice_tendsto hr f i).1 (ha i))
    exact hq.trans (le_ciSup hbdd j)

theorem doubleCoeff_C_X_mul_succ (f : IteratedPowerSeries K) (i j : ℕ) : co (PowerSeries.C PowerSeries.X * f) i (j + 1) = co f i j := by
  simp [co, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

theorem T2_divX (hr : 0 < r) (hρ : 0 < ρ) {f : IteratedPowerSeries K} :
    (T2 r ρ (PowerSeries.X * f) ↔ T2 r ρ f) ∧ (T2 r ρ (PowerSeries.C PowerSeries.X * f) ↔ T2 r ρ f) := by
  obtain ⟨S, hS⟩ := T2_ring (K := K) hr hρ
  constructor
  · constructor
    · intro h
      have hinj : Function.Injective (fun q : ℕ × ℕ => (q.1 + 1, q.2)) := by
        rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h; rw [Nat.add_right_cancel h.1, h.2]
      have := (Filter.Tendsto.comp h hinj.tendsto_cofinite).const_mul r⁻¹
      rw [show (r⁻¹ : ℝ) * 0 = 0 from mul_zero _] at this
      refine this.congr fun q => ?_
      simp only [Function.comp_apply]
      rw [co_X_mul_succ, pow_succ]
      field_simp
    · intro hf
      exact (hS _).1 (S.mul_mem ((hS _).2 (T2_X hr hρ).1) ((hS _).2 hf))
  · constructor
    · intro h
      have hinj : Function.Injective (fun q : ℕ × ℕ => (q.1, q.2 + 1)) := by
        rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h; rw [h.1, Nat.add_right_cancel h.2]
      have := (Filter.Tendsto.comp h hinj.tendsto_cofinite).const_mul ρ⁻¹
      rw [show (ρ⁻¹ : ℝ) * 0 = 0 from mul_zero _] at this
      refine this.congr fun q => ?_
      simp only [Function.comp_apply]
      rw [doubleCoeff_C_X_mul_succ, pow_succ]
      field_simp
    · intro hf
      exact (hS _).1 (S.mul_mem ((hS _).2 (T2_C_X hr hρ)) ((hS _).2 hf))

theorem mem_TT (f : PowerSeries K) : f ∈ TT K ρ ↔ Conv |ρ| f := by
  show PowerSeries.IsRestricted ρ f ↔ _
  rw [← PowerSeries.isRestricted_abs_iff, PowerSeries.isRestricted_iff']
  rfl

theorem g1_le (hρ : 0 < ρ) {f : PowerSeries K} (hf : Conv ρ f) (j : ℕ) :
    ‖PowerSeries.coeff j f‖ * ρ ^ j ≤ g1 ρ f := by
  have h := T2_C (K := K) one_pos hρ f
  have := g2_le one_pos hρ (h.1.2 hf) 0 j
  rw [h.2, planeCoeff_C] at this
  simpa using this

theorem g1_mul (hρ : 0 < ρ) {f g : PowerSeries K} (hf : Conv ρ f) (hg : Conv ρ g) :
    g1 ρ (f * g) = g1 ρ f * g1 ρ g := by
  have hf' := T2_C (K := K) one_pos hρ f
  have hg' := T2_C (K := K) one_pos hρ g
  rw [← (T2_C (K := K) one_pos hρ (f * g)).2, map_mul, g2_mul one_pos hρ (hf'.1.2 hf) (hg'.1.2 hg), hf'.2, hg'.2]

theorem g1_add (hρ : 0 < ρ) {f g : PowerSeries K} (hf : Conv ρ f) (hg : Conv ρ g) :
    g1 ρ (f + g) ≤ max (g1 ρ f) (g1 ρ g) := by
  have hf' := T2_C (K := K) one_pos hρ f
  have hg' := T2_C (K := K) one_pos hρ g
  rw [← (T2_C (K := K) one_pos hρ (f + g)).2, map_add, ← hf'.2, ← hg'.2]
  exact g2_add one_pos hρ (hf'.1.2 hf) (hg'.1.2 hg)

end Gauss
end
end AbsoluteGrothendieck.ConstantClassPlane
