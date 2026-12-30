import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

def coeffDvdIdeal (k : ℕ) : Ideal (padicIntMvPowerSeries p d) where
  carrier := {f | ∀ M : Fin d →₀ ℕ, (p : ℤ_[p]) ^ (k - M.degree) ∣ coeff M f}
  add_mem' := fun {f g} hf hg M => by
    rw [map_add]
    exact dvd_add (hf M) (hg M)
  zero_mem' := fun M => by simp
  smul_mem' := fun c f hf M => by
    classical
    rw [smul_eq_mul, coeff_mul]
    apply Finset.dvd_sum
    intro q hq
    have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    have hle : k - M.degree ≤ k - q.2.degree := by
      rw [← h, map_add]
      omega
    exact Dvd.dvd.mul_left ((pow_dvd_pow _ hle).trans (hf q.2)) _

variable {p}

theorem mem_coeffDvdIdeal {k : ℕ} {f : padicIntMvPowerSeries p d} :
    f ∈ coeffDvdIdeal p k ↔ ∀ M : Fin d →₀ ℕ, (p : ℤ_[p]) ^ (k - M.degree) ∣ coeff M f :=
  Iff.rfl

theorem coeffDvdIdeal_mul (a b : ℕ) : coeffDvdIdeal p (d := d) a * coeffDvdIdeal p b ≤ coeffDvdIdeal p (a + b) := by
  classical
  rw [Ideal.mul_le]
  intro f hf g hg
  rw [mem_coeffDvdIdeal] at hf hg ⊢
  intro M
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro q hq
  have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  have hdeg : M.degree = q.1.degree + q.2.degree := by rw [← h, map_add]
  have hle : a + b - M.degree ≤ (a - q.1.degree) + (b - q.2.degree) := by omega
  exact (pow_dvd_pow _ hle).trans (by rw [pow_add]; exact mul_dvd_mul (hf q.1) (hg q.2))

theorem maximalIdeal_le_coeffDvdIdeal_one : padicSeriesMaximalIdeal p d ≤ coeffDvdIdeal p 1 := by
  classical
  unfold padicSeriesMaximalIdeal
  rw [Ideal.span_le]
  intro f hf
  rw [SetLike.mem_coe, mem_coeffDvdIdeal]
  intro M
  rcases hf with rfl | ⟨i, rfl⟩
  · rw [coeff_C]
    split_ifs with h
    · subst h
      simp
    · exact dvd_zero _
  · rw [coeff_X]
    split_ifs with h
    · subst h
      simp [Finsupp.degree_single]
    · exact dvd_zero _

theorem maximalIdeal_pow_le_coeffDvdIdeal (k : ℕ) : padicSeriesMaximalIdeal p d ^ k ≤ coeffDvdIdeal p k := by
  induction k with
  | zero =>
    intro f _
    rw [mem_coeffDvdIdeal]
    intro M
    simp
  | succ k ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih maximalIdeal_le_coeffDvdIdeal_one).trans (coeffDvdIdeal_mul k 1)

def firstVariablePart (f : padicIntMvPowerSeries p d) (i : Fin d) : padicIntMvPowerSeries p d :=
  fun N => if ∀ j, j < i → N j = 0 then coeff (N + Finsupp.single i 1) f else 0

theorem coeff_firstVariablePart (f : padicIntMvPowerSeries p d) (i : Fin d) (N : Fin d →₀ ℕ) :
    coeff N (firstVariablePart f i) =
      if ∀ j, j < i → N j = 0 then coeff (N + Finsupp.single i 1) f else 0 :=
  rfl

theorem eq_C_add_sum_X_mul_firstVariablePart (f : padicIntMvPowerSeries p d) :
    f = C (constantCoeff f) + ∑ i, X i * firstVariablePart f i := by
  classical
  ext M
  rw [map_add, map_sum, coeff_C]
  have hX : ∀ i, coeff M (X i * firstVariablePart f i) =
      if (M i ≠ 0 ∧ ∀ j, j < i → M j = 0) then coeff M f else 0 := by
    intro i
    rw [X, coeff_monomial_mul, one_mul, coeff_firstVariablePart]
    by_cases hi : M i = 0
    · have : ¬ Finsupp.single i 1 ≤ M := by
        rw [Finsupp.single_le_iff]
        omega
      rw [if_neg this, if_neg (fun h => h.1 hi)]
    · have hle : Finsupp.single i 1 ≤ M := by
        rw [Finsupp.single_le_iff]
        omega
      rw [if_pos hle, tsub_add_cancel_of_le hle]
      have hiff : (∀ j, j < i → (M - Finsupp.single i 1 : Fin d →₀ ℕ) j = 0) ↔ (∀ j, j < i → M j = 0) := by
        refine forall_congr' fun j => imp_congr_right fun hj => ?_
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by omega), Nat.sub_zero]
      by_cases h : ∀ j, j < i → M j = 0
      · rw [if_pos (hiff.2 h), if_pos ⟨hi, h⟩]
      · rw [if_neg (fun h' => h (hiff.1 h')), if_neg (fun h' => h h'.2)]
  simp only [hX]
  by_cases hM : M = 0
  · subst hM
    rw [if_pos rfl, ← coeff_zero_eq_constantCoeff_apply]
    simp
  · rw [if_neg hM, zero_add]
    have hne : (Finset.univ.filter fun j : Fin d => M j ≠ 0).Nonempty := by
      by_contra h
      apply hM
      ext j
      by_contra hj
      exact h ⟨j, by simpa using hj⟩
    set i0 := (Finset.univ.filter fun j : Fin d => M j ≠ 0).min' hne with hi0
    have hi0m : M i0 ≠ 0 := by
      have := Finset.min'_mem _ hne
      rw [← hi0] at this
      simpa using this
    have hbelow : ∀ j, j < i0 → M j = 0 := by
      intro j hj
      by_contra h
      have : i0 ≤ j := Finset.min'_le _ j (by simp [h])
      exact absurd hj (not_lt.2 this)
    rw [Finset.sum_eq_single i0]
    · rw [if_pos ⟨hi0m, hbelow⟩]
    · intro i _ hne'
      rw [if_neg]
      rintro ⟨hi, hb⟩
      rcases lt_trichotomy i i0 with h | h | h
      · exact hi (hbelow i h)
      · exact hne' h
      · exact hi0m (hb i0 h)
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem coeffDvdIdeal_le (k : ℕ) : coeffDvdIdeal p k ≤ padicSeriesMaximalIdeal p d ^ k := by
  classical
  induction k with
  | zero =>
    intro f _
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ k ih =>
    intro f hf
    rw [mem_coeffDvdIdeal] at hf
    have hCp : (C (p : ℤ_[p]) : padicIntMvPowerSeries p d) ∈ padicSeriesMaximalIdeal p d :=
      Ideal.subset_span (Set.mem_insert _ _)
    rw [eq_C_add_sum_X_mul_firstVariablePart f]
    refine add_mem ?_ (Ideal.sum_mem _ fun i _ => ?_)
    · obtain ⟨u, hu⟩ := hf 0
      rw [← coeff_zero_eq_constantCoeff_apply, hu, map_zero, Nat.sub_zero, map_mul, map_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hCp _)
    · have hXi : (X i : padicIntMvPowerSeries p d) ∈ padicSeriesMaximalIdeal p d :=
        Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      have hpart : firstVariablePart f i ∈ coeffDvdIdeal p k := by
        rw [mem_coeffDvdIdeal]
        intro N
        rw [coeff_firstVariablePart]
        split_ifs
        · have := hf (N + Finsupp.single i 1)
          rw [map_add, Finsupp.degree_single] at this
          have he : k + 1 - (Finsupp.degree N + 1) = k - Finsupp.degree N := by omega
          rwa [he] at this
        · exact dvd_zero _
      rw [pow_succ']
      exact Ideal.mul_mem_mul hXi (ih hpart)

variable (p)

theorem mem_maximalIdeal_pow_iff_dvd_coeff₂ (k : ℕ) (f : padicIntMvPowerSeries p d) :
    f ∈ padicSeriesMaximalIdeal p d ^ k ↔ ∀ M : Fin d →₀ ℕ, (p : ℤ_[p]) ^ (k - M.degree) ∣ coeff M f :=
  ⟨fun h => maximalIdeal_pow_le_coeffDvdIdeal k h, fun h => coeffDvdIdeal_le k h⟩

theorem eq_of_forall_sub_mem_maximalIdeal_pow {f g : padicIntMvPowerSeries p d} (h : ∀ k, f - g ∈ padicSeriesMaximalIdeal p d ^ k) : f = g := by
  ext M
  rw [← sub_eq_zero, ← map_sub]
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have := (mem_maximalIdeal_pow_iff_dvd_coeff₂ p (n + M.degree) (f - g)).1 (h _) M
  rwa [Nat.add_sub_cancel] at this

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
