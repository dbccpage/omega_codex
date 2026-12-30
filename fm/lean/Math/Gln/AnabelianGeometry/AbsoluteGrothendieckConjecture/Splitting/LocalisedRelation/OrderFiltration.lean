import Mathlib

namespace AbsoluteGrothendieck.WeightTowerSplitting.R1
open MvPowerSeries

variable {K : Type*} [CommRing K] {n : ℕ}

theorem exists_eq_sum_X_mul_of_coeff_eq_zero₂ (k : ℕ) (g : MvPowerSeries (Fin n) K)
    (hg : ∀ e : Fin n →₀ ℕ, e.degree < k + 1 → coeff e g = 0) :
    ∃ b : Fin n → MvPowerSeries (Fin n) K, g = ∑ i, X i * b i ∧
      ∀ i (e : Fin n →₀ ℕ), e.degree < k → coeff e (b i) = 0 := by
  classical
  let b : Fin n → MvPowerSeries (Fin n) K := fun i e =>
    if (∀ j < i, e j = 0) then coeff (e + Finsupp.single i 1) g else 0
  have hb : ∀ i e, coeff e (b i) =
      if (∀ j < i, e j = 0) then coeff (e + Finsupp.single i 1) g else 0 := fun _ _ => rfl
  refine ⟨b, ?_, ?_⟩
  · ext e
    simp only [map_sum, X, coeff_monomial_mul, one_mul]
    by_cases he : e = 0
    · subst he
      rw [hg 0 (by simp)]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [if_neg]
      intro hle
      have := hle i
      simp at this
    · have hne : (Finset.univ.filter fun j => e j ≠ 0).Nonempty := by
        obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
          by_contra hc; push Not at hc; exact he (Finsupp.ext hc)
        exact ⟨j, by simp [hj]⟩
      set i0 := (Finset.univ.filter fun j => e j ≠ 0).min' hne with hi0
      have hi0m : e i0 ≠ 0 := by
        have := Finset.min'_mem _ hne
        simpa using this
      have hlt : ∀ j, j < i0 → e j = 0 := by
        intro j hj
        by_contra hc
        have := Finset.min'_le (Finset.univ.filter fun j => e j ≠ 0) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩)
        exact absurd hj (not_lt.mpr (hi0 ▸ this))
      rw [Finset.sum_eq_single i0]
      · rw [if_pos, hb, if_pos, tsub_add_cancel_of_le]
        · intro j; by_cases hj : j = i0
          · rw [hj]; simp; omega
          · simp [Ne.symm hj]
        · intro j hj
          simp [(ne_of_lt hj), hlt j hj]
        · intro j; by_cases hj : j = i0
          · rw [hj]; simp; omega
          · simp [Ne.symm hj]
      · intro i _ hi
        split_ifs with hle
        · rw [hb, if_neg]
          have hei : e i ≠ 0 := by
            have := hle i; simp at this; omega
          have hle' : i0 ≤ i := Finset.min'_le (Finset.univ.filter fun j => e j ≠ 0) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩)
          have hlt' : i0 < i := lt_of_le_of_ne hle' (Ne.symm hi)
          intro hall
          have := hall i0 hlt'
          simp [Ne.symm hi] at this
          exact hi0m this
        · rfl
      · intro h; exact absurd (Finset.mem_univ i0) h
  · intro i e he
    rw [hb]
    split_ifs
    · apply hg
      rw [map_add, Finsupp.degree_single]; omega
    · rfl

def OrderAtLeast₂ (j : ℕ) (f : MvPowerSeries (Fin n) K) : Prop := ∀ e : Fin n →₀ ℕ, e.degree < j → coeff e f = 0

theorem orderAtLeast_mul {a b : ℕ} {f g : MvPowerSeries (Fin n) K} (hf : OrderAtLeast₂ a f) (hg : OrderAtLeast₂ b g) :
    OrderAtLeast₂ (a + b) (f * g) := by
  classical
  intro e he
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  have h1 : q.1 + q.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  have h2 : e.degree = q.1.degree + q.2.degree := by rw [← h1, map_add]
  by_cases h : q.1.degree < a
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem orderAtLeast_one_iff {f : MvPowerSeries (Fin n) K} : OrderAtLeast₂ 1 f ↔ constantCoeff f = 0 := by
  refine ⟨fun h => h 0 (by simp), fun h e he => ?_⟩
  have : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by omega)
  rw [this]; exact h

theorem O_iff {j : ℕ} {f : MvPowerSeries (Fin n) K} : OrderAtLeast₂ j f ↔ (j : ℕ∞) ≤ f.order :=
  ⟨fun h => nat_le_order h, fun h e he => coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) h)⟩

def orderFiltration (K : Type*) [CommRing K] (n R j : ℕ) : Submodule K (Fin R → MvPowerSeries (Fin n) K) where
  carrier := {v | ∀ r, OrderAtLeast₂ j (v r)}
  add_mem' := fun ha hb r e he => by simp [ha r e he, hb r e he]
  zero_mem' := fun r e _ => by simp
  smul_mem' := fun c v hv r e he => by simp [hv r e he]

theorem smul_mem_orderFiltration_add {R a b : ℕ} {f : MvPowerSeries (Fin n) K} {v : Fin R → MvPowerSeries (Fin n) K}
    (hf : OrderAtLeast₂ a f) (hv : v ∈ orderFiltration K n R b) : f • v ∈ orderFiltration K n R (b + a) := fun r => by
  rw [add_comm]; exact orderAtLeast_mul hf (hv r)

theorem exists_eq_sum_X_smul_of_mem_orderFiltration_succ {R j : ℕ} {v : Fin R → MvPowerSeries (Fin n) K} (hv : v ∈ orderFiltration K n R (j + 1)) :
    ∃ u : Fin n → Fin R → MvPowerSeries (Fin n) K, (∀ l, u l ∈ orderFiltration K n R j) ∧
      v = ∑ l, (X l : MvPowerSeries (Fin n) K) • u l := by
  choose b hb hb0 using fun r => exists_eq_sum_X_mul_of_coeff_eq_zero₂ j (v r) (hv r)
  exact ⟨fun l r => b r l, fun l r => hb0 r l, funext fun r => by rw [hb r]; simp [Finset.sum_apply]⟩

end AbsoluteGrothendieck.WeightTowerSplitting.R1
