import Mathlib

namespace Grand.Entry

open MeasureTheory Metric Module Finset ENNReal

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {s : Finset ι} {p : ι → F} {ε ρ : ℝ} {d : ℕ}

theorem card_le_of_apart {x : F} (hd : finrank ℝ F ≤ d) (hε : 0 < ε) (hρ : 0 ≤ ρ)
    (apart : (s : Set ι).Pairwise fun i j => ε ≤ ‖p i - p j‖) (near : ∀ i ∈ s, ‖p i - x‖ ≤ ρ) :
    (#s : ℝ) ≤ (2 * ρ / ε + 1) ^ d := by
  borelize F
  let μ : Measure F := Measure.addHaar
  have D : (s : Set ι).PairwiseDisjoint fun i => ball (p i) (ε / 2) := fun i hi j hj h =>
    ball_disjoint_ball (by rw [dist_eq_norm]; linarith [apart hi hj h])
  have S : ⋃ i ∈ s, ball (p i) (ε / 2) ⊆ ball x (ρ + ε / 2) :=
    Set.iUnion₂_subset fun i hi => ball_subset_ball' (by rw [dist_eq_norm]; linarith [near i hi])
  have h := measure_mono (μ := μ) S
  rw [measure_biUnion_finset D fun _ _ => measurableSet_ball] at h
  simp only [μ.addHaar_ball_of_pos _ (half_pos hε), sum_const, nsmul_eq_mul,
    μ.addHaar_ball_of_pos _ (by positivity : 0 < ρ + ε / 2), ← mul_assoc] at h
  rw [ENNReal.mul_le_mul_iff_left (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne, ← ofReal_natCast,
    ← ofReal_mul (by positivity), ofReal_le_ofReal_iff (by positivity), ← le_div_iff₀ (by positivity), ← div_pow] at h
  rw [show (ρ + ε / 2) / (ε / 2) = 2 * ρ / ε + 1 by field_simp] at h
  exact h.trans (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) hd)

theorem card_le_of_apart_mem {W : Submodule ℝ F} (hd : finrank ℝ W ≤ d) (hε : 0 < ε) (hρ : 0 ≤ ρ) (mem : ∀ i ∈ s, p i ∈ W)
    (apart : (s : Set ι).Pairwise fun i j => ε ≤ ‖p i - p j‖) (near : ∀ i ∈ s, ‖p i‖ ≤ ρ) :
    (#s : ℝ) ≤ (2 * ρ / ε + 1) ^ d := by
  simpa using card_le_of_apart (s := s.attach) (p := fun i => (⟨p i, mem i i.2⟩ : W)) (x := 0) hd hε hρ
    (fun i _ j _ h => apart i.2 j.2 (Subtype.coe_ne_coe.2 h)) fun i _ => by simpa using near i i.2

theorem sum_inv_sq_le (t : Finset ℕ) : ∑ k ∈ t, (((k : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  obtain ⟨m, hm⟩ := t.exists_nat_subset_range
  refine (sum_le_sum_of_subset_of_nonneg hm fun _ _ _ => by positivity).trans ?_
  have := sum_Ioo_inv_sq_le (α := ℝ) 0 (m + 1)
  rw [← Finset.Ico_add_one_left_eq_Ioo, sum_Ico_eq_sum_range] at this
  simpa [add_comm] using this

open Classical in
theorem sum_le_of_card_le {l : ι → ℝ} {A : ℝ} (pos : ∀ i ∈ s, 0 ≤ l i)
    (h : ∀ ρ : ℝ, 1 ≤ ρ → (#{i ∈ s | l i ≤ ρ} : ℝ) ≤ A * ρ ^ d) : ∑ i ∈ s, ((1 + l i) ^ (d + 2))⁻¹ ≤ 2 * A := by
  have hA : 0 ≤ A := by simpa using (Nat.cast_nonneg _).trans (h 1 le_rfl)
  rw [← sum_fiberwise_of_maps_to (g := fun i => ⌊l i⌋₊) fun i hi => mem_image_of_mem (fun i => ⌊l i⌋₊) hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_inv_sq_le (s.image fun i => ⌊l i⌋₊)) hA)
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  calc _ ≤ ∑ _i ∈ s with ⌊l _i⌋₊ = k, (((k : ℝ) + 1) ^ (d + 2))⁻¹ := sum_le_sum fun i hi => by
        obtain ⟨hs, rfl⟩ := mem_filter.1 hi
        gcongr ((?_ : ℝ) ^ _)⁻¹
        linarith [Nat.floor_le (pos i hs)]
    _ ≤ A * (k + 1) ^ d * (((k : ℝ) + 1) ^ (d + 2))⁻¹ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        refine le_trans (Nat.cast_le.2 (card_le_card fun i hi => ?_)) (h (k + 1) (by simp))
        obtain ⟨hs, rfl⟩ := mem_filter.1 hi
        exact mem_filter.2 ⟨hs, (Nat.lt_floor_add_one _).le⟩
    _ = _ := by field_simp; ring

theorem sum_le_of_apart (x : F) (hd : finrank ℝ F ≤ d) (hε : 0 < ε) (apart : (s : Set ι).Pairwise fun i j => ε ≤ ‖p i - p j‖) :
    ∑ i ∈ s, ((1 + ‖p i - x‖) ^ (d + 2))⁻¹ ≤ 2 * (2 / ε + 1) ^ d := by
  classical
  refine sum_le_of_card_le (fun _ _ => norm_nonneg _) fun ρ hρ => ?_
  refine (card_le_of_apart (p := p) (x := x) (ρ := ρ) hd hε (by linarith) (apart.mono (coe_subset.2 (filter_subset _ _)))
    fun i hi => (mem_filter.1 hi).2).trans ?_
  rw [← mul_pow]
  gcongr
  rw [add_mul, div_mul_eq_mul_div]
  linarith

variable [Fintype ι]

def Primitive (p : ι → ℤ) : Prop := univ.gcd p = 1

theorem exists_primitive {t : ι → ℤ} (ht : t ≠ 0) : ∃ (a : ℕ) (p : ι → ℤ), 0 < a ∧ Primitive p ∧ t = a • p := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
  obtain ⟨p, e, hp⟩ := extract_gcd t (s := univ) ⟨i, mem_univ i⟩
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Int.nonneg_of_normalize_eq_self (normalize_gcd (s := univ) (f := t)))
  rw [ha] at e
  refine ⟨a, p, Nat.pos_of_ne_zero fun h => hi (by simpa [h] using e i), hp, funext fun j => by simpa using e j⟩

theorem Primitive.gcd_smul {p : ι → ℤ} (hp : Primitive p) (a : ℕ) : univ.gcd (a • p) = a := by
  rw [show a • p = fun i => a * p i by ext; simp, Finset.gcd_mul_left, hp, mul_one, Int.normalize_coe_nat]

theorem Primitive.dvd {p : ι → ℤ} (hp : Primitive p) {a k : ℕ} (h : ∀ i, (k : ℤ) ∣ a * p i) : k ∣ a := by
  rw [← Int.natCast_dvd_natCast, ← hp.gcd_smul a]
  exact dvd_gcd fun i _ => by simpa using h i

theorem Primitive.ne_zero {p : ι → ℤ} (hp : Primitive p) : p ≠ 0 := fun h =>
  absurd (hp.dvd (a := 1) (k := 2) (by simp [h])) (by decide)

theorem tsum_smul_le (f : (ι → ℤ) → ℝ≥0∞) (anti : ∀ (p) (a b : ℕ), 0 < a → a ≤ b → f (b • p) ≤ f (a • p)) (k : ℕ) :
    k * ∑' t : {t : ι → ℤ // t ≠ 0}, f (k • t.1) ≤ ∑' t, f t := by
  choose a p ha hp e using fun t : {t : ι → ℤ // t ≠ 0} => exists_primitive t.2
  have lt (i : Fin k) (t) : i < k * a t := i.2.trans_le (Nat.le_mul_of_pos_right _ (ha t))
  have inj : Function.Injective fun x : Fin k × {t : ι → ℤ // t ≠ 0} => (k * a x.2 - x.1) • p x.2 := by
    rintro ⟨i, t⟩ ⟨j, u⟩ h
    dsimp only at h
    have h1 := congrArg univ.gcd h
    rw [(hp t).gcd_smul, (hp u).gcd_smul, Nat.cast_inj] at h1
    have l1 := lt i t
    have l2 := lt j u
    have h2 : k * a t + j = k * a u + i := by omega
    have h3 : (j : ℕ) = i := by simpa [Nat.mod_eq_of_lt] using congrArg (· % k) h2
    have h4 : a t = a u := Nat.eq_of_mul_eq_mul_left i.pos (by omega)
    rw [h1] at h
    have h5 := smul_right_injective _ (by omega) h
    exact Prod.ext (Fin.ext h3.symm) (Subtype.ext (by rw [e t, e u, h4, h5]))
  calc _ = ∑' x : Fin k × {t : ι → ℤ // t ≠ 0}, f (k • x.2.1) := by rw [ENNReal.tsum_prod']; simp
    _ ≤ ∑' x : Fin k × {t : ι → ℤ // t ≠ 0}, f ((k * a x.2 - x.1) • p x.2) := ENNReal.tsum_le_tsum fun x => by
        rw [e x.2, smul_smul]
        exact anti _ _ _ (Nat.sub_pos_of_lt (lt _ _)) (Nat.sub_le _ _)
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective inj f

end Grand.Entry
