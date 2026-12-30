import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.OrbitSums

namespace AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {X : Type} {τ : Equiv.Perm X}

theorem sub_orbitSum_mem_effective {n m : ℕ} {E : X →₀ ℤ} {x : X} (hE : E ∈ Eff τ n) (hx : (τ ^ m) x = x)
    (hle : nm τ m x ≤ E) : m ≤ n ∧ E - nm τ m x ∈ Eff τ (n - m) := by
  have h := orbitSums_degree_mono hle
  rw [degree_orbitSum, hE.2.2] at h
  refine ⟨by omega, sub_nonneg.2 hle, invariant_divisor_sub hE.2.1 (invariant_orbitSum_of_periodic τ hx), ?_⟩
  rw [orbitSums_degree_sub, degree_orbitSum, hE.2.2]; omega

theorem orbitSum_add_mem_effective {n m : ℕ} {E : X →₀ ℤ} {x : X} (hm : m ≤ n) (hE : E ∈ Eff τ (n - m))
    (hx : (τ ^ m) x = x) : nm τ m x + E ∈ Eff τ n := by
  refine ⟨add_nonneg (orbitSum_nonneg τ m x) hE.1, invariant_divisor_add (invariant_orbitSum_of_periodic τ hx) hE.2.1, ?_⟩
  rw [orbitSums_degree_add, degree_orbitSum, hE.2.2]; omega

theorem finite_invariant_effective (hF : ∀ m : ℕ, 1 ≤ m → {x : X | (τ ^ m) x = x}.Finite) (n : ℕ) :
    (Eff τ n).Finite := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h : (⋃ m ∈ Set.Icc 1 n, Set.image2 (fun x E => nm τ m x + E) {x : X | (τ ^ m) x = x}
        (Eff τ (n - m))).Finite :=
      (Set.finite_Icc 1 n).biUnion fun m hm =>
        (hF m hm.1).image2 _ (ih _ (by have := hm.1; have := hm.2; omega))
    refine (h.insert 0).subset fun E hE => ?_
    by_cases h0 : E = 0
    · exact Or.inl h0
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 h0
    have hx' : E x ≠ 0 := hx
    have hp := minimalPeriod_pos_of_invariant_ne_zero hE.2.1 hx'
    have h1 : 0 ≤ E x := hE.1 x
    have hle := (orbitSum_minimalPeriod_mul_le_iff hE.1 hE.2.1 hp 1).2 (by omega)
    rw [mul_one] at hle
    have hf := (perm_pow_apply_eq_iff_minimalPeriod_dvd τ _ x).2 dvd_rfl
    obtain ⟨a, b⟩ := sub_orbitSum_mem_effective hE hf hle
    exact Or.inr (Set.mem_biUnion (x := Function.minimalPeriod τ x) ⟨hp, a⟩
      ⟨x, hf, _, b, by simp⟩)

open Classical in
theorem card_orbitSum_le_eq_apply {n : ℕ} {E : X →₀ ℤ} (hE : E ∈ Eff τ n) {x : X} (hx : E x ≠ 0) :
    (Finset.card {m ∈ Finset.Icc 1 n | (τ ^ m) x = x ∧ nm τ m x ≤ E} : ℤ) = E x := by
  have hp := minimalPeriod_pos_of_invariant_ne_zero hE.2.1 hx
  have h1 : 0 ≤ E x := hE.1 x
  have h : ({m ∈ Finset.Icc 1 n | (τ ^ m) x = x ∧ nm τ m x ≤ E} : Finset ℕ) =
      (Finset.Icc 1 (E x).toNat).image fun j => Function.minimalPeriod τ x * j := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, _⟩, c, d⟩
      obtain ⟨j, rfl⟩ := (perm_pow_apply_eq_iff_minimalPeriod_dvd τ m x).1 c
      have := (orbitSum_minimalPeriod_mul_le_iff hE.1 hE.2.1 hp j).1 d
      refine ⟨j, ⟨Nat.pos_of_ne_zero ?_, by omega⟩, rfl⟩
      rintro rfl; simp at a
    · rintro ⟨j, ⟨a, b⟩, rfl⟩
      have hle := (orbitSum_minimalPeriod_mul_le_iff hE.1 hE.2.1 hp j).2 (by omega)
      have hf := (perm_pow_apply_eq_iff_minimalPeriod_dvd τ _ x).2 (dvd_mul_right _ j)
      exact ⟨⟨Nat.mul_pos hp a, (sub_orbitSum_mem_effective hE hf hle).1⟩, hf, hle⟩
  rw [h, Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne'), Nat.card_Icc]
  omega

open Classical in
theorem sum_card_orbitSum_le_eq {n : ℕ} {E : X →₀ ℤ} (hE : E ∈ Eff τ n) (F : ℕ → Finset X)
    (hF : ∀ m : ℕ, 1 ≤ m → ∀ x : X, x ∈ F m ↔ (τ ^ m) x = x) :
    ∑ m ∈ Finset.Icc 1 n, Finset.card {x ∈ F m | nm τ m x ≤ E} = n := by
  have h1 : ∀ m ∈ Finset.Icc 1 n, Finset.card {x ∈ F m | nm τ m x ≤ E} =
      ∑ x ∈ E.support, if (τ ^ m) x = x ∧ nm τ m x ≤ E then 1 else 0 := by
    intro m hm
    have hm1 := (Finset.mem_Icc.1 hm).1
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, hF m hm1, Finsupp.mem_support_iff]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm1
    have h2 := h.2 x
    have h3 : 0 ≤ nm τ k ((τ ^ 1) x) x := orbitSum_nonneg τ k _ x
    have h4 : nm τ 1 x x = 1 := by simp [nm]
    rw [orbitSum_add, Finsupp.add_apply] at h2
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  simp only [← Finset.card_filter]
  have h5 : dg E = n := hE.2.2
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum, ← h5]
  exact Finset.sum_congr rfl fun x hx => card_orbitSum_le_eq_apply hE (Finsupp.mem_support_iff.1 hx)

theorem zn : NewtonEulerProductLogDeriv := by
  classical
  intro X τ K _ χ hF hχ n
  have hA := finite_invariant_effective hF
  refine ⟨hA n, ?_⟩
  have hex : ∀ m : ℕ, ∃ s : Finset X, 1 ≤ m → ∀ x : X, x ∈ s ↔ (τ ^ m) x = x := fun m => by
    by_cases h : 1 ≤ m
    · exact ⟨(hF m h).toFinset, fun _ x => (hF m h).mem_toFinset⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose F hF' using hex
  have h1 : ∀ m ∈ Finset.Icc 1 n,
      (∑ᶠ x ∈ {x : X | (τ ^ m) x = x}, χ (nm τ m x)) * ∑ᶠ E ∈ Eff τ (n - m), χ E =
      ∑ E ∈ (hA n).toFinset, Finset.card {x ∈ F m | nm τ m x ≤ E} • χ E := by
    intro m hm
    obtain ⟨a, b⟩ := Finset.mem_Icc.1 hm
    have h2 : {x : X | (τ ^ m) x = x} = (F m : Set X) := Set.ext fun x => (hF' m a x).symm
    rw [h2, finsum_mem_coe_finset, finsum_mem_eq_finite_toFinset_sum _ (hA _), Finset.sum_mul_sum]
    simp only [← Finset.sum_const, Finset.sum_filter]
    rw [Finset.sum_comm (s := (hA n).toFinset)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hf := (hF' m a x).1 hx
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun E _ => nm τ m x + E) (fun E _ => E - nm τ m x) ?_ ?_ ?_ ?_ ?_
    · intro E hE
      have h3 := (hA _).mem_toFinset.1 hE
      exact Finset.mem_filter.2 ⟨(hA _).mem_toFinset.2 (orbitSum_add_mem_effective b h3 hf),
        le_add_of_nonneg_right h3.1⟩
    · intro E hE
      obtain ⟨c, d⟩ := Finset.mem_filter.1 hE
      exact (hA _).mem_toFinset.2 (sub_orbitSum_mem_effective ((hA _).mem_toFinset.1 c) hf d).2
    · intro E _; simp
    · intro E _; simp
    · intro E hE
      exact (hχ _ _ (invariant_orbitSum_of_periodic τ hf) ((hA _).mem_toFinset.1 hE).2.1).symm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, finsum_mem_eq_finite_toFinset_sum _ (hA n),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun E hE => ?_
  rw [← Finset.sum_smul, sum_card_orbitSum_le_eq ((hA n).mem_toFinset.1 hE) F hF', nsmul_eq_mul]
end
end AbsoluteGrothendieck.ClassGroupPTorsion
