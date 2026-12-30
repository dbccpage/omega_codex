import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.NormalFormUniqueness
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section
variable {K : Type} [NormedCommRing K] (C : Ce K)
include C

theorem ultrametric_norm_natCast_le_one₆ (m : ℕ) : ‖(m : K)‖ ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact (ultrametric_norm_add_le_max₃ C _ _).trans (max_le ih C.um.2.2.1)

theorem ultrametric_norm_sum_le₆ (s : Finset ℕ) (f : ℕ → K) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, ‖f i‖ ≤ t) :
    ‖∑ i ∈ s, f i‖ ≤ t := by
  induction s using Finset.induction_on with
  | empty => simp [ht]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (ultrametric_norm_add_le_max₃ C _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_one_add_pow_prime_sub_one_le₃ {l : ℕ} (hl : l.Prime) {z : K} (hz : ‖z‖ ≤ 1) :
    ‖(1 + z) ^ l - 1‖ ≤ max (‖(l : K)‖ * ‖z‖) (‖z‖ ^ l) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by have := hl.two_le; omega⟩
  have hexp : (1 + z) ^ (k + 2) - 1 = (∑ m ∈ Finset.range (k + 1),
      z ^ (m + 1) * ((k + 2).choose (m + 1) : K)) + z ^ (k + 2) := by
    rw [add_comm 1 z, add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one]
    ring
  rw [hexp]
  refine (ultrametric_norm_add_le_max₃ C _ _).trans (max_le_max ?_ (norm_pow_le' z (by omega)))
  apply ultrametric_norm_sum_le₆ C _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro m hm
  rw [Finset.mem_range] at hm
  obtain ⟨c, hc⟩ := hl.dvd_choose_self (Nat.succ_ne_zero m) (by omega)
  rw [hc, Nat.cast_mul]
  have h1 : ‖z ^ (m + 1)‖ ≤ ‖z‖ :=
    (norm_pow_le' z (Nat.succ_pos m)).trans (pow_le_of_le_one (norm_nonneg _) hz (Nat.succ_ne_zero m))
  have h2 : ‖(c : K)‖ ≤ 1 := ultrametric_norm_natCast_le_one₆ C c
  calc _ ≤ ‖z ^ (m + 1)‖ * ‖(((k + 2 : ℕ)) : K) * (c : K)‖ := norm_mul_le _ _
  _ ≤ ‖z‖ * (‖(((k + 2 : ℕ)) : K)‖ * 1) :=
      mul_le_mul h1 ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
        (norm_nonneg _) (norm_nonneg _)
  _ = ‖(((k + 2 : ℕ)) : K)‖ * ‖z‖ := by ring

theorem unitClass_pow {u : K} (hu : IsUnit u) (k : ℕ) : C.cl (u ^ k) = k • C.cl u := by
  induction k with
  | zero => simp [unitClass_one C]
  | succ k ih => rw [pow_succ, (unitClass_mul_and_eq_iff C _ _ (hu.pow k) hu).1, ih, succ_nsmul]

theorem classFiltration_mono {t t' : ℝ} (h : t ≤ t') : C.G t ≤ C.G t' :=
  AddSubgroup.closure_mono (Set.image_mono fun _ hu => ⟨hu.1, hu.2.trans h⟩)

theorem prime_nsmul_mem_filtration {l : ℕ} (hl : l.Prime) (hl1 : ‖(l : K)‖ < 1) {ρ t : ℝ} (hρ : ρ < 1) (ht0 : 0 ≤ t)
    (ht : t ≤ ρ) {g : C.Q} (hg : g ∈ C.G t) : l • g ∈ C.G (max ρ ‖(l : K)‖ * t) := by
  obtain ⟨z, -, hz1, hzt, rfl⟩ := (mem_filtration_iff_normalForm C t ht0 g).1 hg
  have u1 := oneUnit_one_add C hz1
  rw [← unitClass_pow C (isUnit_of_oneUnit C u1)]
  have hθ0 : 0 ≤ max ρ ‖(l : K)‖ := (norm_nonneg _).trans (le_max_right _ _)
  have hb2 : ‖(1 + z) ^ l - 1‖ ≤ max ρ ‖(l : K)‖ * t := by
    refine (norm_one_add_pow_prime_sub_one_le₃ C hl hz1.le).trans (max_le ?_ ?_)
    · exact mul_le_mul (le_max_right _ _) hzt (norm_nonneg _) hθ0
    · calc ‖z‖ ^ l ≤ ‖z‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hz1.le hl.two_le
      _ = ‖z‖ * ‖z‖ := sq _
      _ ≤ ρ * t := mul_le_mul (hzt.trans ht) hzt (norm_nonneg _) ((norm_nonneg _).trans (hzt.trans ht))
      _ ≤ max ρ ‖(l : K)‖ * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
  have hlt : max ρ ‖(l : K)‖ * t < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right hθ0 (ht.trans hρ.le)) (max_lt hρ hl1)
  rw [Ce.G]
  exact AddSubgroup.subset_closure ⟨(1 + z) ^ l, ⟨lt_of_le_of_lt hb2 hlt, hb2⟩, rfl⟩

theorem prime_pow_nsmul_mem_filtration {l : ℕ} (hl : l.Prime) (hl1 : ‖(l : K)‖ < 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (m : ℕ) {g : C.Q} (hg : g ∈ C.G ρ) : l ^ m • g ∈ C.G (max ρ ‖(l : K)‖ ^ m * ρ) := by
  have hθ0 : 0 ≤ max ρ ‖(l : K)‖ := (norm_nonneg _).trans (le_max_right _ _)
  have hθ1 : max ρ ‖(l : K)‖ ≤ 1 := (max_lt hρ hl1).le
  induction m with
  | zero => simpa using hg
  | succ m ih =>
    have h := prime_nsmul_mem_filtration C hl hl1 hρ (mul_nonneg (pow_nonneg hθ0 m) hρ0)
      (mul_le_of_le_one_left hρ0 (pow_le_one₀ hθ0 hθ1)) ih
    rw [show max ρ ‖(l : K)‖ * (max ρ ‖(l : K)‖ ^ m * ρ) = max ρ ‖(l : K)‖ ^ (m + 1) * ρ by ring,
      ← mul_nsmul'] at h
    rw [show l ^ (m + 1) = l * l ^ m from pow_succ' l m]; exact h

theorem eq_zero_of_mem_filtration_geometric {θ ρ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (hρ : 0 ≤ ρ) (g : C.Q)
    (hg : ∀ m : ℕ, g ∈ C.G (θ ^ m * ρ)) : g = 0 := by
  obtain ⟨z, hz, hz1, -, rfl⟩ := (mem_filtration_iff_normalForm C ρ hρ g).1 (by simpa using hg 0)
  have hb : ∀ m : ℕ, ‖z‖ ≤ θ ^ m * ρ := fun m => by
    have := ((oneUnitNormalForm_holds K C).2.2 (θ ^ m * ρ) (mul_nonneg (pow_nonneg h0 m) hρ)).2 z 0 hz
      (map_zero _) hz1 (by simp)
    have h := this.1 (by rw [add_zero, unitClass_one, sub_zero]; exact hg m)
    simpa using h
  have hl : ‖z‖ ≤ 0 * ρ :=
    ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const ρ) hb
  rw [zero_mul] at hl
  rw [norm_le_zero_iff.mp hl, add_zero, unitClass_one]

end

theorem mem_compatibleSystems_iff₂ (l : ℕ) (M : Type) [AddCommGroup M] (f : ℕ → M) :
    f ∈ CompatibleDivisionSequences l M ↔ ∀ n, l • f (n + 1) = f n := by
  simp [CompatibleDivisionSequences, funext_iff, sub_eq_zero, LinearMap.funLeft_apply]

end PadicSections.G.LocalCurveModels
