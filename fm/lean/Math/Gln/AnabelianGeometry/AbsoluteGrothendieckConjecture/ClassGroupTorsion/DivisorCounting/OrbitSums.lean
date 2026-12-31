import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.IntermediateStatements

namespace AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {X : Type}

def divisorDegreeHom : (X →₀ ℤ) →+ ℤ :=
  AddMonoidHom.mk' dg fun _ _ => Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem orbitSums_degree_add (a b : X →₀ ℤ) : dg (a + b) = dg a + dg b := divisorDegreeHom.map_add a b
theorem orbitSums_degree_sub (a b : X →₀ ℤ) : dg (a - b) = dg a - dg b := divisorDegreeHom.map_sub a b
theorem orbitSums_degree_zsmul (n : ℤ) (a : X →₀ ℤ) : dg (n • a) = n * dg a := divisorDegreeHom.map_zsmul n a
theorem orbitSums_degree_single (x : X) (n : ℤ) : dg (Finsupp.single x n) = n := by simp [dg]

theorem degree_orbitSum (τ : Equiv.Perm X) (m : ℕ) (x : X) : dg (nm τ m x) = m := by
  have h : dg (nm τ m x) = ∑ i ∈ Finset.range m, dg (Finsupp.single ((τ ^ i) x) 1) :=
    map_sum divisorDegreeHom _ _
  rw [h]; simp [orbitSums_degree_single]

theorem orbitSums_degree_nonneg {E : X →₀ ℤ} (h : 0 ≤ E) : 0 ≤ dg E :=
  Finset.sum_nonneg fun x _ => h x

theorem orbitSums_degree_mono {E F : X →₀ ℤ} (h : E ≤ F) : dg E ≤ dg F := by
  have := orbitSums_degree_nonneg (sub_nonneg.2 h)
  rw [orbitSums_degree_sub] at this; omega

theorem orbitSum_nonneg (τ : Equiv.Perm X) (m : ℕ) (x : X) : 0 ≤ nm τ m x :=
  Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.2 zero_le_one

theorem orbitSum_add (τ : Equiv.Perm X) (a b : ℕ) (x : X) :
    nm τ (a + b) x = nm τ a x + nm τ b ((τ ^ a) x) := by
  unfold nm
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm a i, pow_add, Equiv.Perm.mul_apply]

theorem orbitSum_mul_of_periodic (τ : Equiv.Perm X) {d : ℕ} {x : X} (h : (τ ^ d) x = x) (j : ℕ) :
    nm τ (d * j) x = (j : ℤ) • nm τ d x := by
  induction j with
  | zero => simp [nm]
  | succ j ih =>
    rw [Nat.mul_succ, add_comm, orbitSum_add, h, ih]
    push_cast
    rw [add_smul, one_smul, add_comm]

theorem invariant_apply_perm_pow {τ : Equiv.Perm X} {E : X →₀ ℤ} (h : Inv τ E) (i : ℕ) (x : X) :
    E ((τ ^ i) x) = E x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih]

theorem invariant_orbitSum_of_periodic (τ : Equiv.Perm X) {m : ℕ} {x : X} (h : (τ ^ m) x = x) : Inv τ (nm τ m x) := by
  classical
  intro y
  have h1 : nm τ m x = ∑ i ∈ Finset.range m, Finsupp.single (τ ((τ ^ i) x)) 1 := by
    have h2 := Finset.sum_range_succ (fun i => (Finsupp.single ((τ ^ i) x) 1 : X →₀ ℤ)) m
    rw [Finset.sum_range_succ', h] at h2
    simp only [pow_zero, Equiv.Perm.one_apply, add_left_inj] at h2
    unfold nm
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ', Equiv.Perm.mul_apply]
  conv_lhs => rw [h1]
  unfold nm
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finsupp.single_apply, EmbeddingLike.apply_eq_iff_eq]

theorem invariant_divisor_add {τ : Equiv.Perm X} {a b : X →₀ ℤ} (ha : Inv τ a) (hb : Inv τ b) :
    Inv τ (a + b) := fun x => by rw [Finsupp.add_apply, Finsupp.add_apply, ha x, hb x]

theorem invariant_divisor_sub {τ : Equiv.Perm X} {a b : X →₀ ℤ} (ha : Inv τ a) (hb : Inv τ b) :
    Inv τ (a - b) := fun x => by rw [Finsupp.sub_apply, Finsupp.sub_apply, ha x, hb x]

theorem invariant_smul_single_of_fixed {τ : Equiv.Perm X} {P : X} (h : τ P = P) (n : ℤ) :
    Inv τ (n • Finsupp.single P 1) := by
  have h1 := invariant_orbitSum_of_periodic τ (m := 1) (x := P) (by simpa using h)
  have h2 : nm τ 1 P = Finsupp.single P 1 := by simp [nm]
  rw [h2] at h1
  intro x
  rw [Finsupp.smul_apply, Finsupp.smul_apply, h1 x]

theorem minimalPeriod_pos_of_invariant_ne_zero {τ : Equiv.Perm X} {E : X →₀ ℤ} (h : Inv τ E) {x : X} (hx : E x ≠ 0) :
    0 < Function.minimalPeriod τ x := by
  obtain ⟨i, j, hij, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (t := (E.support : Set X))
    (f := fun i : ℕ => (τ ^ i) x) (fun i => by
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]; rw [invariant_apply_perm_pow h]; exact hx)
    E.support.finite_toSet
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hij
  simp only [add_assoc, pow_add τ i, Equiv.Perm.mul_apply, EmbeddingLike.apply_eq_iff_eq] at e
  refine Function.IsPeriodicPt.minimalPeriod_pos (Nat.succ_pos c) ?_
  show τ^[c + 1] x = x
  rw [Equiv.Perm.iterate_eq_pow]; exact e.symm

theorem perm_pow_apply_eq_iff_minimalPeriod_dvd (τ : Equiv.Perm X) (m : ℕ) (x : X) :
    (τ ^ m) x = x ↔ Function.minimalPeriod τ x ∣ m := by
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt,
    Equiv.Perm.iterate_eq_pow]

theorem orbitSum_minimalPeriod_apply_orbit (τ : Equiv.Perm X) (x : X) {i : ℕ} (hi : i < Function.minimalPeriod τ x) :
    nm τ (Function.minimalPeriod τ x) x ((τ ^ i) x) = 1 := by
  classical
  unfold nm
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    rw [Finsupp.single_apply, if_neg]
    intro e
    apply hji
    refine Function.iterate_injOn_Iio_minimalPeriod (f := τ) (x := x) (Finset.mem_range.1 hj) hi ?_
    simpa only [Equiv.Perm.iterate_eq_pow] using e
  · intro h; exact absurd (Finset.mem_range.2 hi) h

theorem orbitSum_minimalPeriod_mul_le_iff {τ : Equiv.Perm X} {E : X →₀ ℤ} (h0 : 0 ≤ E) (h : Inv τ E) {x : X}
    (hx : 0 < Function.minimalPeriod τ x) (j : ℕ) :
    nm τ (Function.minimalPeriod τ x * j) x ≤ E ↔ (j : ℤ) ≤ E x := by
  classical
  rw [orbitSum_mul_of_periodic τ ((perm_pow_apply_eq_iff_minimalPeriod_dvd τ _ x).2 dvd_rfl)]
  constructor
  · intro hle
    have h1 := hle x
    have h2 := orbitSum_minimalPeriod_apply_orbit τ x hx
    rw [pow_zero, Equiv.Perm.one_apply] at h2
    rw [Finsupp.smul_apply, h2] at h1
    simpa using h1
  · intro hj y
    rw [Finsupp.smul_apply]
    by_cases hy : ∃ i < Function.minimalPeriod τ x, (τ ^ i) x = y
    · obtain ⟨i, hi, rfl⟩ := hy
      rw [orbitSum_minimalPeriod_apply_orbit τ x hi, invariant_apply_perm_pow h]
      simpa using hj
    · have h3 : nm τ (Function.minimalPeriod τ x) x y = 0 := by
        unfold nm
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finsupp.single_apply, if_neg fun e => hy ⟨i, Finset.mem_range.1 hi, e⟩]
      rw [h3, smul_zero]; exact h0 y
end
end AbsoluteGrothendieck.ClassGroupPTorsion
