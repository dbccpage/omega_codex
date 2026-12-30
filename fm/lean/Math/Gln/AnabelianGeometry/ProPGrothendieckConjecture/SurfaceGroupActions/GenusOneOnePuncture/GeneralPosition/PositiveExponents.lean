import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.DualNumberTraceIdentity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open Matrix ProPGrothendieck.SurfaceGroupOuterActions.A Filter Topology
theorem coeff_eq_zero_of_sum_mul_pow_eq_zero₂ {S : Set ℕ} (hS : S.Infinite) (X Y : ℕ → ℝ) (N : ℕ) (h : ∀ m ∈ S, ∑ r ∈ Finset.range N, (X r + m * Y r) * (r : ℝ) ^ m = 0) :
    ∀ r < N, r ≠ 0 → X r = 0 ∧ Y r = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
  rcases N.eq_zero_or_pos with rfl | N0
  · omega
  have p : (0 : ℝ) < N := by exact_mod_cast N0
  have t : Tendsto (fun m : ℕ => ∑ r ∈ Finset.range N, (X r * ((r : ℝ) / N) ^ m + Y r * (m * ((r : ℝ) / N) ^ m))) atTop (𝓝 (∑ r ∈ Finset.range N, (X r * 0 + Y r * 0))) :=
    tendsto_finsetSum _ fun r hr => by
      have a : (0 : ℝ) ≤ r / N := by positivity
      have b : (r : ℝ) / N < 1 := (div_lt_one p).2 (by exact_mod_cast Finset.mem_range.1 hr)
      exact ((tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul _).add ((tendsto_self_mul_const_pow_of_lt_one a b).const_mul _)
  simp only [mul_zero, add_zero, Finset.sum_const_zero] at t
  have f : ∃ᶠ m : ℕ in atTop, ∑ r ∈ Finset.range N, (X r * ((r : ℝ) / N) ^ m + Y r * (m * ((r : ℝ) / N) ^ m)) + X N = -(m * Y N) :=
    (Nat.frequently_atTop_iff_infinite.2 hS).mono fun m hm => by
      have := congrArg (· / (N : ℝ) ^ m) (h m hm)
      simp only [Finset.sum_range_succ, add_div, Finset.sum_div, zero_div, mul_div_cancel_right₀ _ (pow_pos p m).ne'] at this
      rw [eq_neg_iff_add_eq_zero, add_assoc, ← this]
      congr 1
      exact Finset.sum_congr rfl fun r _ => by rw [div_pow]; ring
  have y : Y N = 0 := by
    have := tendsto_nhds_unique_of_frequently_eq ((t.add_const (X N)).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))) (tendsto_const_nhds (x := -Y N))
      ((f.and_eventually (eventually_ne_atTop 0)).mono fun m ⟨a, b⟩ => by
        have : (m : ℝ) ≠ 0 := by exact_mod_cast b
        rw [a]; field_simp)
    simpa using this
  have x : X N = 0 := by
    have := tendsto_nhds_unique_of_frequently_eq (t.add_const (X N)) (tendsto_const_nhds (x := 0)) (f.mono fun m a => by rw [a, y]; simp)
    simpa using this
  intro r hr r0
  rcases (Nat.lt_succ_iff.1 hr).eq_or_lt with rfl | hr
  · exact ⟨x, y⟩
  exact ih (fun m hm => by simpa [Finset.sum_range_succ, x, y] using h m hm) r hr r0
variable {C A n : Type} [Field C] [CharZero C] [CommRing A] [Algebra C A] [Fintype n] [DecidableEq n]
theorem coeff_eq_zero_of_sum_pow_eq_zero {S : Set ℕ} (hS : S.Infinite) (X Y : ℕ → C) (N : ℕ) (h : ∀ m ∈ S, ∑ r ∈ Finset.range N, (X r + m * Y r) * (r : C) ^ m = 0) (r) (hr : r < N) (r0 : r ≠ 0) :
    X r = 0 ∧ Y r = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ, ← Module.forall_dual_apply_eq_zero_iff ℚ (Y r), ← forall_and]
  intro φ
  have := coeff_eq_zero_of_sum_mul_pow_eq_zero₂ hS (fun r => φ (X r)) (fun r => φ (Y r)) N (fun m hm => by
    have := congrArg (fun x => (φ x : ℝ)) (h m hm)
    simp only [map_sum, map_zero, Rat.cast_sum, Rat.cast_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Nat.cast_pow (α := C), mul_comm _ ((r ^ m : ℕ) : C), ← nsmul_eq_mul (r ^ m), ← nsmul_eq_mul m (Y r), map_nsmul, map_add, map_nsmul]
    simp only [nsmul_eq_mul]; push_cast; ring) r hr r0
  exact_mod_cast this
theorem add_swap_eq_zero_of_sum_sub_pow_eq_zero {S : Set ℕ} (hS : S.Infinite) (m2 : ∀ m ∈ S, Even m) {a : n → ℤ} (ha : c2g 2 fun i => (a i : C)) (x y : n → n → C)
    (h : ∀ m ∈ S, ∑ i, ∑ j, (x i j + m * y i j) * ((a i : C) - a j) ^ m = 0) (i j : n) (ij : i ≠ j) : x i j + x j i = 0 ∧ y i j + y j i = 0 := by
  let d (z : n × n) : ℕ := (a z.1 - a z.2).natAbs
  have q : ∀ z m, Even m → (d z : C) ^ m = ((a z.1 : C) - a z.2) ^ m := fun z m e => by
    rw [← Int.cast_natCast, ← Int.cast_sub, ← Int.cast_pow, ← Int.cast_pow, Int.natCast_natAbs, e.pow_abs]
  have b : ∀ z, d z < Finset.univ.sup d + 1 := fun z => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ z))
  have := coeff_eq_zero_of_sum_pow_eq_zero hS (fun r => ∑ z with d z = r, x z.1 z.2) (fun r => ∑ z with d z = r, y z.1 z.2) _ (fun m hm => by
    rw [← h m hm, ← Fintype.sum_prod_type', ← Finset.sum_fiberwise_of_maps_to (g := d) (fun z _ => Finset.mem_range.2 (b z))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [← (Finset.mem_filter.1 hz).2, q _ _ (m2 m hm)]) _ (b (i, j)) fun e => (ha i j ij).1 (congrArg _ (sub_eq_zero.1 (Int.natAbs_eq_zero.1 e)))
  have e : (Finset.univ.filter fun z => d z = d (i, j)) = {(i, j), (j, i)} := by
    ext ⟨k, l⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      simpa using ((ha i j ij).2 k l (by rw [← q (i, j) 2 even_two, ← q (k, l) 2 even_two, h])).symm
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · simp only [d]; omega
  simp only [e] at this
  rw [Finset.sum_pair (by simp [ij]), Finset.sum_pair (by simp [ij])] at this
  exact this
omit [DecidableEq n] in
theorem exists_pos_int_general_position : ∃ a : n → ℤ, (∀ i, 0 < a i) ∧ c2g 2 fun i => (a i : C) := by
  have k : ∀ u v : ℕ, (u < v ∧ 2 * 2 ^ u ≤ (2 : ℤ) ^ v) ∨ (u = v ∧ 2 ^ u = (2 : ℤ) ^ v) ∨ (v < u ∧ 2 * 2 ^ v ≤ (2 : ℤ) ^ u) := fun u v => by
    have : ∀ u v : ℕ, u < v → 2 * 2 ^ u ≤ (2 : ℤ) ^ v := fun u v h => by rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two h
    exact (lt_trichotomy u v).imp (fun h => ⟨h, this _ _ h⟩) (.imp (fun h => ⟨h, by rw [h]⟩) fun h => ⟨h, this _ _ h⟩)
  have w : ∀ i j k l : ℕ, i ≠ j → (2 : ℤ) ^ i - 2 ^ j = 2 ^ k - 2 ^ l → i = k ∧ j = l := fun i j u v ij h => by
    have := k i j; have := k i u; have := k v j; have := k v u
    have p : ∀ u : ℕ, 0 < (2 : ℤ) ^ u := fun u => by positivity
    have := p i; have := p j; have := p u; have := p v
    generalize (2 : ℤ) ^ i = a, (2 : ℤ) ^ j = b, (2 : ℤ) ^ u = c, (2 : ℤ) ^ v = d at *
    omega
  let e : n → ℕ := fun i => Fintype.equivFin n i
  have he : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin n).injective
  refine ⟨fun i => 2 ^ e i, fun i => by positivity, fun i j ij => ⟨fun h => ?_, fun k l h => ?_⟩⟩
  · exact ij (he (w _ _ (e j) (e j) (he.ne ij) (congrArg (· - _) (Int.cast_injective h))).1)
  have h' : ((2 : ℤ) ^ e i - 2 ^ e j) ^ 2 = (2 ^ e k - 2 ^ e l) ^ 2 := Int.cast_injective (α := C) (by simpa only [Int.cast_pow _ 2, Int.cast_sub] using h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h | h
  · obtain ⟨a, b⟩ := w _ _ _ _ (he.ne ij) h
    rw [he a, he b]
  · obtain ⟨a, b⟩ := w _ _ _ _ (he.ne ij) (h.trans (neg_sub _ _))
    rw [he a, he b, Sym2.eq_swap]
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
