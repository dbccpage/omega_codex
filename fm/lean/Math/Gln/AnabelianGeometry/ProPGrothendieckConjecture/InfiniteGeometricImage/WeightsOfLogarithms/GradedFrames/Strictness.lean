import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OriginValueStatements

noncomputable section
namespace ProPGrothendieck.SO.F
open Matrix Module
variable {k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] [Fintype I]
theorem mem_of_forall_dual_comp_mem (K : Submodule k (I → k)) (V : Submodule Ω (I → Ω)) (H : ∀ u ∈ K, algebraMap k Ω ∘ u ∈ V) (x : I → Ω) (hx : ∀ φ : Ω →ₗ[k] k, φ ∘ x ∈ K) : x ∈ V := by
  classical
  let b := Basis.ofVectorSpace k Ω
  let s := Finset.univ.biUnion fun i => (b.repr (x i)).support
  have : x = ∑ t ∈ s, b t • (algebraMap k Ω ∘ (b.coord t ∘ x)) := funext fun i => by
    rw [Finset.sum_apply]
    conv_lhs => rw [← b.linearCombination_repr (x i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (Finset.mem_univ i)) _ (by simp)]
    exact Finset.sum_congr rfl fun t _ => by simp [Algebra.smul_def, mul_comm]
  rw [this]
  exact V.sum_mem fun t _ => V.smul_mem _ (H _ (hx _))
variable (μ : I → k) (M : Matrix I I Ω) (B : Matrix I I k)
omit [Fintype I] [Field Ω] [Algebra k Ω] in
theorem weight_filtration_of_eq_add_nat {A : Type} [Zero A] {μ : I → k} {m m' : k} {y : I → A} (i : ℕ) (e : m' = m + i) (u : Up μ m' y) : Up μ m y := fun a n => (u a n).elim fun j w => ⟨i + j, by rw [w, e]; push_cast; ring⟩
def sqV (m : k) : Submodule Ω (I → Ω) where
  carrier := {x | ∃ y, Up μ m y ∧ M *ᵥ x = M *ᵥ y}
  add_mem' := fun ⟨y, a, b⟩ ⟨y', a', b'⟩ => ⟨y + y', fun i n => by
    by_cases o : y i = 0
    · exact a' i fun o' => n (by simp [o, o'])
    · exact a i o, by rw [mulVec_add, mulVec_add, b, b']⟩
  zero_mem' := ⟨0, fun _ n => (n rfl).elim, rfl⟩
  smul_mem' := fun t _ ⟨y, a, b⟩ => ⟨t • y, fun i n => a i fun o => n (by simp [o]), by rw [mulVec_smul, mulVec_smul, b]⟩
def IsWeightRaisingMap : Prop := (∀ a b, M a b ≠ 0 → ∃ i : ℕ, μ a = μ b + 1 + i) ∧ (∀ a b, μ a = μ b + 1 → M a b = algebraMap k Ω (B a b)) ∧ (∀ a b, B a b ≠ 0 → μ a = μ b + 1 ∧ (μ b = 0 ∨ μ b = -1 ∨ μ b = -2)) ∧
  ∀ m u, (∀ a, μ a ≠ m → u a = 0) → B *ᵥ u = 0 → algebraMap k Ω ∘ u ∈ sqV μ M (m + 1)
variable {μ M B} [CharZero k]
open scoped Classical in
theorem sq_e (H : IsWeightRaisingMap μ M B) {m : k} {x : I → Ω} (u : Up μ m x) {c} (o : μ c = m + 1) (b) : M c b * x b = algebraMap k Ω (B c b) * if μ b = m then x b else 0 := by
  by_cases n : x b = 0
  · simp [n]
  obtain ⟨i, w⟩ := u b n
  by_cases q : μ b = m
  · rw [if_pos q, H.2.1 c b (by rw [o, q])]
  · rw [if_neg q, mul_zero]
    refine mul_eq_zero_of_left (by_contra fun g => ?_) _
    obtain ⟨i', w'⟩ := H.1 c b g
    have : ((i + i' : ℕ) : k) = 0 := by push_cast; linear_combination o - w' - w
    have := Nat.cast_eq_zero.1 this
    exact q (by rw [w, show i = 0 by omega]; simp)
theorem sq_st (H : IsWeightRaisingMap μ M B) {m : k} {x : I → Ω} (u : Up μ m x) (z : ∀ c, μ c = m + 1 → (M *ᵥ x) c = 0) : x ∈ sqV μ M (m + 1) := by
  classical
  let x0 : I → Ω := fun b => if μ b = m then x b else 0
  let K : Submodule k (I → k) := ⟨⟨⟨{u | (∀ a, μ a ≠ m → u a = 0) ∧ B *ᵥ u = 0}, fun ⟨a, b⟩ ⟨c, d⟩ => ⟨fun i n => by simp [a i n, c i n], by rw [mulVec_add, b, d, add_zero]⟩⟩, fun _ _ => rfl, mulVec_zero _⟩,
    fun t _ ⟨a, b⟩ => ⟨fun i n => by simp [a i n], by rw [mulVec_smul, b, smul_zero]⟩⟩
  have s : ∀ c, ∑ b, algebraMap k Ω (B c b) * x0 b = 0 := fun c => by
    by_cases o : μ c = m + 1
    · exact (Finset.sum_congr rfl fun b _ => (sq_e H u o b).symm).trans (z c o)
    · refine Finset.sum_eq_zero fun b _ => ?_
      by_cases q : μ b = m
      · rw [show B c b = 0 from by_contra fun g => o (q ▸ (H.2.2.1 c b g).1), map_zero, zero_mul]
      · simp [x0, q]
  have a : x0 ∈ sqV μ M (m + 1) := mem_of_forall_dual_comp_mem K _ (fun u h => H.2.2.2 m u h.1 h.2) x0 fun φ => ⟨fun a n => by simp [x0, n], funext fun c => by
    have := congrArg φ (s c)
    simpa [mulVec, dotProduct, ← Algebra.smul_def] using this⟩
  have b : x - x0 ∈ sqV μ M (m + 1) := ⟨x - x0, fun b n => by
    by_cases q : μ b = m
    · simp [x0, q] at n
    have n : x b ≠ 0 := by simpa [x0, q] using n
    obtain ⟨i, w⟩ := u b n
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 from fun o => q (by simp [w, o]))
    exact ⟨i, by rw [w]; push_cast; ring⟩, rfl⟩
  simpa using add_mem a b
omit [Field Ω] [Algebra k Ω] in
theorem sq_em {A : Type} [Zero A] (μ : I → k) (m : k) : ∃ N : ℕ, ∀ x : I → A, Up μ (m + N) x → x = 0 := by
  classical
  have : ∀ a, ∃ n : ℕ, ∀ i : ℕ, μ a = m + i → i < n := fun a => by
    by_cases h : ∃ i : ℕ, μ a = m + i
    · obtain ⟨j, h⟩ := h
      exact ⟨j + 1, fun i e => by rw [Nat.cast_injective (add_left_cancel (e.symm.trans h))]; exact j.lt_succ_self⟩
    · exact ⟨0, fun i e => (h ⟨i, e⟩).elim⟩
  choose f hf using this
  refine ⟨Finset.univ.sup f, fun x u => funext fun a => by_contra fun n => ?_⟩
  obtain ⟨i, w⟩ := u a n
  have := hf a (Finset.univ.sup f + i) (by rw [w]; push_cast; ring)
  have := Finset.le_sup (f := f) (Finset.mem_univ a)
  omega
theorem exists_weight_shift_mulVec_eq_three_weights (H : IsWeightRaisingMap μ M B) (N : ℕ) : ∀ (m : k) (x : I → Ω), Up μ m x → (∀ x' : I → Ω, Up μ (m + N) x' → x' = 0) → ∃ (t : ℕ) (y : I → Ω), Up μ (m + t) y ∧ M *ᵥ x = M *ᵥ y ∧ (y = 0 ∨ m + t = 0 ∨ m + t = -1 ∨ m + t = -2) := by
  classical
  induction N with
  | zero => exact fun m x u h => ⟨0, x, by simpa using u, rfl, .inl (h x (by simpa using u))⟩
  | succ N ih =>
    intro m x u h
    by_cases g : m = 0 ∨ m = -1 ∨ m = -2
    · exact ⟨0, x, by simpa using u, rfl, .inr (by simpa using g)⟩
    obtain ⟨y, uy, e⟩ := sq_st H u fun c o => Finset.sum_eq_zero fun b _ => by
      rw [sq_e H u o b]
      by_cases q : μ b = m
      · rw [show B c b = 0 from by_contra fun n => g (q ▸ (H.2.2.1 c b n).2), map_zero, zero_mul]
      · rw [if_neg q, mul_zero]
    obtain ⟨t, y', a, b, c⟩ := ih (m + 1) y uy fun x' v => h x' (by rwa [show m + ((N + 1 : ℕ) : k) = m + 1 + N by push_cast; ring])
    have q : m + 1 + (t : k) = m + ((t + 1 : ℕ) : k) := by push_cast; ring
    exact ⟨t + 1, y', q ▸ a, e.trans b, q ▸ c⟩
theorem sq_r (H : IsWeightRaisingMap μ M B) (x : I → Ω) : x ∈ sqV μ M (-2) := by
  classical
  rw [pi_eq_sum_univ x]
  refine sum_mem fun b _ => Submodule.smul_mem _ _ ?_
  obtain ⟨N, hN⟩ := sq_em (A := Ω) μ (μ b)
  obtain ⟨t, y, u, e, c⟩ := exists_weight_shift_mulVec_eq_three_weights H N (μ b) (fun j => if b = j then 1 else 0) (fun a n => ⟨0, by
    by_cases o : b = a
    · simp [o]
    · simp [o] at n⟩) hN
  rcases c with rfl | c | c | c
  · exact ⟨0, fun _ n => (n rfl).elim, e⟩
  · exact ⟨y, weight_filtration_of_eq_add_nat 2 (by rw [c]; norm_num) u, e⟩
  · exact ⟨y, weight_filtration_of_eq_add_nat 1 (by rw [c]; norm_num) u, e⟩
  · exact ⟨y, c ▸ u, e⟩
theorem sq_ab (H : IsWeightRaisingMap μ M B) (x : I → Ω) : (Up μ 1 x → M *ᵥ x = 0) ∧ Up μ (-1) (M *ᵥ x) ∧ (Up μ 1 (M *ᵥ x) → ∃ y, Up μ 0 y ∧ M *ᵥ x = M *ᵥ y) := by
  obtain ⟨y, u, e⟩ := sq_r H x
  refine ⟨fun v => ?_, fun a n => ?_, fun v => ?_⟩
  · obtain ⟨N, hN⟩ := sq_em (A := Ω) μ 1
    obtain ⟨t, y, -, e, c⟩ := exists_weight_shift_mulVec_eq_three_weights H N 1 x v hN
    rcases c with rfl | c | c | c
    · rw [e, mulVec_zero]
    · exact absurd (by linear_combination c) (Nat.cast_add_one_ne_zero (R := k) t)
    · exact absurd (by push_cast; linear_combination c) (Nat.cast_add_one_ne_zero (R := k) (t + 1))
    · exact absurd (by push_cast; linear_combination c) (Nat.cast_add_one_ne_zero (R := k) (t + 2))
  · rw [e] at n
    obtain ⟨b, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    obtain ⟨i, w⟩ := H.1 a b (left_ne_zero_of_mul o)
    obtain ⟨j, w'⟩ := u b (right_ne_zero_of_mul o)
    exact ⟨i + j, by rw [w, w']; push_cast; ring⟩
  · rw [e] at v ⊢
    obtain ⟨y', u', e'⟩ := sq_st H u fun c o => by_contra fun n => by
      obtain ⟨i, w⟩ := v c n
      exact Nat.cast_add_one_ne_zero (R := k) (i + 1) (by push_cast; linear_combination o - w)
    rw [e'] at v ⊢
    obtain ⟨y'', u'', e''⟩ := sq_st H u' fun c o => by_contra fun n => by
      obtain ⟨i, w⟩ := v c n
      exact Nat.cast_add_one_ne_zero (R := k) i (by linear_combination o - w)
    exact ⟨y'', (by norm_num : (-2 : k) + 1 + 1 = 0) ▸ u'', e''⟩
end ProPGrothendieck.SO.F
