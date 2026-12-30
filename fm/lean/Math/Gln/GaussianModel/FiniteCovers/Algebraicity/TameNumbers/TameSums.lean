import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Mean

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter Index

variable {I : Index} {X : Type*} [Plots I X]

namespace Index.N
variable (n : I.N) {m j : I.N} {f g : I.N → I.K} {a b c : I.K}

@[simp] theorem mem_range {n : I.N} (h : 0 < n) : j ∈ n.range ↔ j < n := by
  refine ⟨?_, fun lt => ⟨fun i => ⟨min (j.out i) (n.out i - 1), by omega⟩, val_inj.1 (j.is_out.congr ?_).eq⟩⟩
  · rintro ⟨k : ∀ i, Fin (n.out i - 1 + 1), rfl⟩
    refine lt_iff_out.2 ?_
    filter_upwards [out_pos h, out_mk (n.tame_of_le (k := fun i => k i) (.of_forall fun i => by omega))] with i a e
    exact e.trans_lt (by omega)
  · exact (lt_iff_out.1 lt).mono fun i k => congrArg _ (show _ = min _ _ by omega)

theorem exists_is (hf : Internal f) : ∃ r : I → ℕ → ℝ, ∀ j ≤ n, I.IsTameRepresentative (fun i => r i (j.out i)) (f j) :=
  (hf.plot ((internal_const n).clip indexed_id).isPlot).imp fun r e j le => by simpa only [clip_out_of_le le] using e j.out

theorem is_sum {r : I → ℕ → ℝ} (h : ∀ j < n, I.IsTameRepresentative (fun i => r i (j.out i)) (f j)) :
    I.IsTameRepresentative (fun i => ∑ k ∈ .range (n.out i), r i k) (n.sum f) := by
  rcases eq_zero_or_pos n with rfl | pos
  · simpa [sum] using I.is_zero.congr ((out_zero I).mono fun i e => by simp [e])
  refine (n.is_out.mul (n.range.is_mean (r := fun i (k : Fin _) => r i k) fun (k : ∀ i, Fin (n.out i - 1 + 1)) => ?_)).congr ?_
  · exact (h _ ((mem_range pos).1 ⟨k, rfl⟩)).congr <|
      (out_mk (n.tame_of_le (k := fun i => k i) (.of_forall fun i => by omega))).mono fun i => congrArg (r i)
  · filter_upwards [out_pos pos] with i p
    change _ * ((∑ k : Fin (n.out i - 1 + 1), r i k) / (Fintype.card (Fin (n.out i - 1 + 1)) : ℕ)) = _
    rw [← Finset.sum_range, Fintype.card_fin, Nat.sub_add_cancel p, mul_div_cancel₀ _ (by positivity)]

@[fun_prop] theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Internal.sum {n : X → I.N} {F : X → I.N → I.K} (hn : Internal n)
    (h : Internal fun z : X × I.N => F z.1 z.2) : Internal fun x => (n x).sum (F x) := by
  refine ⟨fun {_ p} k => ?_⟩
  obtain ⟨q, hq, e⟩ := hn.plot_below k
  obtain ⟨r, s⟩ := h.plot hq
  obtain ⟨m, t⟩ := hn.indexedN.plot k
  exact ⟨fun i j => ∑ k ∈ .range (m i j), r i (j, k), fun j => ((n (p j)).is_sum (r := fun i k => r i (j i, k)) fun k lt => by
    simpa only [e j k lt.le] using s fun i => (j i, k.out i)).congr ((t j).mono fun i e => by rw [e])⟩

@[simp] theorem sum_zero (f : I.N → I.K) : (0 : I.N).sum f = 0 := zero_mul _
@[simp] theorem sum_const (a : I.K) : (n.sum fun _ => a) = n.val * a := by simp [sum]

theorem sum_congr (e : ∀ j < n, f j = g j) : n.sum f = n.sum g := by
  rcases eq_zero_or_pos n with rfl | pos
  · simp
  · exact congrArg (n.val * ·) (n.range.mean_congr fun j m => e j ((mem_range pos).1 m))

theorem sum_succ (hf : Internal f := by fun_prop) : (n + 1).sum f = n.sum f + f n := by
  obtain ⟨r, e⟩ := (n + 1).exists_is hf
  exact ((n + 1).is_sum fun j h => e j h.le).unique ((n.is_sum fun j h => e j (le_add_right h.le)).add (e n le_self_add))
    (n.out_succ.mono fun i e => by rw [e, Finset.sum_range_succ])

theorem sum_split (m : I.N) (hf : Internal f := by fun_prop) : (n + m).sum f = n.sum f + m.sum fun j => f (n + j) := by
  obtain ⟨r, e⟩ := (n + m).exists_is hf
  refine ((n + m).is_sum fun j h => e j h.le).unique ((n.is_sum fun j h => e j (le_add_right h.le)).add
    (m.is_sum (r := fun i k => r i (n.out i + k)) fun j h => ?_)) ((n.out_add m).mono fun i e => by rw [e, Finset.sum_range_add])
  exact (e (n + j) (by gcongr)).congr ((n.out_add j).mono fun i => congrArg (r i))

theorem sum_add (hf : Internal f := by fun_prop) (hg : Internal g := by fun_prop) :
    (n.sum fun j => f j + g j) = n.sum f + n.sum g := by
  simp only [sum, n.range.mean_add hf hg, mul_add]

theorem sum_sub (hf : Internal f := by fun_prop) (hg : Internal g := by fun_prop) :
    (n.sum fun j => f j - g j) = n.sum f - n.sum g := by
  simp only [sum, n.range.mean_sub hf hg, mul_sub]

theorem sum_const_mul (a : I.K) (hf : Internal f := by fun_prop) : (n.sum fun j => a * f j) = a * n.sum f := by
  simp only [sum, n.range.mean_const_mul a hf, mul_left_comm]

theorem sum_mul_const (a : I.K) (hf : Internal f := by fun_prop) : (n.sum fun j => f j * a) = n.sum f * a := by
  simp only [sum, n.range.mean_mul_const a hf, mul_assoc]

theorem sum_neg (hf : Internal f := by fun_prop) : (n.sum fun j => -f j) = -n.sum f := by
  simp only [sum, n.range.mean_neg hf, mul_neg]

theorem sum_mono (h : ∀ j < n, f j ≤ g j) (hf : Internal f := by fun_prop) (hg : Internal g := by fun_prop) :
    n.sum f ≤ n.sum g := by
  rcases eq_zero_or_pos n with rfl | pos
  · simp
  · exact mul_le_mul_of_nonneg_left (n.range.mean_mono fun j m => h j ((mem_range pos).1 m)) n.val_nonneg

theorem sum_le (h : ∀ j < n, f j ≤ a) (hf : Internal f := by fun_prop) : n.sum f ≤ n.val * a := by
  simpa using n.sum_mono h

theorem le_sum (h : ∀ j < n, a ≤ f j) (hf : Internal f := by fun_prop) : n.val * a ≤ n.sum f := by
  simpa using n.sum_mono h

theorem sum_nonneg (h : ∀ j < n, 0 ≤ f j) : 0 ≤ n.sum f := by
  rcases eq_zero_or_pos n with rfl | pos
  · simp
  · exact mul_nonneg n.val_nonneg (n.range.mean_nonneg fun j m => h j ((mem_range pos).1 m))

theorem sum_le_sum (le : m ≤ n) (h : ∀ j < n, 0 ≤ f j) (hf : Internal f := by fun_prop) : m.sum f ≤ n.sum f := by
  obtain ⟨k, rfl⟩ := exists_add_of_le le
  rw [m.sum_split k, le_add_iff_nonneg_right]
  exact k.sum_nonneg fun j lt => h _ (by gcongr)

theorem single_le_sum (lt : j < n) (h : ∀ j < n, 0 ≤ f j) (hf : Internal f := by fun_prop) : f j ≤ n.sum f := by
  linarith [n.sum_le_sum (add_one_le_iff.2 lt) h, j.sum_succ hf, j.sum_nonneg fun k l => h k (l.trans lt)]

theorem sum_eq_single (lt : j < n) (h : ∀ k < n, k ≠ j → f k = 0) (hf : Internal f := by fun_prop) : n.sum f = f j := by
  obtain ⟨k, rfl⟩ := exists_add_of_le (add_one_le_iff.2 lt)
  rw [sum_split _ k, sum_succ _, j.sum_congr fun k l => h k (l.trans lt) l.ne,
    k.sum_congr fun m l => h (j + 1 + m) (by gcongr) (add_one_le_iff.1 le_self_add).ne']
  simp

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Family.mean_sum (s : Family X) (n : I.N) {F : X → I.N → I.K}
    (h : (Internal fun z : X × I.N => F z.1 z.2) := by fun_prop) :
    (s.mean fun x => n.sum fun j => F x j) = n.sum fun j => s.mean fun x => F x j := by
  simp only [sum]
  rw [s.mean_const_mul _, s.mean_comm _]

theorem sum_comm (m : I.N) {F : I.N → I.N → I.K} (h : (Internal fun z : I.N × I.N => F z.1 z.2) := by fun_prop) :
    (n.sum fun j => m.sum fun k => F j k) = m.sum fun k => n.sum fun j => F j k := by
  rw [sum, Family.mean_sum _ _, ← sum_const_mul _ _]
  rfl

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Family.ae_forall (s : Family X) (n : I.N) {F G : X → I.N → I.K} (h : ∀ j < n, ∀ᶠ x in s.ae, F x j ≤ G x j)
    (hF : (Internal fun z : X × I.N => F z.1 z.2) := by fun_prop) (hG : (Internal fun z : X × I.N => G z.1 z.2) := by fun_prop) :
    ∀ᶠ x in s.ae, ∀ j < n, F x j ≤ G x j := by
  have zero : (s.mean fun x => n.sum fun j => max (F x j - G x j) 0) ≤ 0 := by
    rw [s.mean_sum n, n.sum_congr fun j lt => s.mean_congr_ae ((h j lt).mono fun x k => max_eq_right (sub_nonpos.2 k))]
    simp
  filter_upwards [s.ae_eq_zero (fun x _ => n.sum_nonneg (by simp)) zero] with x e j lt
  simpa using (n.single_le_sum lt (by simp)).trans e.le

variable (f)

theorem telescope (hf : Internal f := by fun_prop) : (n.sum fun j => f (j + 1) - f j) = f n - f 0 := by
  obtain ⟨r, e⟩ := n.exists_is hf
  refine (n.is_sum (r := fun i k => r i (k + 1) - r i k) fun j h => ?_).unique ((e n le_rfl).sub (e 0 zero_le))
    ((out_zero I).mono fun i e => by rw [e, Finset.sum_range_sub])
  exact ((e _ (add_one_le_iff.2 h)).congr (j.out_succ.mono fun i => congrArg (r i))).sub (e j h.le)

theorem le_add_sum (h : ∀ j < n, f (j + 1) ≤ f j + g j) (hf : Internal f := by fun_prop) (hg : Internal g := by fun_prop) :
    f n ≤ f 0 + n.sum g := by
  linarith [n.telescope f, n.sum_mono fun j lt => sub_le_iff_le_add'.2 (h j lt)]

theorem add_sum_le (h : ∀ j < n, f j + g j ≤ f (j + 1)) (hf : Internal f := by fun_prop) (hg : Internal g := by fun_prop) :
    f 0 + n.sum g ≤ f n := by
  linarith [n.telescope f, n.sum_mono fun j lt => le_sub_iff_add_le'.2 (h j lt)]

theorem eq_add_sum (h : ∀ j < n, f (j + 1) = f j + g j) (hf : Internal f := by fun_prop) : f n = f 0 + n.sum g := by
  linarith [n.telescope f, n.sum_congr fun j lt => sub_eq_of_eq_add' (h j lt)]

theorem le_add_mul (h : ∀ j < n, f (j + 1) ≤ f j + c) (hf : Internal f := by fun_prop) : f n ≤ f 0 + n.val * c := by
  simpa using n.le_add_sum f h

theorem add_mul_le (h : ∀ j < n, f j + c ≤ f (j + 1)) (hf : Internal f := by fun_prop) : f 0 + n.val * c ≤ f n := by
  simpa using n.add_sum_le f h

theorem sum_le_of_ratio (h : ∀ j < n, f (j + 1) ≤ c * f j) (hf : Internal f := by fun_prop) :
    (1 - c) * n.sum f ≤ f 0 - f n := by
  linarith [n.le_add_sum f (g := fun j => (c - 1) * f j) fun j lt => by linarith [h j lt], n.sum_const_mul (c - 1) hf]

theorem exists_small_rise (pos : 0 < n) (hf : Internal f := by fun_prop) :
    ∃ j < n, n.val * (f (j + 1) - f j) ≤ f n - f 0 := by
  obtain ⟨j, m, le⟩ := n.range.exists_le_mean fun j => f (j + 1) - f j
  exact ⟨j, (mem_range pos).1 m, (mul_le_mul_of_nonneg_left le n.val_nonneg).trans_eq (n.telescope f)⟩

theorem exists_small_fall (pos : 0 < n) (hf : Internal f := by fun_prop) :
    ∃ j < n, n.val * (f j - f (j + 1)) ≤ f 0 - f n := by
  simpa only [neg_sub_neg] using n.exists_small_rise _ pos hf.neg

theorem exists_small_ratio (pos : 0 < n) (hc : 0 < c) (h : ∀ j ≤ n, 0 < f j) (le : (f n).log - (f 0).log ≤ n.val * c.log)
    (hf : Internal f := by fun_prop) : ∃ j < n, f (j + 1) ≤ c * f j := by
  obtain ⟨j, lt, k⟩ := n.exists_small_rise (fun j => (f (min j n)).log) pos (.log₀ (by fun_prop) fun j => h _ (by simp))
  have s := add_one_le_iff.2 lt
  simp only [min_eq_left s, min_eq_left lt.le, min_self, min_eq_left pos.le] at k
  refine ⟨j, lt, (K.log_le_log_iff (h _ s) (mul_pos hc (h _ lt.le))).1 ?_⟩
  linarith [le_of_mul_le_mul_left (k.trans le) pos, K.log_mul hc (h _ lt.le)]

theorem exists_crossing (pos : 0 < n) (h₀ : f 0 ≤ c) (h₁ : c ≤ f n) (hf : Internal f := by fun_prop) :
    ∃ j < n, f j ≤ c ∧ c ≤ f (j + 1) := by
  have real (r : ℕ → ℝ) (c n) : ∃ k ≤ n, r k ≤ max c (r 0) ∧ (k = n ∨ c ≤ r (k + 1)) := by
    induction n with
    | zero => simp
    | succ n h =>
      obtain ⟨k, le, a, b⟩ := h
      rcases le_total c (r (n + 1)) with h | h
      exacts [⟨k, by grind⟩, ⟨n + 1, by simp [h]⟩]
  obtain ⟨r, e⟩ := n.exists_is hf
  obtain ⟨j, lt, h⟩ := (n.eventually_exists (Q := fun i k => r i k ≤ max (c.out i) (r i ((0 : I.N).out i)) ∧
      min (c.out i) (r i (n.out i)) ≤ r i (k + 1))).1 <| by
    filter_upwards [out_pos pos, out_zero I] with i p z
    obtain ⟨k, le, a, b⟩ := real (r i) (c.out i) (n.out i - 1)
    exact ⟨k, by omega, z ▸ a, min_le_iff.2 (b.symm.imp_right fun e => le_of_eq (congrArg _ (by omega)))⟩
  exact ⟨j, lt, by simpa [h₀] using (e j lt.le).le (c.is_out.max (e 0 pos.le)) (h.mono fun _ => And.left),
    by simpa [h₁] using (c.is_out.min (e n le_rfl)).le (e _ (add_one_le_iff.2 lt)) ((h.and j.out_succ).mono fun _ k => k.2 ▸ k.1.2)⟩

theorem lt_of_step (h₀ : f 0 < c) (h : ∀ j < n, f j ≤ c → f (j + 1) < c) (hf : Internal f := by fun_prop) : f n < c := by
  rcases eq_zero_or_pos n with rfl | pos
  · exact h₀
  · exact not_le.1 fun k => let ⟨j, lt, a, b⟩ := n.exists_crossing f pos h₀.le k; (h j lt a).not_ge b

end Index.N
end FiniteCoverTheory.DivisibilityMarkings
