import DistanceToACommonAccount

/-!
# The distance on a cycle for any finite set of values (target 043, continued)

For a consistent table on a cycle of length `n`, let `c` be the largest total weight on assignments
that fits under the table on every edge. The distance to the nearest common account is
`(1 - c) / n`. The same `c` is the smallest cost of a cover: weights between zero and one on the
value pairs of each edge that add up to at least one along every assignment.

Section 1 is the equality of the largest packing and the smallest cover over the rational numbers,
with a proof that removes one variable at a time. Section 2 is the formula. Section 3 is a table on
four variables with three values for which covers by zeros and ones are not enough.
-/

set_option linter.unusedSectionVars false

open Finset Relation

namespace CommonAccount

/-! ## 1. Packings and covers -/

section Duality

/-- Some number lies above all of one finite family and below all of another when each of the first
is at most each of the second. -/
theorem exists_between {α β : Type} [Fintype α] [Fintype β] (l : α → ℚ) (u : β → ℚ)
    (h : ∀ a b, l a ≤ u b) : ∃ t, (∀ a, l a ≤ t) ∧ ∀ b, t ≤ u b := by
  classical
  by_cases hα : Nonempty α
  · obtain ⟨a, _, ha⟩ := Finset.exists_max_image univ l Finset.univ_nonempty
    exact ⟨l a, fun a' => ha a' (mem_univ _), fun b => h a b⟩
  · by_cases hβ : Nonempty β
    · obtain ⟨b, _, hb⟩ := Finset.exists_min_image univ u Finset.univ_nonempty
      exact ⟨u b, fun a => h a b, fun b' => hb b' (mem_univ _)⟩
    · exact ⟨0, fun a => (hα ⟨a⟩).elim, fun b => (hβ ⟨b⟩).elim⟩

/-- **Finitely many linear inequalities have a solution, or some nonnegative combination of them
contradicts itself.** The proof removes one variable at a time. -/
theorem solve_or_refute : ∀ (k : ℕ) (ι : Type) [Fintype ι] (A : ι → Fin k → ℚ) (b : ι → ℚ),
    (∃ z : Fin k → ℚ, ∀ i, ∑ j, A i j * z j ≤ b i) ∨
      ∃ l : ι → ℚ, (∀ i, 0 ≤ l i) ∧ (∀ j, ∑ i, l i * A i j = 0) ∧ ∑ i, l i * b i < 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro ι _ A b
    by_cases h : ∀ i, 0 ≤ b i
    · left; exact ⟨fun _ => 0, fun i => by simpa using h i⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      right
      exact ⟨fun i' => if i' = i then 1 else 0, fun i' => by dsimp only; split_ifs <;> norm_num,
        fun j => j.elim0, by simpa using hi⟩
  | succ k ih =>
    intro ι _ A b
    -- the new inequalities are combinations of the old ones without the first variable
    let R := {i // A i 0 = 0} ⊕ ({i // 0 < A i 0} × {i // A i 0 < 0})
    let M : R → ι → ℚ := Sum.elim (fun i i' => if i' = i.1 then 1 else 0)
      fun q i' => (if i' = q.1.1 then - A q.2.1 0 else 0) + if i' = q.2.1 then A q.1.1 0 else 0
    have hM : ∀ r i, 0 ≤ M r i := by
      rintro (i | ⟨⟨p, hp⟩, ⟨q, hq⟩⟩) i'
      · simp only [M, Sum.elim_inl]; split_ifs <;> norm_num
      · simp only [M, Sum.elim_inr]
        refine add_nonneg ?_ ?_ <;> split_ifs <;> linarith
    have hsum : ∀ (f : ι → ℚ) r, ∑ i, M r i * f i = Sum.elim (fun i : {i // A i 0 = 0} => f i.1)
        (fun q : {i // 0 < A i 0} × {i // A i 0 < 0} => - A q.2.1 0 * f q.1.1 + A q.1.1 0 * f q.2.1)
        r := by
      rintro f (i | ⟨⟨p, hp⟩, ⟨q, hq⟩⟩)
      · simp [M]
      · simp [M, add_mul, Finset.sum_add_distrib]
    rcases ih R (fun r j => ∑ i, M r i * A i j.succ) (fun r => ∑ i, M r i * b i) with ⟨z, hz⟩ | ⟨l, h0, h1, h2⟩
    · left
      let f : ι → ℚ := fun i => b i - ∑ j : Fin k, A i j.succ * z j
      have hf : ∀ r, 0 ≤ ∑ i, M r i * f i := by
        intro r
        have h1 := hz r
        have h2 : ∑ j : Fin k, (∑ i, M r i * A i j.succ) * z j
            = ∑ i, M r i * ∑ j : Fin k, A i j.succ * z j := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp only [f, mul_sub, Finset.sum_sub_distrib]
        rw [← h2]; linarith
      obtain ⟨t, ht1, ht2⟩ := exists_between (fun q : {i // A i 0 < 0} => f q.1 / A q.1 0)
        (fun p : {i // 0 < A i 0} => f p.1 / A p.1 0) fun q p => by
          have h1 := hf (Sum.inr (p, q))
          rw [hsum] at h1
          simp only [Sum.elim_inr] at h1
          have hp := p.2; have hq := q.2
          rw [div_le_iff_of_neg hq, div_mul_eq_mul_div, div_le_iff₀ hp]
          linarith
      refine ⟨Fin.cons t z, fun i => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have goal : A i 0 * t ≤ f i := by
        rcases lt_trichotomy (A i 0) 0 with h | h | h
        · have := ht1 ⟨i, h⟩
          rw [div_le_iff_of_neg h] at this; linarith
        · have := hf (Sum.inl ⟨i, h⟩)
          rw [hsum] at this
          rw [h, zero_mul]; exact this
        · have := ht2 ⟨i, h⟩
          rw [le_div_iff₀ h] at this; linarith
      simp only [f] at goal; linarith
    · right
      have hswap : ∀ f : ι → ℚ, ∑ i, (∑ r, l r * M r i) * f i = ∑ r, l r * ∑ i, M r i * f i := by
        intro f
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      refine ⟨fun i => ∑ r, l r * M r i, fun i => Finset.sum_nonneg fun r _ =>
        mul_nonneg (h0 r) (hM r i), fun j => ?_, ?_⟩
      · rw [hswap]
        refine Fin.cases ?_ (fun j => ?_) j
        · refine Finset.sum_eq_zero fun r _ => ?_
          rw [hsum]
          rcases r with i | q
          · simp [i.2]
          · simp only [Sum.elim_inr]; ring
        · exact h1 j
      · rw [hswap]; exact h2

/-- The same for any finite set of variables. -/
theorem solve_or_refute' {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → ℚ) (b : ι → ℚ) :
    (∃ z : κ → ℚ, ∀ i, ∑ j, A i j * z j ≤ b i) ∨
      ∃ l : ι → ℚ, (∀ i, 0 ≤ l i) ∧ (∀ j, ∑ i, l i * A i j = 0) ∧ ∑ i, l i * b i < 0 := by
  classical
  let e := Fintype.equivFin κ
  rcases solve_or_refute _ ι (fun i j => A i (e.symm j)) b with ⟨z, hz⟩ | ⟨l, h0, h1, h2⟩
  · refine Or.inl ⟨fun j => z (e j), fun i => ?_⟩
    rw [← Equiv.sum_comp e.symm]
    simpa using hz i
  · exact Or.inr ⟨l, h0, fun j => by simpa using h1 (e j), h2⟩

/-- **The largest packing equals the smallest cover**, and both are attained. -/
theorem packing_eq_cover {ι κ : Type} [Fintype ι] [Fintype κ] {A : ι → κ → ℚ} {b : ι → ℚ}
    (hA : ∀ i k, 0 ≤ A i k) (hb : ∀ i, 0 ≤ b i) (hpos : ∀ k, ∃ i, 0 < A i k) :
    ∃ (μ : κ → ℚ) (y : ι → ℚ), (∀ k, 0 ≤ μ k) ∧ (∀ i, 0 ≤ y i) ∧
      (∀ i, ∑ k, A i k * μ k ≤ b i) ∧ (∀ k, 1 ≤ ∑ i, y i * A i k) ∧
      ∑ k, μ k = ∑ i, y i * b i := by
  classical
  -- one system of inequalities for both, with the two values compared
  let N : ι ⊕ κ ⊕ Unit ⊕ κ ⊕ ι → κ ⊕ ι → ℚ :=
    Sum.elim (fun i => Sum.elim (A i) fun _ => 0) <|
    Sum.elim (fun k => Sum.elim (fun _ => 0) fun i => - A i k) <|
    Sum.elim (fun _ => Sum.elim (fun _ => -1) b) <|
    Sum.elim (fun k => Sum.elim (fun k' => if k' = k then -1 else 0) fun _ => 0)
      fun i => Sum.elim (fun _ => 0) fun i' => if i' = i then -1 else 0
  let c : ι ⊕ κ ⊕ Unit ⊕ κ ⊕ ι → ℚ :=
    Sum.elim b <| Sum.elim (fun _ => -1) <| Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 0) fun _ => 0
  have weak : ∀ (μ : κ → ℚ) (y : ι → ℚ), (∀ k, 0 ≤ μ k) → (∀ i, 0 ≤ y i) →
      (∀ i, ∑ k, A i k * μ k ≤ b i) → ∀ q, (∀ k, q ≤ ∑ i, y i * A i k) →
      q * ∑ k, μ k ≤ ∑ i, y i * b i := by
    intro μ y h1 h2 h3 q h4
    calc q * ∑ k, μ k = ∑ k, q * μ k := Finset.mul_sum _ _ _
      _ ≤ ∑ k, (∑ i, y i * A i k) * μ k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h4 k) (h1 k)
      _ = ∑ i, y i * ∑ k, A i k * μ k := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h3 i) (h2 i)
  rcases solve_or_refute' N c with ⟨z, hz⟩ | ⟨l, h0, h1, h2⟩
  · have g1 := fun i => hz (Sum.inl i)
    have g2 := fun k => hz (Sum.inr (Sum.inl k))
    have g3 := hz (Sum.inr (Sum.inr (Sum.inl ())))
    have g4 := fun k => hz (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    have g5 := fun i => hz (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
    simp only [N, c, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, neg_mul, one_mul, ite_mul, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at g1 g2 g3 g4 g5
    have p1 : ∀ k, 0 ≤ z (Sum.inl k) := fun k => by linarith [g4 k]
    have p2 : ∀ i, 0 ≤ z (Sum.inr i) := fun i => by linarith [g5 i]
    have p3 : ∀ k, 1 ≤ ∑ i, z (Sum.inr i) * A i k := fun k => by
      have := g2 k
      simp only [mul_comm] at this ⊢
      linarith
    refine ⟨fun k => z (Sum.inl k), fun i => z (Sum.inr i), p1, p2, g1, p3, le_antisymm ?_ ?_⟩
    · simpa using weak _ _ p1 p2 g1 1 p3
    · simp only [mul_comm] at g3 ⊢; linarith
  · exfalso
    have g1 := fun k => h1 (Sum.inl k)
    have g2 := fun i => h1 (Sum.inr i)
    simp only [N, c, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero, mul_neg, mul_one,
      Finset.sum_const_zero, add_zero, zero_add, mul_ite, Finset.sum_neg_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.univ_unique, Finset.sum_singleton] at g1 g2 h2
    generalize hq : l (Sum.inr (Sum.inr (Sum.inl ()))) = q at g1 g2
    have q0 : 0 ≤ q := hq ▸ h0 _
    let s : ι → ℚ := fun i => l (Sum.inl i)
    let t : κ → ℚ := fun k => l (Sum.inr (Sum.inl k))
    have hs : ∀ i, 0 ≤ s i := fun i => h0 _
    have ht : ∀ k, 0 ≤ t k := fun k => h0 _
    have e1 : ∀ k, q ≤ ∑ i, s i * A i k := fun k => by
      have := g1 k; have h3 := h0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
      simp only [s]; linarith
    have e2 : ∀ i, ∑ k, A i k * t k ≤ q * b i := fun i => by
      have := g2 i; have h3 := h0 (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
      simp only [t, mul_comm] at this ⊢; linarith
    have e3 : ∑ i, s i * b i < ∑ k, t k := by simp only [s, t]; linarith
    rcases q0.eq_or_lt with h | h
    · subst h
      have h3 : ∀ k, t k = 0 := fun k => by
        obtain ⟨i, hi⟩ := hpos k
        have h4 := e2 i
        rw [zero_mul] at h4
        have h5 := (Finset.single_le_sum (fun k _ => mul_nonneg (hA i k) (ht k)) (mem_univ k)).trans h4
        have h6 : 0 ≤ A i k * t k := mul_nonneg hi.le (ht k)
        exact (mul_eq_zero.1 (le_antisymm h5 h6)).resolve_left hi.ne'
      simp only [h3, Finset.sum_const_zero] at e3
      exact absurd e3 (not_lt.2 (Finset.sum_nonneg fun i _ => mul_nonneg (hs i) (hb i)))
    · have h3 := weak (fun k => t k / q) s (fun k => div_nonneg (ht k) q0) hs (fun i => by
        have := e2 i
        simp only [mul_div_assoc'] 
        rw [← Finset.sum_div, div_le_iff₀ h]; linarith) q e1
      rw [← Finset.sum_div, mul_div_cancel₀ _ h.ne'] at h3
      linarith

end Duality

/-! ## 2. The formula -/

section Formula

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} [NeZero n] {P : Table (Fin n) X}

/-- Weights on the value pairs of each edge that add up to at least one along every assignment. -/
structure IsCover (y : Fin n → X → X → ℚ) : Prop where
  nonneg : ∀ i a b, 0 ≤ y i a b
  le_one : ∀ i a b, y i a b ≤ 1
  hits : ∀ x : Fin n → X, 1 ≤ ∑ i, y i (x i) (x (i + 1))

/-- The expected weight that the table gives to `y`. -/
def coverCost (P : Table (Fin n) X) (y : Fin n → X → X → ℚ) : ℚ :=
  ∑ i, ∑ a, ∑ b, y i a b * P i (i + 1) a b

/-- Nonnegative weights on assignments whose table stays below `P` on every edge. -/
structure FitsUnder (P : Table (Fin n) X) (μ : (Fin n → X) → ℚ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  below : ∀ i a b, tableOf μ i (i + 1) a b ≤ P i (i + 1) a b

theorem sum_cover (μ : (Fin n → X) → ℚ) (y : Fin n → X → X → ℚ) :
    ∑ x, μ x * ∑ i, y i (x i) (x (i + 1)) = coverCost (tableOf μ) y := by
  unfold coverCost tableOf
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ x : Fin n → X, μ x * y i (x i) (x (i + 1))
      = ∑ a, ∑ b, y i a b * if x i = a ∧ x (i + 1) = b then μ x else 0 := fun x => by
    rw [Finset.sum_eq_single (x i) (fun a _ ha => Finset.sum_eq_zero fun b _ => by
      rw [ite_eq_right (fun h => ha h.1.symm), mul_zero]) (by simp),
      Finset.sum_eq_single (x (i + 1)) (fun b _ hb => by
        rw [ite_eq_right (fun h => hb h.2.symm), mul_zero]) (by simp)]
    simp [mul_comm]
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_comm]

/-- **Every cover bounds the distance from below.** -/
theorem cover_lower_bound (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    {y : Fin n → X → X → ℚ} (hy : IsCover y) {ν : (Fin n → X) → ℚ} (hν : IsAccount ν) :
    (1 - coverCost P y) / n ≤ tableDist (SimpleGraph.cycleGraph n) P (tableOf ν) := by
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.2 (by omega)
  have h1 : 1 ≤ coverCost (tableOf ν) y := by
    rw [← sum_cover, ← hν.total]
    exact Finset.sum_le_sum fun x _ => le_mul_of_one_le_right (hν.nonneg x) (hy.hits x)
  have h2 : ∀ i, ∑ a, ∑ b, y i a b * tableOf ν i (i + 1) a b
      ≤ ∑ a, ∑ b, y i a b * P i (i + 1) a b
        + tableDist (SimpleGraph.cycleGraph n) P (tableOf ν) := by
    intro i
    refine le_trans ?_ (add_le_add_right (tv_le_tableDist P (tableOf ν) (adj_next hn i)) _)
    have h3 : ∑ a, ∑ b, (tableOf ν i (i + 1) a b - P i (i + 1) a b) = 0 := by
      simp only [Finset.sum_sub_distrib]
      rw [hP.total _ _ (adj_next hn i), tableOf_total, hν.total, sub_self]
    have h4 : ∀ a b, y i a b * tableOf ν i (i + 1) a b - y i a b * P i (i + 1) a b
        ≤ (|P i (i + 1) a b - tableOf ν i (i + 1) a b|
          + (tableOf ν i (i + 1) a b - P i (i + 1) a b)) / 2 := by
      intro a b
      have a1 := hy.nonneg i a b; have a2 := hy.le_one i a b
      rw [← mul_sub, abs_sub_comm]
      rcases le_total 0 (tableOf ν i (i + 1) a b - P i (i + 1) a b) with h | h
      · rw [abs_of_nonneg h]; linarith [mul_le_of_le_one_left h a2]
      · rw [abs_of_nonpos h]; linarith [mul_nonpos_of_nonneg_of_nonpos a1 h]
    have h5 := Finset.sum_le_sum fun a (_ : a ∈ univ) => Finset.sum_le_sum fun b (_ : b ∈ univ) => h4 a b
    simp only [← Finset.sum_div, Finset.sum_add_distrib] at h5
    simp only [Finset.sum_sub_distrib] at h3 h5
    rw [h3, add_zero] at h5
    unfold tv; linarith
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ univ) => h2 i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
  change coverCost (tableOf ν) y ≤ coverCost P y + _ at h6
  rw [div_le_iff₀ hn0]; linarith

/-- **Weights that fit under the table give a close account**: what is missing is filled in by a
table within `1 / n` of an account. -/
theorem account_of_fitsUnder (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P) {μ : (Fin n → X) → ℚ} (hμ : FitsUnder P μ) :
    ∃ ν, IsAccount ν ∧
      tableDist (SimpleGraph.cycleGraph n) P (tableOf ν) ≤ (1 - ∑ x, μ x) / n := by
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.2 (by omega)
  -- the bound holds on both readings of an edge
  have hb : ∀ i j, (SimpleGraph.cycleGraph n).Adj i j → ∀ a b, tableOf μ i j a b ≤ P i j a b := by
    intro i j h a b
    rcases eq_next_of_adj hn h with rfl | rfl
    · exact hμ.below i a b
    · rw [tableOf_symm, hP.symm _ _ h.symm]; exact hμ.below j b a
  have htot : ∑ x, μ x ≤ 1 := by
    rw [← tableOf_total μ 0 (0 + 1), ← hP.total _ _ (adj_next hn 0)]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hμ.below 0 a b
  rcases htot.eq_or_lt with h1 | h1
  · refine ⟨μ, ⟨hμ.nonneg, h1⟩, ?_⟩
    rw [h1, sub_self, zero_div]
    refine tableDist_le_iff.2 ⟨le_rfl, fun i j h => ?_⟩
    have h2 : P i j = tableOf μ i j := by
      have h3 : ∑ q : X × X, (P i j q.1 q.2 - tableOf μ i j q.1 q.2) = 0 := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_sub_distrib]
        rw [hP.total _ _ h, tableOf_total, h1, sub_self]
      funext a b
      have := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sub_nonneg.2 (hb i j h q.1 q.2)).1 h3
        (a, b) (mem_univ _)
      exact sub_eq_zero.1 this
    rw [h2, tv_eq_zero_iff.2 rfl]
  · have hr : 0 < 1 - ∑ x, μ x := by linarith
    -- the rest of the table, scaled to total one
    let Q : Table (Fin n) X := fun i j a b => (P i j a b - tableOf μ i j a b) / (1 - ∑ x, μ x)
    have hQ : IsTable (SimpleGraph.cycleGraph n) Q := by
      refine ⟨fun i j h a b => div_nonneg (sub_nonneg.2 (hb i j h a b)) hr.le, fun i j h => ?_,
        fun i j h a b => ?_⟩
      · simp only [Q, ← Finset.sum_div, Finset.sum_sub_distrib]
        rw [hP.total _ _ h, tableOf_total, div_self hr.ne']
      · simp only [Q]; rw [hP.symm i j h, tableOf_symm μ i j]
    have hQC : Consistent (SimpleGraph.cycleGraph n) Q := fun i j k h h' a => by
      simp only [Q, ← Finset.sum_div, Finset.sum_sub_distrib]
      rw [hC i j k h h' a, tableOf_margin, tableOf_margin]
    obtain ⟨κ, hκ, hle⟩ := cycle_distance_le hn hQ hQC
    refine ⟨fun x => μ x + (1 - ∑ x, μ x) * κ x,
      ⟨fun x => add_nonneg (hμ.nonneg x) (mul_nonneg hr.le (hκ.nonneg x)), ?_⟩, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hκ.total]; ring
    · refine tableDist_le_iff.2 ⟨div_nonneg hr.le hn0.le, fun i j h => ?_⟩
      have h2 : ∀ a b, tableOf (fun x => μ x + (1 - ∑ x, μ x) * κ x) i j a b
          = tableOf μ i j a b + (1 - ∑ x, μ x) * tableOf κ i j a b := fun a b => by
        unfold tableOf
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      have h3 : ∀ a b, |P i j a b - tableOf (fun x => μ x + (1 - ∑ x, μ x) * κ x) i j a b|
          = (1 - ∑ x, μ x) * |Q i j a b - tableOf κ i j a b| := fun a b => by
        rw [h2, ← abs_of_pos hr, ← abs_mul, abs_of_pos hr]
        congr 1
        simp only [Q]; field_simp; ring
      have h4 : tv (P i j) (tableOf (fun x => μ x + (1 - ∑ x, μ x) * κ x) i j)
          = (1 - ∑ x, μ x) * tv (Q i j) (tableOf κ i j) := by
        unfold tv
        simp only [h3, ← Finset.mul_sum]; ring
      rw [h4, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left ((tv_le_tableDist Q (tableOf κ) h).trans hle) hr.le

/-- **The exact distance on a cycle, for any finite set of values.** Let `c` be the largest total
weight that fits under the table. It is also the smallest cost of a cover, both are attained, and
the distance is `(1 - c) / n`. -/
theorem cycle_distance_formula (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P) :
    ∃ c, IsGreatest {r | ∃ μ, FitsUnder P μ ∧ ∑ x, μ x = r} c ∧
      IsLeast {r | ∃ y, IsCover y ∧ coverCost P y = r} c ∧
      IsDistance (SimpleGraph.cycleGraph n) P ((1 - c) / n) := by
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.2 (by omega)
  have hP0 : ∀ i a b, 0 ≤ P i (i + 1) a b := fun i => hP.nonneg _ _ (adj_next hn i)
  obtain ⟨μ, y, h1, h2, h3, h4, h5⟩ := packing_eq_cover (ι := Fin n × X × X) (κ := Fin n → X)
    (A := fun q x => if x q.1 = q.2.1 ∧ x (q.1 + 1) = q.2.2 then 1 else 0)
    (b := fun q => P q.1 (q.1 + 1) q.2.1 q.2.2) (fun q x => by split_ifs <;> norm_num)
    (fun q => hP0 _ _ _) (fun x => ⟨(0, x 0, x (0 + 1)), by simp⟩)
  have hμ : FitsUnder P μ := ⟨h1, fun i a b => by
    have := h3 (i, a, b)
    simpa [tableOf] using this⟩
  -- weights above one are not needed
  let y' : Fin n → X → X → ℚ := fun i a b => min (y (i, a, b)) 1
  have hy' : IsCover y' := by
    refine ⟨fun i a b => le_min (h2 _) zero_le_one, fun i a b => min_le_right _ _, fun x => ?_⟩
    by_cases h : ∃ i, 1 ≤ y (i, x i, x (i + 1))
    · obtain ⟨i, hi⟩ := h
      have h6 : y' i (x i) (x (i + 1)) = 1 := min_eq_right hi
      rw [← h6]
      exact Finset.single_le_sum (f := fun i => y' i (x i) (x (i + 1)))
        (fun i _ => le_min (h2 _) zero_le_one) (mem_univ i)
    · push Not at h
      have h6 := h4 x
      rw [Fintype.sum_prod_type] at h6
      refine h6.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      have h7 : y' i (x i) (x (i + 1)) = y (i, x i, x (i + 1)) := min_eq_left (h i).le
      rw [h7, Finset.sum_eq_single (x i, x (i + 1))]
      · simp
      · rintro ⟨a, b⟩ _ hab
        rw [ite_eq_right, mul_zero]
        rintro ⟨g1, g2⟩; exact hab (Prod.ext g1.symm g2.symm)
      · simp
  have hcost : coverCost P y' ≤ ∑ x, μ x := by
    rw [h5, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (min_le_left _ _) (hP0 i a b)
  have weak : ∀ ν z, FitsUnder P ν → IsCover z → ∑ x, ν x ≤ coverCost P z := fun ν z hν hz => by
    calc ∑ x, ν x ≤ ∑ x, ν x * ∑ i, z i (x i) (x (i + 1)) :=
          Finset.sum_le_sum fun x _ => le_mul_of_one_le_right (hν.nonneg x) (hz.hits x)
      _ = coverCost (tableOf ν) z := sum_cover ν z
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (hν.below i a b) (hz.nonneg i a b)
  have heq : coverCost P y' = ∑ x, μ x := le_antisymm hcost (weak μ y' hμ hy')
  refine ⟨∑ x, μ x, ⟨⟨μ, hμ, rfl⟩, ?_⟩, ⟨⟨y', hy', heq⟩, ?_⟩, ?_⟩
  · rintro _ ⟨ν, hν, rfl⟩; exact (weak ν y' hν hy').trans_eq heq
  · rintro _ ⟨z, hz, rfl⟩; exact weak μ z hμ hz
  · obtain ⟨ν, hν, hle⟩ := account_of_fitsUnder hn hP hC hμ
    exact isDistance_of hν hle fun κ hκ => by rw [← heq]; exact cover_lower_bound hn hP hy' hκ

/-- One weight vector and one cover of equal value fix the distance: a certificate that can be
checked by adding. -/
theorem cycle_distance_of_certificate (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P) {μ : (Fin n → X) → ℚ} {y : Fin n → X → X → ℚ}
    (hμ : FitsUnder P μ) (hy : IsCover y) (h : coverCost P y ≤ ∑ x, μ x) :
    IsDistance (SimpleGraph.cycleGraph n) P ((1 - ∑ x, μ x) / n) := by
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨ν, hν, hle⟩ := account_of_fitsUnder hn hP hC hμ
  refine isDistance_of hν hle fun κ hκ => le_trans ?_ (cover_lower_bound hn hP hy hκ)
  exact div_le_div_of_nonneg_right (by linarith) hn0.le

end Formula

/-! ## 3. Zero-one covers are not enough -/

section HalfCover

/-- Four variables with three values. The first three steps always change the value, uniformly; the
last step adds one. -/
def stepWeight (i : Fin 4) (a b : Fin 3) : ℚ :=
  if i = 3 then (if b = a + 1 then 1 / 3 else 0) else if a ≠ b then 1 / 6 else 0

/-- The table with these steps, read in both directions. -/
def stepTable : Table (Fin 4) (Fin 3) := fun i j a b =>
  if j = i + 1 then stepWeight i a b else if i = j + 1 then stepWeight j b a else 0

instance : DecidableRel (SimpleGraph.cycleGraph 4).Adj := fun _ _ =>
  decidable_of_iff _ SimpleGraph.cycleGraph_adj'.symm

theorem isTable_stepTable : IsTable (SimpleGraph.cycleGraph 4) stepTable :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem consistent_stepTable : Consistent (SimpleGraph.cycleGraph 4) stepTable := by
  have h : ∀ i j, (SimpleGraph.cycleGraph 4).Adj i j → ∀ a, ∑ b, stepTable i j a b = 1 / 3 := by
    decide +kernel
  exact fun i j k hj hk a => by rw [h i j hj, h i k hk]

/-- One twelfth on each of the nine assignments that the table allows. -/
def stepWeights : (Fin 4 → Fin 3) → ℚ := fun x =>
  if x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 3 ∧ x 0 = x 3 + 1 then 1 / 12 else 0

/-- One half on each step down by one, and one on each pair that never occurs. -/
def stepCover (i : Fin 4) (a b : Fin 3) : ℚ :=
  if i = 3 then (if b = a + 1 then 0 else 1)
  else if b = a then 1 else if b = a + 2 then 1 / 2 else 0

theorem fits_stepWeights : FitsUnder stepTable stepWeights :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem isCover_stepCover : IsCover stepCover :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **This table is at distance exactly `1/16`.** -/
theorem stepTable_distance : IsDistance (SimpleGraph.cycleGraph 4) stepTable (1 / 16) := by
  have h1 : ∑ x, stepWeights x = 3 / 4 := by decide +kernel
  have h2 : coverCost stepTable stepCover = 3 / 4 := by decide +kernel
  have h := cycle_distance_of_certificate (by norm_num) isTable_stepTable consistent_stepTable
    fits_stepWeights isCover_stepCover (by rw [h1, h2])
  rw [h1] at h
  norm_num at h ⊢
  exact h

/-- **Yes-or-no covers are not enough.** A cover with all weights zero or one costs at least `5/6`
here, so it shows a distance of at most `1/24`. -/
theorem stepTable_whole_cover {y : Fin 4 → Fin 3 → Fin 3 → ℚ} (hy : IsCover y)
    (h01 : ∀ i a b, y i a b = 0 ∨ y i a b = 1) : 5 / 6 ≤ coverCost stepTable y := by
  have hz : ∀ i a b, ∃ k : ℕ, y i a b = k := fun i a b =>
    (h01 i a b).elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
  choose z hz using hz
  have hit : ∀ x : Fin 4 → Fin 3, 1 ≤ z 0 (x 0) (x 1) + z 1 (x 1) (x 2) + z 2 (x 2) (x 3)
      + z 3 (x 3) (x 0) := fun x => by
    have h := hy.hits x
    simp only [hz, Fin.sum_univ_four] at h
    exact_mod_cast h
  have h1 := hit ![0, 1, 0, 2]; have h2 := hit ![0, 2, 0, 2]; have h3 := hit ![0, 2, 1, 2]
  have h4 := hit ![1, 0, 1, 0]; have h5 := hit ![1, 0, 2, 0]; have h6 := hit ![1, 2, 1, 0]
  have h7 := hit ![2, 0, 2, 1]; have h8 := hit ![2, 1, 0, 1]; have h9 := hit ![2, 1, 2, 1]
  simp only [Matrix.cons_val] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hc : coverCost stepTable y = ((z 0 0 1 + z 0 0 2 + z 0 1 0 + z 0 1 2 + z 0 2 0 + z 0 2 1
      + z 1 0 1 + z 1 0 2 + z 1 1 0 + z 1 1 2 + z 1 2 0 + z 1 2 1
      + z 2 0 1 + z 2 0 2 + z 2 1 0 + z 2 1 2 + z 2 2 0 + z 2 2 1
      + 2 * (z 3 0 1 + z 3 1 2 + z 3 2 0) : ℕ) : ℚ) / 6 := by
    have hs : ∀ i a b, stepTable i (i + 1) a b = stepWeight i a b := by decide +kernel
    simp only [coverCost, hs, hz, Fin.sum_univ_four, Fin.sum_univ_three]
    simp [stepWeight]
    ring
  have hK : 5 ≤ z 0 0 1 + z 0 0 2 + z 0 1 0 + z 0 1 2 + z 0 2 0 + z 0 2 1
      + z 1 0 1 + z 1 0 2 + z 1 1 0 + z 1 1 2 + z 1 2 0 + z 1 2 1
      + z 2 0 1 + z 2 0 2 + z 2 1 0 + z 2 1 2 + z 2 2 0 + z 2 2 1
      + 2 * (z 3 0 1 + z 3 1 2 + z 3 2 0) := by omega
  rw [hc, div_le_div_iff_of_pos_right (by norm_num)]
  exact_mod_cast hK

end HalfCover

end CommonAccount

#print axioms CommonAccount.solve_or_refute
#print axioms CommonAccount.packing_eq_cover
#print axioms CommonAccount.cover_lower_bound
#print axioms CommonAccount.account_of_fitsUnder
#print axioms CommonAccount.cycle_distance_formula
#print axioms CommonAccount.cycle_distance_of_certificate
#print axioms CommonAccount.stepTable_distance
#print axioms CommonAccount.stepTable_whole_cover
