import Mathlib

/-!
# Distance from a table to a common account (target 043)

A table gives a distribution on the values of each pair of neighbours in a finite graph. An account
is one distribution on all assignments. The distance is the largest total variation distance over
the edges to the table of the nearest account.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Finset

namespace CommonAccount

/-! ## 1. Tables, accounts, distance -/

/-- `P i j a b` is the probability that `i` has value `a` and `j` has value `b`. Only the values on
edges matter. -/
abbrev Table (V X : Type) := V → V → X → X → ℚ

section General

variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-- Each edge carries a probability distribution, and the two readings of an edge agree. -/
structure IsTable (G : SimpleGraph V) (P : Table V X) : Prop where
  nonneg : ∀ i j, G.Adj i j → ∀ a b, 0 ≤ P i j a b
  total : ∀ i j, G.Adj i j → ∑ a, ∑ b, P i j a b = 1
  symm : ∀ i j, G.Adj i j → ∀ a b, P j i b a = P i j a b

/-- Two edges that share a variable give it the same distribution. -/
def Consistent (G : SimpleGraph V) (P : Table V X) : Prop :=
  ∀ i j k, G.Adj i j → G.Adj i k → ∀ a, ∑ b, P i j a b = ∑ b, P i k a b

/-- A probability distribution on all assignments. -/
structure IsAccount (μ : (V → X) → ℚ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = 1

/-- The pairwise marginals of an account. -/
def tableOf (μ : (V → X) → ℚ) : Table V X :=
  fun i j a b => ∑ x, if x i = a ∧ x j = b then μ x else 0

/-- Total variation distance of two distributions on pairs. -/
def tv (p q : X → X → ℚ) : ℚ := (∑ a, ∑ b, |p a b - q a b|) / 2

open Classical in
/-- The largest total variation distance over the edges; `0` when there is no edge. -/
noncomputable def tableDist (G : SimpleGraph V) (P Q : Table V X) : ℚ :=
  (univ.filter fun e : V × V => G.Adj e.1 e.2).fold max 0
    fun e => tv (P e.1 e.2) (Q e.1 e.2)

/-- `d` is the least distance from `P` to the table of an account, and it is attained. -/
def IsDistance (G : SimpleGraph V) (P : Table V X) (d : ℚ) : Prop :=
  IsLeast {r | ∃ μ, IsAccount μ ∧ tableDist G P (tableOf μ) = r} d

omit [Fintype V] [DecidableEq V] [DecidableEq X] in
theorem tv_nonneg (p q : X → X → ℚ) : 0 ≤ tv p q := by
  unfold tv; positivity

omit [DecidableEq V] [DecidableEq X] in
theorem tableDist_le_iff {G : SimpleGraph V} {P Q : Table V X} {d : ℚ} :
    tableDist G P Q ≤ d ↔ 0 ≤ d ∧ ∀ i j, G.Adj i j → tv (P i j) (Q i j) ≤ d := by
  classical
  unfold tableDist
  rw [Finset.fold_max_le]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun i j hij => h (i, j) (by simpa using hij)⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun e he => h e.1 e.2 (by simpa using he)⟩

omit [DecidableEq V] [DecidableEq X] in
theorem tableDist_nonneg (G : SimpleGraph V) (P Q : Table V X) : 0 ≤ tableDist G P Q :=
  (tableDist_le_iff.1 le_rfl).1

omit [DecidableEq V] [DecidableEq X] in
theorem tv_le_tableDist {G : SimpleGraph V} (P Q : Table V X) {i j : V} (h : G.Adj i j) :
    tv (P i j) (Q i j) ≤ tableDist G P Q :=
  (tableDist_le_iff.1 le_rfl).2 i j h

/-- To compute the distance: one account within `d`, and no account closer than `d`. -/
theorem isDistance_of {G : SimpleGraph V} {P : Table V X} {d : ℚ} {μ : (V → X) → ℚ}
    (hμ : IsAccount μ) (hle : tableDist G P (tableOf μ) ≤ d)
    (hlow : ∀ ν, IsAccount ν → d ≤ tableDist G P (tableOf ν)) : IsDistance G P d := by
  refine ⟨⟨μ, hμ, le_antisymm hle (hlow μ hμ)⟩, ?_⟩
  rintro r ⟨ν, hν, rfl⟩
  exact hlow ν hν

theorem IsDistance.unique {G : SimpleGraph V} {P : Table V X} {d e : ℚ}
    (hd : IsDistance G P d) (he : IsDistance G P e) : d = e := IsLeast.unique hd he

theorem IsDistance.nonneg {G : SimpleGraph V} {P : Table V X} {d : ℚ}
    (hd : IsDistance G P d) : 0 ≤ d := by
  obtain ⟨⟨μ, _, rfl⟩, _⟩ := hd
  exact tableDist_nonneg _ _ _

theorem IsDistance.le {G : SimpleGraph V} {P : Table V X} {d : ℚ}
    (hd : IsDistance G P d) {μ : (V → X) → ℚ} (hμ : IsAccount μ) :
    d ≤ tableDist G P (tableOf μ) := hd.2 ⟨μ, hμ, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem tv_eq_zero_iff {p q : X → X → ℚ} : tv p q = 0 ↔ p = q := by
  unfold tv
  constructor
  · intro h
    have h' : ∑ a, ∑ b, |p a b - q a b| = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h'
    funext a b
    have h2 := h' a (mem_univ a)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)] at h2
    have := abs_eq_zero.1 (h2 b (mem_univ b))
    linarith
  · rintro rfl; simp

/-- Distance zero means that some account has exactly this table on the edges. -/
theorem isDistance_zero_iff {G : SimpleGraph V} {P : Table V X} :
    IsDistance G P 0 ↔ ∃ μ, IsAccount μ ∧ ∀ i j, G.Adj i j → P i j = tableOf μ i j := by
  constructor
  · rintro ⟨⟨μ, hμ, h⟩, _⟩
    refine ⟨μ, hμ, fun i j hij => tv_eq_zero_iff.1 (le_antisymm ?_ (tv_nonneg _ _))⟩
    exact (tv_le_tableDist P (tableOf μ) hij).trans h.le
  · rintro ⟨μ, hμ, h⟩
    refine isDistance_of hμ (tableDist_le_iff.2 ⟨le_rfl, fun i j hij => ?_⟩)
      (fun ν _ => tableDist_nonneg _ _ _)
    rw [h i j hij, tv_eq_zero_iff.2 rfl]

/-! ### The table of an account is a consistent table -/

theorem tableOf_nonneg {μ : (V → X) → ℚ} (hμ : ∀ x, 0 ≤ μ x) (i j : V) (a b : X) :
    0 ≤ tableOf μ i j a b :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hμ x; exact le_rfl]

theorem tableOf_symm (μ : (V → X) → ℚ) (i j : V) (a b : X) :
    tableOf μ j i b a = tableOf μ i j a b := by
  unfold tableOf
  exact Finset.sum_congr rfl fun x _ => by simp only [and_comm]

theorem tableOf_margin (μ : (V → X) → ℚ) (i j : V) (a : X) :
    ∑ b, tableOf μ i j a b = ∑ x, if x i = a then μ x else 0 := by
  unfold tableOf
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x i = a <;> simp [h]

theorem tableOf_total (μ : (V → X) → ℚ) (i j : V) :
    ∑ a, ∑ b, tableOf μ i j a b = ∑ x, μ x := by
  simp only [tableOf_margin]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by simp

theorem isTable_tableOf (G : SimpleGraph V) {μ : (V → X) → ℚ} (hμ : IsAccount μ) :
    IsTable G (tableOf μ) :=
  ⟨fun i j _ => tableOf_nonneg hμ.nonneg i j, fun i j _ => (tableOf_total μ i j).trans hμ.total,
    fun i j _ => tableOf_symm μ i j⟩

theorem consistent_tableOf (G : SimpleGraph V) (μ : (V → X) → ℚ) : Consistent G (tableOf μ) :=
  fun i j k _ _ a => (tableOf_margin μ i j a).trans (tableOf_margin μ i k a).symm

/-- Every event about one edge moves by at most the total variation distance. -/
theorem event_le_tv {p q : X → X → ℚ} (h : ∑ a, ∑ b, p a b = ∑ a, ∑ b, q a b)
    (R : X → X → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a, ∑ b, if R a b then p a b else 0) - (∑ a, ∑ b, if R a b then q a b else 0) ≤ tv p q := by
  have h1 : (∑ a, ∑ b, if R a b then p a b else 0) - (∑ a, ∑ b, if R a b then q a b else 0)
      = ∑ a, ∑ b, if R a b then p a b - q a b else 0 := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have h2 : ∑ a, ∑ b, (p a b - q a b) = 0 := by
    simp only [Finset.sum_sub_distrib]; linarith
  have h3 : ∑ a, ∑ b, (2 * (if R a b then p a b - q a b else 0) - (p a b - q a b))
      ≤ ∑ a, ∑ b, |p a b - q a b| := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    split_ifs
    · linarith [le_abs_self (p a b - q a b)]
    · linarith [neg_abs_le (p a b - q a b)]
  rw [h1]
  unfold tv
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2 h3 ⊢
  linarith

/-- A family of demands on pairs that no assignment meets in full. Its total probability under a
table bounds the distance from below. This holds for any finite set of values. -/
theorem unmeetable_lower_bound {G : SimpleGraph V} {P : Table V X} (hP : IsTable G P)
    {ι : Type} [Fintype ι] (e : ι → V × V) (he : ∀ k, G.Adj (e k).1 (e k).2)
    (R : ι → X → X → Prop) [∀ k a b, Decidable (R k a b)]
    (hR : ∀ x : V → X, ∃ k, ¬ R k (x (e k).1) (x (e k).2))
    {μ : (V → X) → ℚ} (hμ : IsAccount μ) :
    (∑ k, ∑ a, ∑ b, if R k a b then P (e k).1 (e k).2 a b else 0) - (Fintype.card ι - 1)
      ≤ Fintype.card ι * tableDist G P (tableOf μ) := by
  have h1 : ∀ k, (∑ a, ∑ b, if R k a b then P (e k).1 (e k).2 a b else 0)
      - (∑ a, ∑ b, if R k a b then tableOf μ (e k).1 (e k).2 a b else 0)
      ≤ tableDist G P (tableOf μ) := fun k =>
    (event_le_tv (by rw [hP.total _ _ (he k), tableOf_total, hμ.total]) (R k)).trans
      (tv_le_tableDist P (tableOf μ) (he k))
  have h2 : ∀ k, (∑ a, ∑ b, if R k a b then tableOf μ (e k).1 (e k).2 a b else 0)
      = ∑ x, if R k (x (e k).1) (x (e k).2) then μ x else 0 := by
    intro k
    unfold tableOf
    calc _ = ∑ a, ∑ b, ∑ x, (if R k a b then (if x (e k).1 = a ∧ x (e k).2 = b then μ x else 0)
              else 0) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> simp
      _ = ∑ x, ∑ a, ∑ b, (if R k a b then (if x (e k).1 = a ∧ x (e k).2 = b then μ x else 0)
              else 0) := by
            rw [Finset.sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
            conv_lhs => enter [2, a]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
      _ = _ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single (x (e k).1) (fun a _ ha => ?_) (by simp)]
            · rw [Finset.sum_eq_single (x (e k).2) (fun b _ hb => ?_) (by simp)]
              · simp
              · simp [hb.symm]
            · refine Finset.sum_eq_zero fun b _ => ?_
              simp [ha.symm]
  have h3 : ∑ k, (∑ x, if R k (x (e k).1) (x (e k).2) then μ x else 0)
      ≤ (Fintype.card ι - 1 : ℚ) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ x, (Fintype.card ι - 1 : ℚ) * μ x := by
          refine Finset.sum_le_sum fun x _ => ?_
          obtain ⟨k, hk⟩ := hR x
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hμ.nonneg x)
          have : (univ.filter fun k => R k (x (e k).1) (x (e k).2)).card < Fintype.card ι := by
            rw [← Finset.card_univ]
            exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => by
              simpa [hk] using h (mem_univ k)⟩
          have h4 : ((univ.filter fun k => R k (x (e k).1) (x (e k).2)).card : ℚ) + 1
              ≤ Fintype.card ι := by exact_mod_cast this
          linarith
      _ = _ := by rw [← Finset.mul_sum, hμ.total, mul_one]
  have h4 := Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset ι)) => h1 k
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h2] at h4
  linarith

end General

open Finset


/-! ## 2. Redrawing one variable of an account -/

section Resample

variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-- Forget the value of `v` and draw it again with the probabilities `K x`. -/
def resample (μ : (V → X) → ℚ) (v : V) (K : (V → X) → X → ℚ) : (V → X) → ℚ :=
  fun x => (∑ c, μ (Function.update x v c)) * K x (x v)

theorem sum_resample (μ : (V → X) → ℚ) (v : V) (K : (V → X) → X → ℚ)
    (hK : ∀ x c d, K (Function.update x v c) d = K x d) (φ : (V → X) → ℚ) :
    ∑ x, φ x * resample μ v K x = ∑ x, μ x * ∑ c, φ (Function.update x v c) * K x c := by
  have h1 : ∑ x, φ x * resample μ v K x
      = ∑ q : (V → X) × X, φ q.1 * (μ (Function.update q.1 v q.2) * K q.1 (q.1 v)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold resample
    rw [Finset.sum_mul, Finset.mul_sum]
  have h2 : ∑ x, μ x * ∑ c, φ (Function.update x v c) * K x c
      = ∑ q : (V → X) × X, μ q.1 * (φ (Function.update q.1 v q.2) * K q.1 q.2) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  rw [h1, h2]
  let e : (V → X) × X → (V → X) × X := fun q => (Function.update q.1 v q.2, q.1 v)
  have he : Function.Involutive e := by
    rintro ⟨x, c⟩
    simp [e]
  refine Fintype.sum_equiv he.toPerm _ _ fun q => ?_
  simp only [Function.Involutive.coe_toPerm, e, hK, Function.update_idem, Function.update_eq_self]
  ring

theorem tableOf_resample (μ : (V → X) → ℚ) (v : V) (K : (V → X) → X → ℚ)
    (hK : ∀ x c d, K (Function.update x v c) d = K x d) (i j : V) (a b : X) :
    tableOf (resample μ v K) i j a b
      = ∑ x, μ x * ∑ c, if Function.update x v c i = a ∧ Function.update x v c j = b
          then K x c else 0 := by
  have h := sum_resample μ v K hK fun x => if x i = a ∧ x j = b then 1 else 0
  simp only [ite_mul, one_mul, zero_mul] at h
  exact h

theorem isAccount_resample {μ : (V → X) → ℚ} (hμ : IsAccount μ) (v : V)
    (K : (V → X) → X → ℚ) (hK : ∀ x c d, K (Function.update x v c) d = K x d)
    (h0 : ∀ x c, 0 ≤ K x c) (h1 : ∀ x, μ x ≠ 0 → ∑ c, K x c = 1) :
    IsAccount (resample μ v K) := by
  refine ⟨fun x => mul_nonneg (Finset.sum_nonneg fun c _ => hμ.nonneg _) (h0 _ _), ?_⟩
  have h := sum_resample μ v K hK fun _ => 1
  simp only [one_mul] at h
  rw [h, ← hμ.total]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : μ x = 0
  · simp [hx]
  · rw [h1 x hx, mul_one]

theorem tableOf_resample_keep {μ : (V → X) → ℚ} (v : V)
    (K : (V → X) → X → ℚ) (hK : ∀ x c d, K (Function.update x v c) d = K x d)
    (h1 : ∀ x, μ x ≠ 0 → ∑ c, K x c = 1) {i j : V} (hi : i ≠ v) (hj : j ≠ v) :
    tableOf (resample μ v K) i j = tableOf μ i j := by
  funext a b
  rw [tableOf_resample μ v K hK]
  unfold tableOf
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Function.update_of_ne hi, Function.update_of_ne hj]
  by_cases hx : μ x = 0
  · simp [hx]
  · split_ifs
    · rw [h1 x hx, mul_one]
    · simp

theorem tableOf_resample_new {μ : (V → X) → ℚ} (v : V)
    (K : (V → X) → X → ℚ) (hK : ∀ x c d, K (Function.update x v c) d = K x d)
    {i : V} (hi : i ≠ v) (a c : X) :
    tableOf (resample μ v K) i v a c = ∑ x, if x i = a then μ x * K x c else 0 := by
  rw [tableOf_resample μ v K hK]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Function.update_of_ne hi, Function.update_self]
  by_cases h : x i = a <;> simp [h]

/-- The weight of an assignment is at most the weight of what it shows on a pair. -/
theorem le_tableOf {μ : (V → X) → ℚ} (hμ : ∀ x, 0 ≤ μ x) (x : V → X) (i j : V) :
    μ x ≤ tableOf μ i j (x i) (x j) := by
  unfold tableOf
  have := Finset.single_le_sum (f := fun y => if y i = x i ∧ y j = x j then μ y else 0)
    (fun y _ => by split_ifs <;> [exact hμ y; exact le_rfl]) (mem_univ x)
  simpa using this

/-- Draw `v` again from a joint table `T` of `i`, `j` and `v`. -/
theorem resample_triple {μ : (V → X) → ℚ} (hμ : IsAccount μ) {i j v : V} (hi : i ≠ v)
    (hj : j ≠ v) (T : X → X → X → ℚ) (hT : ∀ a b c, 0 ≤ T a b c)
    (hR : ∀ a b, tableOf μ i j a b = ∑ c, T a b c) :
    let K : (V → X) → X → ℚ := fun x c => T (x i) (x j) c / ∑ c, T (x i) (x j) c
    IsAccount (resample μ v K) ∧
    (∀ k l, k ≠ v → l ≠ v → tableOf (resample μ v K) k l = tableOf μ k l) ∧
    (∀ a c, tableOf (resample μ v K) i v a c = ∑ b, T a b c) ∧
    (∀ b c, tableOf (resample μ v K) j v b c = ∑ a, T a b c) := by
  intro K
  have hK : ∀ x c d, K (Function.update x v c) d = K x d := by
    intro x c d; simp [K, Function.update_of_ne hi, Function.update_of_ne hj]
  have h0 : ∀ x c, 0 ≤ K x c := fun x c => div_nonneg (hT _ _ _) (Finset.sum_nonneg fun c _ => hT _ _ _)
  have h1 : ∀ x, μ x ≠ 0 → ∑ c, K x c = 1 := by
    intro x hx
    have hpos : 0 < ∑ c, T (x i) (x j) c := by
      rw [← hR]
      exact lt_of_lt_of_le (lt_of_le_of_ne (hμ.nonneg x) (Ne.symm hx)) (le_tableOf hμ.nonneg x i j)
    simp only [K]
    rw [← Finset.sum_div, div_self hpos.ne']
  have hcancel : ∀ a b c, (∑ c, T a b c) * (T a b c / ∑ c, T a b c) = T a b c := by
    intro a b c
    by_cases hz : ∑ c, T a b c = 0
    · have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hT a b c).1 hz c (mem_univ c)
      rw [this]; simp
    · field_simp
  refine ⟨isAccount_resample hμ v K hK h0 h1,
    fun k l hk hl => tableOf_resample_keep v K hK h1 hk hl, fun a c => ?_, fun b c => ?_⟩
  · rw [tableOf_resample_new v K hK hi]
    calc _ = ∑ x, ∑ b, (if x i = a ∧ x j = b then μ x else 0) * (T a b c / ∑ c, T a b c) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : x i = a
          · subst h; simp [K, ite_mul]
          · simp [h]
      _ = ∑ b, tableOf μ i j a b * (T a b c / ∑ c, T a b c) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by rw [tableOf, Finset.sum_mul]
      _ = _ := Finset.sum_congr rfl fun b _ => by rw [hR, hcancel]
  · rw [tableOf_resample_new v K hK hj]
    calc _ = ∑ x, ∑ a, (if x i = a ∧ x j = b then μ x else 0) * (T a b c / ∑ c, T a b c) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : x j = b
          · subst h; simp [K, ite_mul]
          · simp [h]
      _ = ∑ a, tableOf μ i j a b * (T a b c / ∑ c, T a b c) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by rw [tableOf, Finset.sum_mul]
      _ = _ := Finset.sum_congr rfl fun a _ => by rw [hR, hcancel]

end Resample

/-! ## 3. Two values: pairs and triples

`true` stands for the value `1` and `false` for `-1`. A pair is given by the probabilities `m`,
`m'` of `true` and the probability `p` that the two values differ. -/

section Two

/-- The table of a pair. -/
def pairTable (m m' p : ℚ) : Bool → Bool → ℚ
  | true, true => (m + m' - p) / 2
  | true, false => (p + m - m') / 2
  | false, true => (p - m + m') / 2
  | false, false => 1 - (m + m' + p) / 2

/-- The one free number of a joint table of three two-valued variables. -/
def apexWeight (a b c p q r : ℚ) : ℚ :=
  max (max 0 ((a + b - p) / 2 + (a + c - q) / 2 - a))
    (max ((a + b - p) / 2 + (b + c - r) / 2 - b) ((a + c - q) / 2 + (b + c - r) / 2 - c))

/-- A joint table with three given pairs: `p` for the first two, `q` for the first and the third,
`r` for the last two. -/
def tripleTable (a b c p q r : ℚ) : Bool → Bool → Bool → ℚ := fun x y z =>
  let t := apexWeight a b c p q r
  match x, y, z with
  | true, true, true => t
  | true, true, false => (a + b - p) / 2 - t
  | true, false, true => (a + c - q) / 2 - t
  | false, true, true => (b + c - r) / 2 - t
  | true, false, false => a - (a + b - p) / 2 - (a + c - q) / 2 + t
  | false, true, false => b - (a + b - p) / 2 - (b + c - r) / 2 + t
  | false, false, true => c - (a + c - q) / 2 - (b + c - r) / 2 + t
  | false, false, false =>
    1 - a - b - c + (a + b - p) / 2 + (a + c - q) / 2 + (b + c - r) / 2 - t

/-- Three pairs fit together when the four triangle conditions hold. -/
structure Fits (a b c p q r : ℚ) : Prop where
  p1 : |a - b| ≤ p
  p2 : p ≤ 1 - |a + b - 1|
  q1 : |a - c| ≤ q
  q2 : q ≤ 1 - |a + c - 1|
  r1 : |b - c| ≤ r
  r2 : r ≤ 1 - |b + c - 1|
  tp : p ≤ q + r
  tq : q ≤ p + r
  tr : r ≤ p + q
  tt : p + q + r ≤ 2

theorem tripleTable_nonneg {a b c p q r : ℚ} (h : Fits a b c p q r) (x y z : Bool) :
    0 ≤ tripleTable a b c p q r x y z := by
  obtain ⟨p1, p2, q1, q2, r1, r2, tp, tq, tr, tt⟩ := h
  have p2' : |a + b - 1| ≤ 1 - p := by linarith
  have q2' : |a + c - 1| ≤ 1 - q := by linarith
  have r2' : |b + c - 1| ≤ 1 - r := by linarith
  rw [abs_le] at p1 q1 r1 p2' q2' r2'
  have t1 : (0:ℚ) ≤ apexWeight a b c p q r := le_max_of_le_left (le_max_left _ _)
  have t2 : (a + b - p) / 2 + (a + c - q) / 2 - a ≤ apexWeight a b c p q r :=
    le_max_of_le_left (le_max_right _ _)
  have t3 : (a + b - p) / 2 + (b + c - r) / 2 - b ≤ apexWeight a b c p q r :=
    le_max_of_le_right (le_max_left _ _)
  have t4 : (a + c - q) / 2 + (b + c - r) / 2 - c ≤ apexWeight a b c p q r :=
    le_max_of_le_right (le_max_right _ _)
  have up : ∀ u : ℚ, 0 ≤ u → (a + b - p) / 2 + (a + c - q) / 2 - a ≤ u →
      (a + b - p) / 2 + (b + c - r) / 2 - b ≤ u → (a + c - q) / 2 + (b + c - r) / 2 - c ≤ u →
      apexWeight a b c p q r ≤ u := fun u h1 h2 h3 h4 => max_le (max_le h1 h2) (max_le h3 h4)
  have u1 := up ((a + b - p) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  have u2 := up ((a + c - q) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  have u3 := up ((b + c - r) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  have u4 := up (1 - a - b - c + (a + b - p) / 2 + (a + c - q) / 2 + (b + c - r) / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  cases x <;> cases y <;> cases z <;> simp only [tripleTable] <;> linarith

theorem tripleTable_fst (a b c p q r : ℚ) (x y : Bool) :
    ∑ z, tripleTable a b c p q r x y z = pairTable a b p x y := by
  cases x <;> cases y <;> simp only [Fintype.sum_bool, tripleTable, pairTable] <;> ring

theorem tripleTable_snd (a b c p q r : ℚ) (x z : Bool) :
    ∑ y, tripleTable a b c p q r x y z = pairTable a c q x z := by
  cases x <;> cases z <;> simp only [Fintype.sum_bool, tripleTable, pairTable] <;> ring

theorem tripleTable_thd (a b c p q r : ℚ) (y z : Bool) :
    ∑ x, tripleTable a b c p q r x y z = pairTable b c r y z := by
  cases y <;> cases z <;> simp only [Fintype.sum_bool, tripleTable, pairTable] <;> ring

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Draw `v` again so that it has the pairs `q` with `i` and `r` with `j`. -/
def attach (μ : (V → Bool) → ℚ) (i j v : V) (a b c p q r : ℚ) : (V → Bool) → ℚ :=
  resample μ v fun x z => tripleTable a b c p q r (x i) (x j) z /
    ∑ z, tripleTable a b c p q r (x i) (x j) z

theorem attach_spec {μ : (V → Bool) → ℚ} (hμ : IsAccount μ) {i j v : V} (hi : i ≠ v)
    (hj : j ≠ v) {a b c p q r : ℚ} (h : Fits a b c p q r)
    (hij : tableOf μ i j = pairTable a b p) :
    IsAccount (attach μ i j v a b c p q r) ∧
    (∀ k l, k ≠ v → l ≠ v → tableOf (attach μ i j v a b c p q r) k l = tableOf μ k l) ∧
    tableOf (attach μ i j v a b c p q r) i v = pairTable a c q ∧
    tableOf (attach μ i j v a b c p q r) j v = pairTable b c r := by
  obtain ⟨h1, h2, h3, h4⟩ := resample_triple hμ hi hj (tripleTable a b c p q r)
    (tripleTable_nonneg h) (fun x y => by rw [hij, tripleTable_fst])
  exact ⟨h1, h2, by funext x z; rw [← tripleTable_snd a b c p q r]; exact h3 x z,
    by funext y z; rw [← tripleTable_thd a b c p q r]; exact h4 y z⟩

/-- Draw `v` again on its own. -/
def attachAlone (μ : (V → Bool) → ℚ) (v : V) (c : ℚ) : (V → Bool) → ℚ :=
  resample μ v fun _ z => if z then c else 1 - c

/-- What a variable shows about itself. -/
theorem tableOf_self {μ : (V → Bool) → ℚ} (hμ : IsAccount μ) {v : V} {c : ℚ}
    (h : ∑ x, (if x v = true then μ x else 0) = c) : tableOf μ v v = pairTable c c 0 := by
  have h2 : ∑ x, (if x v = false then μ x else 0) = 1 - c := by
    rw [← h, ← hμ.total, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by cases x v <;> simp
  funext a b
  unfold tableOf
  cases a <;> cases b <;> simp only [pairTable]
  · simp only [and_self, h2]; ring
  · rw [Finset.sum_eq_zero fun x _ => by cases x v <;> simp]; ring
  · rw [Finset.sum_eq_zero fun x _ => by cases x v <;> simp]; ring
  · simp only [and_self, h]; ring

theorem tableOf_self_of_pair {μ : (V → Bool) → ℚ} (hμ : IsAccount μ) {i v : V} {a c p : ℚ}
    (h : tableOf μ i v = pairTable a c p) : tableOf μ v v = pairTable c c 0 := by
  refine tableOf_self hμ ?_
  rw [← tableOf_margin μ v i true]
  simp only [Fintype.sum_bool, tableOf_symm μ i v, h, pairTable]
  ring

theorem attachAlone_spec {μ : (V → Bool) → ℚ} (hμ : IsAccount μ) (v : V) {c : ℚ} (h0 : 0 ≤ c)
    (h1 : c ≤ 1) :
    IsAccount (attachAlone μ v c) ∧
    (∀ k l, k ≠ v → l ≠ v → tableOf (attachAlone μ v c) k l = tableOf μ k l) ∧
    tableOf (attachAlone μ v c) v v = pairTable c c 0 := by
  have hs : ∀ x : V → Bool, μ x ≠ 0 → ∑ z : Bool, (if z = true then c else 1 - c) = 1 := by
    intro x _; simp
  have hA := isAccount_resample hμ v (fun _ z => if z = true then c else 1 - c) (fun _ _ _ => rfl)
    (fun _ z => by split_ifs <;> linarith) hs
  refine ⟨hA, fun k l hk hl => tableOf_resample_keep v _ (fun _ _ _ => rfl) hs hk hl, ?_⟩
  refine tableOf_self hA ?_
  have := sum_resample μ v (fun _ z => if z = true then c else 1 - c) (fun _ _ _ => rfl)
    fun x => if x v = true then 1 else 0
  simp only [ite_mul, one_mul, zero_mul, Function.update_self] at this
  rw [this]
  simp [← Finset.sum_mul, hμ.total]

end Two

open Finset


/-! ## 4. Signs, correlations and the cycle formula -/

/-- The value in `{-1, 1}` that a Boolean stands for. -/
def spin (b : Bool) : ℚ := if b then 1 else -1

/-- The expected product of the two values. -/
def corr (p : Bool → Bool → ℚ) : ℚ := p true true + p false false - p true false - p false true

/-- The probability that the pair violates the sign `e`: `true` asks for equal values, `false` for
opposite ones. -/
def miss (p : Bool → Bool → ℚ) (e : Bool) : ℚ :=
  if e then p true false + p false true else p true true + p false false

theorem miss_eq {p : Bool → Bool → ℚ} (h : ∑ a, ∑ b, p a b = 1) (e : Bool) :
    miss p e = (1 - spin e * corr p) / 2 := by
  simp only [Fintype.sum_bool] at h
  cases e <;> simp [miss, spin, corr] <;> linarith

theorem miss_add {p : Bool → Bool → ℚ} (h : ∑ a, ∑ b, p a b = 1) :
    miss p true + miss p false = 1 := by
  simp only [Fintype.sum_bool] at h
  simp [miss]; linarith

theorem miss_nonneg {p : Bool → Bool → ℚ} (h : ∀ a b, 0 ≤ p a b) (e : Bool) : 0 ≤ miss p e := by
  have h1 := h true true; have h2 := h true false; have h3 := h false true
  have h4 := h false false
  cases e <;> simp [miss] <;> linarith

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num [spin]

theorem spin_beq (a b : Bool) : spin (a == b) = spin a * spin b := by
  cases a <;> cases b <;> norm_num [spin]

theorem spin_not (a : Bool) : spin (!a) = -spin a := by cases a <;> norm_num [spin]

theorem spin_cases (a : Bool) : spin a = 1 ∨ spin a = -1 := by cases a <;> norm_num [spin]

theorem abs_corr_le {p : Bool → Bool → ℚ} (h0 : ∀ a b, 0 ≤ p a b) (h : ∑ a, ∑ b, p a b = 1) :
    |corr p| ≤ 1 := by
  simp only [Fintype.sum_bool] at h
  have h1 := h0 true true; have h2 := h0 true false; have h3 := h0 false true
  have h4 := h0 false false
  rw [abs_le]; unfold corr; constructor <;> linarith

section Cycle

variable {n : ℕ} [NeZero n]

open SimpleGraph in
theorem adj_next (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).Adj i (i + 1) := by
  rw [cycleGraph_adj']
  right
  rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]

open SimpleGraph in
theorem eq_next_of_adj (hn : 3 ≤ n) {i j : Fin n} (h : (cycleGraph n).Adj i j) :
    j = i + 1 ∨ i = j + 1 := by
  have h1 : ((1 : Fin n)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [cycleGraph_adj'] at h
  rcases h with h | h
  · right
    have : i - j = 1 := Fin.ext (h.trans h1.symm)
    rw [← this]; abel
  · left
    have : j - i = 1 := Fin.ext (h.trans h1.symm)
    rw [← this]; abel

/-- A sign on each edge with product `-1`. No assignment has these signs. -/
def OddSigns (s : Fin n → Bool) : Prop := ∏ i, spin (s i) = -1

/-- How far the correlations exceed the cycle condition of `s`, per edge. -/
def excess (P : Table (Fin n) Bool) (s : Fin n → Bool) : ℚ :=
  (∑ i, spin (s i) * corr (P i (i + 1)) - (n - 2)) / (2 * n)

theorem excess_eq (hn : 3 ≤ n) {P : Table (Fin n) Bool} (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (s : Fin n → Bool) : excess P s = (1 - ∑ i, miss (P i (i + 1)) (s i)) / n := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have : ∑ i, miss (P i (i + 1)) (s i) = ∑ i, (1 - spin (s i) * corr (P i (i + 1))) / 2 :=
    Finset.sum_congr rfl fun i _ => miss_eq (hP.total _ _ (adj_next hn i)) _
  rw [this, ← Finset.sum_div, Finset.sum_sub_distrib]
  unfold excess
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp
  ring

theorem prod_spin_next (x : Fin n → Bool) : ∏ i, spin (x i == x (i + 1)) = 1 := by
  simp only [spin_beq, Finset.prod_mul_distrib]
  rw [show ∏ i, spin (x (i + 1)) = ∏ i, spin (x i) from
    Equiv.prod_comp (Equiv.addRight (1 : Fin n)) fun i => spin (x i), ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => spin_mul_self _

/-- No account is closer than the excess of an odd choice of signs. -/
theorem excess_le (hn : 3 ≤ n) {P : Table (Fin n) Bool}
    (hP : IsTable (SimpleGraph.cycleGraph n) P) {s : Fin n → Bool} (hs : OddSigns s)
    {μ : (Fin n → Bool) → ℚ} (hμ : IsAccount μ) :
    excess P s ≤ tableDist (SimpleGraph.cycleGraph n) P (tableOf μ) := by
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.2 (by omega)
  have h := unmeetable_lower_bound hP (fun i : Fin n => (i, i + 1)) (fun i => adj_next hn i)
    (fun i a b => (a == b) = s i) (fun x => by
      by_contra hx
      push Not at hx
      have h1 := prod_spin_next x
      rw [Finset.prod_congr rfl fun i _ => by rw [hx i]] at h1
      rw [hs] at h1
      norm_num at h1) hμ
  rw [excess_eq hn hP, div_le_iff₀ hn0]
  have h2 : ∀ i, (∑ a, ∑ b, if (a == b) = s i then P i (i + 1) a b else 0)
      = 1 - miss (P i (i + 1)) (s i) := by
    intro i
    have := hP.total _ _ (adj_next hn i)
    simp only [Fintype.sum_bool] at this ⊢
    cases s i <;> simp [miss] <;> linarith
  simp only [h2, Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  linarith

/-! ### The explicit nearest account when a cycle condition fails -/

/-- The product of the signs met on the way from `0` to `k`. -/
def turn (s : Fin n → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => turn s k == s (Fin.ofNat n k)

/-- The assignment that has the signs `s` on every edge but the one after `t`. -/
def oneBreak (s : Fin n → Bool) (t : Fin n) (e : Bool) : Fin n → Bool :=
  fun j => (e == turn s j.val) == decide (j.val ≤ t.val)

/-- Give each assignment with a single break the probability of its broken pair, plus `d / 2`. -/
def breakAccount (P : Table (Fin n) Bool) (s : Fin n → Bool) (d : ℚ) : (Fin n → Bool) → ℚ :=
  fun x => ∑ t, ∑ e, if x = oneBreak s t e then P t (t + 1) (x t) (x (t + 1)) + d / 2 else 0

theorem spin_turn (s : Fin n → Bool) : spin (turn s n) = ∏ i, spin (s i) := by
  have h : ∀ k, spin (turn s k) = ∏ i ∈ range k, spin (s (Fin.ofNat n i)) := by
    intro k
    induction k with
    | zero => simp [turn, spin]
    | succ k ih => rw [turn, spin_beq, ih, Finset.prod_range_succ]
  rw [h, ← Fin.prod_univ_eq_prod_range fun i => spin (s (Fin.ofNat n i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  exact Fin.ext (Nat.mod_eq_of_lt i.2)

theorem turn_odd {s : Fin n → Bool} (hs : OddSigns s) : turn s n = false := by
  have h := spin_turn s
  rw [hs] at h
  cases hh : turn s n
  · rfl
  · rw [hh] at h; norm_num [spin] at h

theorem next_val (hn : 3 ≤ n) (i : Fin n) :
    (i.val + 1 < n ∧ (i + 1).val = i.val + 1) ∨ (i.val + 1 = n ∧ (i + 1).val = 0) := by
  have h1 : ((1 : Fin n)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have h2 : (i + 1).val = (i.val + 1) % n := by rw [Fin.val_add, h1]
  rcases Nat.lt_or_ge (i.val + 1) n with h | h
  · left; exact ⟨h, by rw [h2, Nat.mod_eq_of_lt h]⟩
  · right
    have : i.val + 1 = n := by have := i.2; omega
    exact ⟨this, by rw [h2, this, Nat.mod_self]⟩

theorem ofNat_val' (i : Fin n) : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.2)

/-- The break is on the edge after `t` and nowhere else. -/
theorem oneBreak_sign (hn : 3 ≤ n) {s : Fin n → Bool} (hs : OddSigns s) (t i : Fin n) (e : Bool) :
    (oneBreak s t e i == oneBreak s t e (i + 1)) = if i = t then !(s i) else s i := by
  have ht : turn s (i.val + 1) = (turn s i.val == s i) := by rw [turn, ofNat_val']
  unfold oneBreak
  rcases next_val hn i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, ht]
    by_cases hit : i = t
    · subst hit
      have : ¬ (i.val + 1 ≤ i.val) := by omega
      simp only [le_refl, decide_true, this, decide_false, ite_true]
      cases e <;> cases turn s i.val <;> cases s i <;> rfl
    · have hne : i.val ≠ t.val := fun h => hit (Fin.ext h)
      have : decide (i.val + 1 ≤ t.val) = decide (i.val ≤ t.val) := by
        rw [decide_eq_decide]; omega
      rw [this, ite_eq_right hit]
      cases e <;> cases turn s i.val <;> cases s i <;> cases decide (i.val ≤ t.val) <;> rfl
  · rw [h2]
    have h3 : (turn s i.val == s i) = false := by rw [← ht, h1, turn_odd hs]
    have h0 : turn s 0 = true := rfl
    rw [h0]
    have h4 : decide (0 ≤ t.val) = true := by simp
    rw [h4]
    by_cases hit : i = t
    · subst hit
      simp only [le_refl, decide_true, ite_true]
      revert h3
      cases e <;> cases turn s i.val <;> cases s i <;> decide
    · have h5 : decide (i.val ≤ t.val) = false := by
        rw [decide_eq_false_iff_not]
        have := t.2
        have hne : i.val ≠ t.val := fun h => hit (Fin.ext h)
        omega
      rw [h5, ite_eq_right hit]
      revert h3
      cases e <;> cases turn s i.val <;> cases s i <;> decide

theorem sum_breakAccount (P : Table (Fin n) Bool) (s : Fin n → Bool) (d : ℚ)
    (φ : (Fin n → Bool) → Prop) [DecidablePred φ] :
    ∑ x, (if φ x then breakAccount P s d x else 0) = ∑ t, ∑ e, if φ (oneBreak s t e) then
      P t (t + 1) (oneBreak s t e t) (oneBreak s t e (t + 1)) + d / 2 else 0 := by
  unfold breakAccount
  calc _ = ∑ x, ∑ t, ∑ e, (if x = oneBreak s t e then
            (if φ x then P t (t + 1) (x t) (x (t + 1)) + d / 2 else 0) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : φ x <;> simp [h]
    _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_ite_eq' univ (oneBreak s t e)]
          simp

/-- On the broken pairs the account adds `d / 2`. -/
theorem breakAccount_broken (hn : 3 ≤ n) (P : Table (Fin n) Bool) {s : Fin n → Bool}
    (hs : OddSigns s) (d : ℚ) (i : Fin n) (a b : Bool) (hab : (a == b) = !(s i)) :
    tableOf (breakAccount P s d) i (i + 1) a b = P i (i + 1) a b + d / 2 := by
  unfold tableOf
  rw [sum_breakAccount P s d fun x => x i = a ∧ x (i + 1) = b]
  rw [Finset.sum_eq_single i]
  · have h1 : ∀ e, (oneBreak s i e i = a ∧ oneBreak s i e (i + 1) = b) ↔ e = (a == turn s i.val) := by
      intro e
      have h := oneBreak_sign hn hs i i e
      rw [ite_eq_left rfl, ← hab] at h
      have h2 : oneBreak s i e i = (e == turn s i.val) := by simp [oneBreak]
      rw [h2] at h ⊢
      revert h
      generalize oneBreak s i e (i + 1) = z
      cases e <;> cases turn s i.val <;> cases a <;> cases b <;> cases z <;> decide
    have h3 : ∀ e, (if oneBreak s i e i = a ∧ oneBreak s i e (i + 1) = b then
        P i (i + 1) (oneBreak s i e i) (oneBreak s i e (i + 1)) + d / 2 else 0)
        = if e = (a == turn s i.val) then P i (i + 1) a b + d / 2 else 0 := by
      intro e
      by_cases h : oneBreak s i e i = a ∧ oneBreak s i e (i + 1) = b
      · rw [ite_eq_left h, ite_eq_left ((h1 e).1 h), h.1, h.2]
      · rw [ite_eq_right h, ite_eq_right fun h' => h ((h1 e).2 h')]
    rw [Finset.sum_congr rfl fun e _ => h3 e, Finset.sum_ite_eq' univ]
    simp
  · intro t _ hti
    refine Finset.sum_eq_zero fun e _ => ite_eq_right ?_
    rintro ⟨h1, h2⟩
    have h := oneBreak_sign hn hs t i e
    rw [h1, h2, hab, ite_eq_right (Ne.symm hti)] at h
    revert h; cases s i <;> decide
  · simp

theorem breakAccount_total (hn : 3 ≤ n) (P : Table (Fin n) Bool) {s : Fin n → Bool}
    (hs : OddSigns s) (d : ℚ) :
    ∑ x, breakAccount P s d x = ∑ i, miss (P i (i + 1)) (s i) + n * d := by
  have h := sum_breakAccount P s d fun _ => True
  simp only [ite_true] at h
  rw [h]
  have h2 : ∀ t : Fin n, ∑ e, (P t (t + 1) (oneBreak s t e t) (oneBreak s t e (t + 1)) + d / 2)
      = miss (P t (t + 1)) (s t) + d := by
    intro t
    have h3 : ∀ e, oneBreak s t e t = (e == turn s t.val) := fun e => by simp [oneBreak]
    have h4 : ∀ e, oneBreak s t e (t + 1) = ((e == turn s t.val) == !(s t)) := by
      intro e
      have h5 := oneBreak_sign hn hs t t e
      rw [ite_eq_left rfl, h3 e] at h5
      revert h5
      generalize oneBreak s t e (t + 1) = z
      cases e <;> cases turn s t.val <;> cases s t <;> cases z <;> decide
    simp only [h3, h4, Fintype.sum_bool]
    cases turn s t.val <;> cases s t <;> simp [miss] <;> ring
  rw [Finset.sum_congr rfl fun t _ => h2 t, Finset.sum_add_distrib]
  simp

theorem breakAccount_nonneg (hn : 3 ≤ n) {P : Table (Fin n) Bool}
    (hP : IsTable (SimpleGraph.cycleGraph n) P) (s : Fin n → Bool) {d : ℚ} (hd : 0 ≤ d)
    (x : Fin n → Bool) : 0 ≤ breakAccount P s d x := by
  refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun e _ => ?_
  split_ifs
  · have := hP.nonneg _ _ (adj_next hn t) (x t) (x (t + 1)); linarith
  · exact le_rfl

/-- The account keeps the distribution of every variable, so on the other pairs it subtracts
`d / 2`. -/
theorem breakAccount_kept (hn : 3 ≤ n) {P : Table (Fin n) Bool}
    (hP : IsTable (SimpleGraph.cycleGraph n) P) (hC : Consistent (SimpleGraph.cycleGraph n) P)
    {s : Fin n → Bool} (hs : OddSigns s) {d : ℚ}
    (hd : ∑ i, miss (P i (i + 1)) (s i) + n * d = 1) (i : Fin n) (a b : Bool)
    (hab : (a == b) = s i) :
    tableOf (breakAccount P s d) i (i + 1) a b = P i (i + 1) a b - d / 2 := by
  set μ := breakAccount P s d with hμ
  -- the difference of the two distributions of `i`
  let D : Fin n → Bool → ℚ := fun i a =>
    ∑ b, tableOf μ i (i + 1) a b - ∑ b, P i (i + 1) a b
  have hrow : ∀ i a, D i a = tableOf μ i (i + 1) a (a == s i) - P i (i + 1) a (a == s i) + d / 2 := by
    intro i a
    have h := breakAccount_broken hn P hs d i a (a == !(s i)) (by cases a <;> cases s i <;> rfl)
    simp only [D, Fintype.sum_bool]
    rw [← hμ] at h
    revert h
    cases a <;> cases s i <;> simp <;> intro h <;> linarith
  have hcol : ∀ i a, D (i + 1) (a == s i)
      = tableOf μ i (i + 1) a (a == s i) - P i (i + 1) a (a == s i) + d / 2 := by
    intro i a
    have h1 : ∀ c, ∑ b, P (i + 1) (i + 1 + 1) c b = ∑ b, P i (i + 1) b c := by
      intro c
      rw [hC (i + 1) (i + 1 + 1) i (adj_next hn _) (adj_next hn i).symm c]
      exact Finset.sum_congr rfl fun b _ => hP.symm _ _ (adj_next hn i) _ _
    have h2 : ∀ c, ∑ b, tableOf μ (i + 1) (i + 1 + 1) c b = ∑ b, tableOf μ i (i + 1) b c := by
      intro c
      rw [tableOf_margin, ← tableOf_margin μ (i + 1) i]
      exact Finset.sum_congr rfl fun b _ => tableOf_symm _ _ _ _ _
    have h := breakAccount_broken hn P hs d i (!a) (a == s i) (by cases a <;> cases s i <;> rfl)
    rw [← hμ] at h
    have e1 := h1 (a == s i)
    have e2 := h2 (a == s i)
    simp only [D, e1, e2]
    simp only [Fintype.sum_bool]
    revert h
    cases a <;> cases s i <;> simp <;> intro h <;> linarith
  have hstep : ∀ k a, D (Fin.ofNat n k) (a == turn s k) = D 0 a := by
    intro k
    induction k with
    | zero => intro a; simp [turn]
    | succ k ih =>
      intro a
      have h1 : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
        apply Fin.ext; simp [Fin.val_add]
      rw [h1, turn, ← ih a, hrow (Fin.ofNat n k), ← hcol]
      congr 1
      cases a <;> cases turn s k <;> cases s (Fin.ofNat n k) <;> rfl
  have hzero : ∀ a, D 0 a = 0 := by
    have h1 := hstep n true
    have h2 : Fin.ofNat n n = 0 := by apply Fin.ext; simp
    rw [turn_odd hs, h2] at h1
    have h3 : D 0 true + D 0 false = 0 := by
      have h4 := tableOf_total μ 0 (0 + 1)
      rw [hμ, breakAccount_total hn P hs, hd, ← hμ] at h4
      have h5 := hP.total _ _ (adj_next hn 0)
      simp only [D, Fintype.sum_bool] at h4 h5 ⊢
      linarith
    have h1' : D 0 false = D 0 true := h1
    intro a
    cases a <;> linarith
  have hall : D i a = 0 := by
    have h := hstep i.val (a == turn s i.val)
    rw [ofNat_val', hzero] at h
    rw [← h]; congr 1
    cases a <;> cases turn s i.val <;> rfl
  have hb : b = (a == s i) := by
    revert hab; cases a <;> cases b <;> cases s i <;> decide
  rw [hrow] at hall
  rw [hb]; linarith

/-- When the condition of `s` fails, `breakAccount` is an account at distance exactly the excess,
with the same distribution of every single variable. -/
theorem breakAccount_spec (hn : 3 ≤ n) {P : Table (Fin n) Bool}
    (hP : IsTable (SimpleGraph.cycleGraph n) P) (hC : Consistent (SimpleGraph.cycleGraph n) P)
    {s : Fin n → Bool} (hs : OddSigns s) (h0 : 0 ≤ excess P s) :
    IsAccount (breakAccount P s (excess P s)) ∧
      tableDist (SimpleGraph.cycleGraph n) P (tableOf (breakAccount P s (excess P s)))
        ≤ excess P s := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd : ∑ i, miss (P i (i + 1)) (s i) + n * excess P s = 1 := by
    rw [excess_eq hn hP]; field_simp; ring
  refine ⟨⟨breakAccount_nonneg hn hP s h0, by rw [breakAccount_total hn P hs, hd]⟩, ?_⟩
  have key : ∀ i, tv (P i (i + 1)) (tableOf (breakAccount P s (excess P s)) i (i + 1))
      = excess P s := by
    intro i
    have h1 : ∀ a b, |P i (i + 1) a b - tableOf (breakAccount P s (excess P s)) i (i + 1) a b|
        = excess P s / 2 := by
      intro a b
      by_cases h : (a == b) = s i
      · rw [breakAccount_kept hn hP hC hs hd i a b h, sub_sub_cancel, abs_of_nonneg (by linarith)]
      · rw [breakAccount_broken hn P hs _ i a b (by revert h; cases (a == b) <;> cases s i <;> decide),
          sub_add_cancel_left, abs_neg, abs_of_nonneg (by linarith)]
    unfold tv
    simp only [h1, Fintype.sum_bool]
    ring
  refine tableDist_le_iff.2 ⟨h0, fun i j hij => ?_⟩
  rcases eq_next_of_adj hn hij with h | h
  · subst h; exact (key i).le
  · subst h
    refine le_of_eq (Eq.trans ?_ (key j))
    unfold tv
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← hP.symm _ _ hij, tableOf_symm]

/-! ### The best odd signs -/

/-- An edge with the smallest absolute correlation. -/
def weakest (P : Table (Fin n) Bool) : Fin n :=
  ((List.finRange n).argmin fun i => |corr (P i (i + 1))|).getD 0

theorem weakest_le (P : Table (Fin n) Bool) (i : Fin n) :
    |corr (P (weakest P) (weakest P + 1))| ≤ |corr (P i (i + 1))| := by
  unfold weakest
  cases h : (List.finRange n).argmin fun i => |corr (P i (i + 1))| with
  | none =>
    rw [List.argmin_eq_none] at h
    exact absurd (List.mem_finRange i) (by rw [h]; simp)
  | some j => exact List.le_of_mem_argmin (f := fun i => |corr (P i (i + 1))|) (List.mem_finRange i) h

/-- The signs of the correlations. -/
def ownSigns (P : Table (Fin n) Bool) : Fin n → Bool := fun i => decide (0 ≤ corr (P i (i + 1)))

/-- The odd signs with the largest excess: the signs of the correlations, with the weakest one
changed if their product is `1`. -/
def bestSigns (P : Table (Fin n) Bool) : Fin n → Bool :=
  if turn (ownSigns P) n = false then ownSigns P
  else Function.update (ownSigns P) (weakest P) (!(ownSigns P (weakest P)))

theorem ownSigns_spec (P : Table (Fin n) Bool) (i : Fin n) :
    spin (ownSigns P i) * corr (P i (i + 1)) = |corr (P i (i + 1))| := by
  unfold ownSigns spin
  by_cases h : 0 ≤ corr (P i (i + 1))
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (lt_of_not_ge h)]

theorem spin_mul_le (a : Bool) (c : ℚ) : spin a * c ≤ |c| := by
  rcases spin_cases a with h | h <;> rw [h]
  · rw [one_mul]; exact le_abs_self c
  · rw [neg_one_mul]; exact neg_le_abs c

theorem oddSigns_iff (s : Fin n → Bool) : OddSigns s ↔ turn s n = false := by
  refine ⟨turn_odd, fun h => ?_⟩
  unfold OddSigns
  rw [← spin_turn, h]; norm_num [spin]

theorem oddSigns_bestSigns (P : Table (Fin n) Bool) : OddSigns (bestSigns P) := by
  unfold bestSigns
  split_ifs with h
  · exact (oddSigns_iff _).2 h
  · have h1 : ∏ i, spin (ownSigns P i) = 1 := by
      rw [← spin_turn]
      revert h; cases turn (ownSigns P) n <;> simp [spin]
    unfold OddSigns
    rw [← Finset.mul_prod_erase univ _ (mem_univ (weakest P))] at h1 ⊢
    rw [Finset.prod_congr (g := fun i => spin (ownSigns P i)) rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
    rw [Function.update_self, spin_not]
    linarith

theorem excess_le_bestSigns (P : Table (Fin n) Bool) {s : Fin n → Bool} (hs : OddSigns s) :
    excess P s ≤ excess P (bestSigns P) := by
  have hn0 : (0 : ℚ) < 2 * n := by
    have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    positivity
  unfold excess
  refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hn0.le
  unfold bestSigns
  split_ifs with h
  · exact Finset.sum_le_sum fun i _ => by rw [ownSigns_spec]; exact spin_mul_le _ _
  · obtain ⟨j, hj⟩ : ∃ j, s j ≠ ownSigns P j := by
      by_contra hc
      push Not at hc
      exact h (by rw [← funext hc]; exact turn_odd hs)
    have h1 : spin (s j) * corr (P j (j + 1)) = -|corr (P j (j + 1))| := by
      rw [← ownSigns_spec, show s j = !(ownSigns P j) by
        revert hj; cases s j <;> cases ownSigns P j <;> decide, spin_not]
      ring
    rw [← Finset.add_sum_erase univ _ (mem_univ j)]
    rw [← Finset.add_sum_erase univ (fun i => spin (Function.update (ownSigns P) (weakest P)
      (!(ownSigns P (weakest P))) i) * corr (P i (i + 1))) (mem_univ (weakest P))]
    rw [h1, Function.update_self, spin_not, neg_mul, ownSigns_spec]
    rw [Finset.sum_congr (s₂ := univ.erase (weakest P))
      (g := fun i => |corr (P i (i + 1))|) rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), ownSigns_spec]]
    have h2 : ∑ i ∈ univ.erase j, spin (s i) * corr (P i (i + 1))
        ≤ ∑ i ∈ univ.erase j, |corr (P i (i + 1))| :=
      Finset.sum_le_sum fun i _ => spin_mul_le _ _
    have h3 := Finset.add_sum_erase univ (fun i => |corr (P i (i + 1))|) (mem_univ j)
    have h4 := Finset.add_sum_erase univ (fun i => |corr (P i (i + 1))|) (mem_univ (weakest P))
    have h5 := weakest_le P j
    linarith

end Cycle

open Finset


/-! ## 5. Settling a pair between two bounds -/

/-- The number between `x` and `1 - y` that is nearest to `1/2`. -/
def middle (x y : ℚ) : ℚ := max (min x (1 - y)) (min (max x (1 - y)) (1 / 2))

/-- The middle value, kept inside the limits that the single probabilities `a`, `b` set for the
probability of a difference. -/
def settle (a b x y : ℚ) : ℚ := max |b - a| (min (middle x y) (1 - |b + a - 1|))

theorem abs_max_le {a b c d r : ℚ} (h1 : |a - c| ≤ r) (h2 : |b - d| ≤ r) :
    |max a b - max c d| ≤ r := (abs_max_sub_max_le_max a b c d).trans (max_le h1 h2)

theorem abs_min_le {a b c d r : ℚ} (h1 : |a - c| ≤ r) (h2 : |b - d| ≤ r) :
    |min a b - min c d| ≤ r := (abs_min_sub_min_le_max a b c d).trans (max_le h1 h2)

theorem middle_swap (x y : ℚ) : middle y x = 1 - middle x y := by
  unfold middle
  rcases le_total x (1 - y) with h | h
  · have h' : y ≤ 1 - x := by linarith
    rw [min_eq_left h, max_eq_right h, min_eq_left h', max_eq_right h']
    rcases le_total (1 - y) (1 / 2) with h1 | h1 <;> rcases le_total (1 - x) (1 / 2) with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2, max_eq_left, max_eq_right, h, h'] <;>
      first
        | linarith
        | (rcases max_cases x (1/2) with ⟨e, _⟩ | ⟨e, _⟩ <;>
           rcases max_cases y (1/2) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith)
        | (rcases max_cases x (1/2) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith)
        | (rcases max_cases y (1/2) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith)
  · have h' : 1 - x ≤ y := by linarith
    rw [min_eq_right h, max_eq_left h, min_eq_right h', max_eq_left h']
    rcases le_total x (1 / 2) with h1 | h1 <;> rcases le_total y (1 / 2) with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2, max_eq_left, max_eq_right, h, h'] <;>
      first
        | linarith
        | (rcases max_cases (1 - x) (1/2) with ⟨e, _⟩ | ⟨e, _⟩ <;>
           rcases max_cases (1 - y) (1/2) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith)
        | (rcases max_cases (1 - x) (1/2) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith)
        | (rcases max_cases (1 - y) (1/2) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith)

theorem middle_lipschitz {x y x' y' r : ℚ} (h1 : |x - x'| ≤ r) (h2 : |y - y'| ≤ r) :
    |middle x y - middle x' y'| ≤ r := by
  have h3 : |(1 - y) - (1 - y')| ≤ r := by
    rw [show (1 - y) - (1 - y') = -(y - y') by ring, abs_neg]; exact h2
  have h0 : 0 ≤ r := (abs_nonneg _).trans h1
  exact abs_max_le (abs_min_le h1 h3) (abs_min_le (abs_max_le h1 h3) (by simpa using h0))

theorem limits {a b : ℚ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    |b - a| ≤ 1 - |b + a - 1| := by
  rcases abs_cases (b - a) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases abs_cases (b + a - 1) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith

theorem settle_swap {a b : ℚ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (x y : ℚ) :
    settle a (1 - b) y x = 1 - settle a b x y := by
  have h := limits a0 a1 b0 b1
  unfold settle
  rw [middle_swap x y, show |1 - b - a| = |b + a - 1| by rw [← abs_neg]; congr 1; ring,
    show |1 - b + a - 1| = |b - a| by rw [← abs_neg]; congr 1; ring]
  generalize middle x y = m
  generalize |b - a| = A at *
  generalize |b + a - 1| = B at *
  rcases min_cases (1 - m) (1 - A) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases min_cases m (1 - B) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;>
    rcases max_cases B (1 - m) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases max_cases A m with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rcases max_cases B (1 - A) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
    rcases max_cases A (1 - B) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
    simp only [e1, e2, e3, e4] <;> linarith

theorem settle_lipschitz (a : ℚ) {b b' x y x' y' r : ℚ} (hb : |b - b'| ≤ r) (h1 : |x - x'| ≤ r)
    (h2 : |y - y'| ≤ r) : |settle a b x y - settle a b' x' y'| ≤ r := by
  refine abs_max_le ?_ (abs_min_le (middle_lipschitz h1 h2) ?_)
  · exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_right]; exact hb)
  · rw [show (1 - |b + a - 1|) - (1 - |b' + a - 1|) = -(|b + a - 1| - |b' + a - 1|) by ring, abs_neg]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [show b + a - 1 - (b' + a - 1) = b - b' by ring]; exact hb

theorem le_settle (a b x y : ℚ) : |b - a| ≤ settle a b x y := le_max_left _ _

theorem settle_le {a b : ℚ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (x y : ℚ) :
    settle a b x y ≤ 1 - |b + a - 1| := max_le (limits a0 a1 b0 b1) (min_le_right _ _)

theorem settle_start {a y : ℚ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (hy : 1 ≤ y) : settle a a 0 y = 0 := by
  have h1 : middle 0 y = 0 := by
    unfold middle
    rw [min_eq_right (show 1 - y ≤ 0 by linarith), max_eq_left (show 1 - y ≤ 0 by linarith),
      min_eq_left (show (0 : ℚ) ≤ 1 / 2 by norm_num), max_eq_right (show 1 - y ≤ 0 by linarith)]
  have h := limits a0 a1 a0 a1
  unfold settle
  rw [h1, sub_self, abs_zero] at *
  rw [min_eq_left h, max_self]

theorem settle_exact {a b x y : ℚ} (hxy : x + y = 1) (h1 : |b - a| ≤ x)
    (h2 : x ≤ 1 - |b + a - 1|) : settle a b x y = x := by
  have h3 : middle x y = x := by
    unfold middle
    rw [show 1 - y = x by linarith, min_self, max_self]
    exact max_eq_left (min_le_left _ _)
  unfold settle
  rw [h3, min_eq_left h2, max_eq_right h1]

/-- The four triangle conditions from two settled values and the edge between them. -/
theorem fits_settle {a b c r x y x' y' : ℚ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (c0 : 0 ≤ c) (c1 : c ≤ 1) (hr1 : |b - c| ≤ r) (hr2 : r ≤ 1 - |b + c - 1|)
    (h1 : |x - x'| ≤ r) (h2 : |y - y'| ≤ r) (h3 : |x - y'| ≤ 1 - r) (h4 : |y - x'| ≤ 1 - r) :
    Fits a b c (settle a b x y) (settle a c x' y') r := by
  have k1 := settle_lipschitz a hr1 h1 h2
  have hr2' : |b - (1 - c)| ≤ 1 - r := by
    rw [show b - (1 - c) = b + c - 1 by ring]; linarith
  have k2 := settle_lipschitz a hr2' h3 h4
  rw [settle_swap a0 a1 c0 c1] at k2
  rw [abs_le] at k1 k2
  have e1 : |a - b| = |b - a| := abs_sub_comm _ _
  have e2 : |a - c| = |c - a| := abs_sub_comm _ _
  refine ⟨e1 ▸ le_settle _ _ _ _, ?_, e2 ▸ le_settle _ _ _ _, ?_, hr1, hr2, ?_, ?_, ?_, ?_⟩
  · rw [add_comm a b]; exact settle_le a0 a1 b0 b1 _ _
  · rw [add_comm a c]; exact settle_le a0 a1 c0 c1 _ _
  all_goals linarith

/-! ## 6. The nearest account when every cycle condition holds -/

/-- One more edge, with probabilities `a` and `b` of violating the signs `true` and `false`. -/
def relax (u : ℚ × ℚ) (a b : ℚ) : ℚ × ℚ := (min (u.1 + a) (u.2 + b), min (u.1 + b) (u.2 + a))

theorem relax_spec {u : ℚ × ℚ} {a b : ℚ} (hab : a + b = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : |u.1 - u.2| ≤ 1) :
    |(relax u a b).1 - u.1| ≤ a ∧ |(relax u a b).2 - u.2| ≤ a ∧
    |(relax u a b).1 - u.2| ≤ b ∧ |(relax u a b).2 - u.1| ≤ b ∧
    |(relax u a b).1 - (relax u a b).2| ≤ 1 := by
  rw [abs_le] at hu
  simp only [relax, abs_le]
  rcases min_cases (u.1 + a) (u.2 + b) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases min_cases (u.1 + b) (u.2 + a) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

section Fan

variable {n : ℕ} [NeZero n]

/-- The probability that the edge after `k` violates the sign `e`. -/
def step (P : Table (Fin n) Bool) (k : ℕ) (e : Bool) : ℚ :=
  miss (P (Fin.ofNat n k) (Fin.ofNat n k + 1)) e

/-- The probability that `k` has the value `true`. -/
def share (P : Table (Fin n) Bool) (k : ℕ) : ℚ :=
  ∑ b, P (Fin.ofNat n k) (Fin.ofNat n k + 1) true b

/-- Shortest violation from `0` up to `k`, for an equal and for an opposite value. -/
def up (P : Table (Fin n) Bool) : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | k + 1 => relax (up P k) (step P k true) (step P k false)

/-- The same from `0` down through the closing edge to `n - 1 - j`. -/
def down (P : Table (Fin n) Bool) : ℕ → ℚ × ℚ
  | 0 => (step P (n - 1) true, step P (n - 1) false)
  | j + 1 => relax (down P j) (step P (n - 2 - j) true) (step P (n - 2 - j) false)

/-- The probability that `0` and `k` differ in the account that is built. -/
def chord (P : Table (Fin n) Bool) (k : ℕ) : ℚ :=
  settle (share P 0) (share P k) (min (up P k).1 (down P (n - 1 - k)).1)
    (min (up P k).2 (down P (n - 1 - k)).2)

/-- Draw `0`, then each next variable from its edge and its chord to `0`. -/
def fan (P : Table (Fin n) Bool) : ℕ → (Fin n → Bool) → ℚ
  | 0 => attachAlone (fun x => if x = fun _ => true then 1 else 0) 0 (share P 0)
  | k + 1 => attach (fan P k) 0 (Fin.ofNat n k) (Fin.ofNat n (k + 1)) (share P 0) (share P k)
      (share P (k + 1)) (chord P k) (chord P (k + 1)) (step P k true)

theorem ofNat_succ (k : ℕ) : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
  apply Fin.ext; simp [Fin.val_add]

/-- A distribution on pairs is given by its two single distributions and the probability of a
difference. -/
theorem eq_pairTable {p : Bool → Bool → ℚ} (h : ∑ a, ∑ b, p a b = 1) :
    p = pairTable (∑ b, p true b) (∑ a, p a true) (miss p true) := by
  simp only [Fintype.sum_bool] at h
  funext a b
  cases a <;> cases b <;> simp [pairTable, miss] <;> linarith

variable {P : Table (Fin n) Bool}

theorem edge_limits (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P) (k : ℕ) :
    0 ≤ share P k ∧ share P k ≤ 1 ∧ 0 ≤ step P k true ∧ 0 ≤ step P k false ∧
    step P k true + step P k false = 1 ∧ |share P k - share P (k + 1)| ≤ step P k true ∧
    step P k true ≤ 1 - |share P k + share P (k + 1) - 1| ∧
    P (Fin.ofNat n k) (Fin.ofNat n (k + 1))
      = pairTable (share P k) (share P (k + 1)) (step P k true) := by
  have ha := adj_next hn (Fin.ofNat n k)
  have ht := hP.total _ _ ha
  have hs : share P (k + 1) = ∑ a, P (Fin.ofNat n k) (Fin.ofNat n k + 1) a true := by
    unfold share
    rw [ofNat_succ, hC _ _ (Fin.ofNat n k) (adj_next hn _) ha.symm true]
    exact Finset.sum_congr rfl fun b _ => hP.symm _ _ ha _ _
  have h0 := hP.nonneg _ _ ha
  have h1 := h0 true true; have h2 := h0 true false; have h3 := h0 false true
  have h4 := h0 false false
  have he := eq_pairTable ht
  rw [← hs] at he
  refine ⟨?_, ?_, miss_nonneg h0 _, miss_nonneg h0 _, miss_add ht, ?_, ?_, ?_⟩
  · unfold share; simp only [Fintype.sum_bool]; linarith
  · unfold share; simp only [Fintype.sum_bool] at ht ⊢; linarith
  · rw [hs]; unfold share step miss; simp only [Fintype.sum_bool, ite_true, abs_le]
    constructor <;> linarith
  · rw [hs, le_sub_comm]
    simp only [Fintype.sum_bool] at ht
    unfold share step miss; simp only [Fintype.sum_bool, ite_true, abs_le]
    constructor <;> linarith
  · rw [ofNat_succ]; exact he

theorem up_gap (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P) (k : ℕ) :
    |(up P k).1 - (up P k).2| ≤ 1 ∧ 0 ≤ (up P k).1 ∧ 0 ≤ (up P k).2 := by
  induction k with
  | zero => simp [up]
  | succ k ih =>
    obtain ⟨_, _, h1, h2, h3, _⟩ := edge_limits hn hP hC k
    exact ⟨(relax_spec h3 h1 h2 ih.1).2.2.2.2, le_min (add_nonneg ih.2.1 h1) (add_nonneg ih.2.2 h2),
      le_min (add_nonneg ih.2.1 h2) (add_nonneg ih.2.2 h1)⟩

theorem down_gap (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P) (j : ℕ) :
    |(down P j).1 - (down P j).2| ≤ 1 ∧ 0 ≤ (down P j).1 ∧ 0 ≤ (down P j).2 := by
  induction j with
  | zero =>
    obtain ⟨_, _, h1, h2, h3, _⟩ := edge_limits hn hP hC (n - 1)
    refine ⟨?_, h1, h2⟩
    simp only [down, abs_le]; constructor <;> linarith
  | succ j ih =>
    obtain ⟨_, _, h1, h2, h3, _⟩ := edge_limits hn hP hC (n - 2 - j)
    exact ⟨(relax_spec h3 h1 h2 ih.1).2.2.2.2, le_min (add_nonneg ih.2.1 h1) (add_nonneg ih.2.2 h2),
      le_min (add_nonneg ih.2.1 h2) (add_nonneg ih.2.2 h1)⟩

/-- `up` is at least one, or it is the violation of an actual choice of signs. -/
theorem up_attained (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P) (k : ℕ) (e : Bool) :
    1 ≤ (if e then (up P k).1 else (up P k).2) ∨
    ∃ σ : ℕ → Bool, ∏ i ∈ range k, spin (σ i) = spin e ∧
      ∑ i ∈ range k, step P i (σ i) = if e then (up P k).1 else (up P k).2 := by
  induction k generalizing e with
  | zero =>
    cases e
    · left; simp [up]
    · right; exact ⟨fun _ => true, by simp [spin], by simp [up]⟩
  | succ k ih =>
    obtain ⟨_, _, h1, h2, h3, _⟩ := edge_limits hn hP hC k
    have ext : ∀ e' z, 1 ≤ (if e' then (up P k).1 else (up P k).2) + step P k z ∨
        ∃ σ : ℕ → Bool, ∏ i ∈ range (k + 1), spin (σ i) = spin (e' == z) ∧
          ∑ i ∈ range (k + 1), step P i (σ i)
            = (if e' then (up P k).1 else (up P k).2) + step P k z := by
      intro e' z
      have hz : 0 ≤ step P k z := by cases z <;> assumption
      rcases ih e' with h | ⟨σ, hσ, hs⟩
      · left; linarith
      · right
        refine ⟨Function.update σ k z, ?_, ?_⟩
        · rw [Finset.prod_range_succ, Function.update_self, spin_beq, ← hσ]
          congr 1
          exact Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
        · rw [Finset.sum_range_succ, Function.update_self, ← hs]
          congr 1
          exact Finset.sum_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
    cases e
    · simp only [up, relax, Bool.false_eq_true, ite_false]
      rcases min_choice ((up P k).1 + step P k false) ((up P k).2 + step P k true) with h | h
      · rw [h]; simpa using ext true false
      · rw [h]; simpa using ext false true
    · simp only [up, relax, ite_true]
      rcases min_choice ((up P k).1 + step P k true) ((up P k).2 + step P k false) with h | h
      · rw [h]; simpa using ext true true
      · rw [h]; simpa using ext false false

/-- Going up to the last variable and back through the closing edge costs at least one. -/
theorem around (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P)
    (hs : ∀ s : Fin n → Bool, OddSigns s → excess P s ≤ 0) (e : Bool) :
    1 ≤ (if e then (up P (n - 1)).1 else (up P (n - 1)).2) + step P (n - 1) (!e) := by
  obtain ⟨_, _, h1, h2, h3, _⟩ := edge_limits hn hP hC (n - 1)
  have hz : 0 ≤ step P (n - 1) (!e) := by cases e <;> assumption
  rcases up_attained hn hP hC (n - 1) e with h | ⟨σ, hσ, hsum⟩
  · linarith
  · rw [← hsum]
    have hn1 : n - 1 + 1 = n := by omega
    let τ : ℕ → Bool := Function.update σ (n - 1) (!e)
    have hτ : ∀ i ∈ range (n - 1), τ i = σ i := fun i hi =>
      Function.update_of_ne (Finset.mem_range.1 hi).ne _ _
    have hodd : OddSigns (fun i : Fin n => τ i.val) := by
      unfold OddSigns
      rw [Fin.prod_univ_eq_prod_range fun i => spin (τ i)]
      conv_lhs => rw [← hn1]
      rw [Finset.prod_range_succ, Finset.prod_congr rfl fun i hi => by rw [hτ i hi], hσ]
      simp only [τ, Function.update_self, spin_not]
      rw [mul_neg, spin_mul_self]
    have h := hs _ hodd
    rw [excess_eq hn hP, div_le_iff₀ (Nat.cast_pos.2 (by omega)), zero_mul] at h
    have h4 : ∑ i : Fin n, miss (P i (i + 1)) (τ i.val) = ∑ i ∈ range n, step P i (τ i) := by
      rw [← Fin.sum_univ_eq_sum_range fun i => step P i (τ i)]
      exact Finset.sum_congr rfl fun i _ => by unfold step; rw [ofNat_val']
    rw [h4] at h
    have h5 : ∑ i ∈ range n, step P i (τ i)
        = ∑ i ∈ range (n - 1), step P i (σ i) + step P (n - 1) (!e) := by
      have h6 := Finset.sum_range_succ (fun i => step P i (τ i)) (n - 1)
      rw [hn1] at h6
      rw [h6, Finset.sum_congr rfl fun i hi => by rw [hτ i hi]]
      simp only [τ, Function.update_self]
    linarith

/-- The two ways round together cost at least one, wherever they meet. -/
theorem down_end (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P)
    (hs : ∀ s : Fin n → Bool, OddSigns s → excess P s ≤ 0) : 1 ≤ (down P (n - 1)).2 := by
  have h : ∀ j, j ≤ n - 1 → 1 ≤ (up P (n - 1 - j)).1 + (down P j).2 ∧
      1 ≤ (up P (n - 1 - j)).2 + (down P j).1 := by
    intro j
    induction j with
    | zero =>
      intro _
      have h1 := around hn hP hC hs true
      have h2 := around hn hP hC hs false
      simp only [ite_true, Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false] at h1 h2
      exact ⟨h1, h2⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have e1 : n - 1 - j = n - 1 - (j + 1) + 1 := by omega
      have e2 : n - 2 - j = n - 1 - (j + 1) := by omega
      rw [e1] at h1 h2
      simp only [up, relax, down, e2] at h1 h2 ⊢
      generalize up P (n - 1 - (j + 1)) = u at *
      generalize down P j = d at *
      generalize step P (n - 1 - (j + 1)) true = a at *
      generalize step P (n - 1 - (j + 1)) false = b at *
      have a1 := min_le_left (u.1 + a) (u.2 + b); have a2 := min_le_right (u.1 + a) (u.2 + b)
      have a3 := min_le_left (u.1 + b) (u.2 + a); have a4 := min_le_right (u.1 + b) (u.2 + a)
      constructor
      · rcases min_choice (d.1 + b) (d.2 + a) with e | e <;> rw [e] <;> linarith
      · rcases min_choice (d.1 + a) (d.2 + b) with e | e <;> rw [e] <;> linarith
  have := (h (n - 1) le_rfl).1
  simpa [up] using this

theorem chord_zero (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P)
    (hs : ∀ s : Fin n → Bool, OddSigns s → excess P s ≤ 0) : chord P 0 = 0 := by
  obtain ⟨a0, a1, _⟩ := edge_limits hn hP hC 0
  unfold chord
  simp only [up, Nat.sub_zero]
  rw [min_eq_left (down_gap hn hP hC _).2.1, min_eq_left (down_end hn hP hC hs)]
  exact settle_start a0 a1 le_rfl

theorem share_n : share P n = share P 0 := by
  unfold share
  rw [show Fin.ofNat n n = Fin.ofNat n 0 by apply Fin.ext; simp]

theorem chord_last (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P)
    (hs : ∀ s : Fin n → Bool, OddSigns s → excess P s ≤ 0) :
    chord P (n - 1) = step P (n - 1) true := by
  obtain ⟨_, _, _, _, h3, h4, h5, _⟩ := edge_limits hn hP hC (n - 1)
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1, share_n] at h4 h5
  have h1 := around hn hP hC hs true
  have h2 := around hn hP hC hs false
  simp only [ite_true, Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false] at h1 h2
  unfold chord
  simp only [Nat.sub_self, down]
  rw [min_eq_right (by linarith), min_eq_right (by linarith)]
  exact settle_exact h3 h4 h5

theorem chord_fits (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P) {k : ℕ} (hk : k + 1 < n) :
    Fits (share P 0) (share P k) (share P (k + 1)) (chord P k) (chord P (k + 1))
      (step P k true) := by
  obtain ⟨a0, a1, _⟩ := edge_limits hn hP hC 0
  obtain ⟨b0, b1, r0, r0', r1, r2, r3, _⟩ := edge_limits hn hP hC k
  obtain ⟨c0, c1, _⟩ := edge_limits hn hP hC (k + 1)
  obtain ⟨u1, u2, u3, u4, _⟩ := relax_spec r1 r0 r0' (up_gap hn hP hC k).1
  have e1 : n - 1 - k = n - 1 - (k + 1) + 1 := by omega
  have e2 : n - 2 - (n - 1 - (k + 1)) = k := by omega
  obtain ⟨d1, d2, d3, d4, _⟩ := relax_spec r1 r0 r0' (down_gap hn hP hC (n - 1 - (k + 1))).1
  have r1' : step P k false = 1 - step P k true := by linarith
  have hd : down P (n - 1 - k) = relax (down P (n - 1 - (k + 1))) (step P k true)
      (step P k false) := by rw [e1, down, e2]
  have hu : up P (k + 1) = relax (up P k) (step P k true) (step P k false) := rfl
  rw [← hu] at u1 u2 u3 u4
  rw [← hd] at d1 d2 d3 d4
  unfold chord
  refine fits_settle a0 a1 b0 b1 c0 c1 r2 r3 (abs_min_le ?_ d1) (abs_min_le ?_ d2)
    (r1' ▸ abs_min_le ?_ d3) (r1' ▸ abs_min_le ?_ d4)
  all_goals rwa [abs_sub_comm]

theorem fan_spec (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P)
    (hs : ∀ s : Fin n → Bool, OddSigns s → excess P s ≤ 0) (k : ℕ) (hk : k < n) :
    IsAccount (fan P k) ∧
    tableOf (fan P k) 0 (Fin.ofNat n k) = pairTable (share P 0) (share P k) (chord P k) ∧
    ∀ j < k, tableOf (fan P k) (Fin.ofNat n j) (Fin.ofNat n (j + 1))
      = P (Fin.ofNat n j) (Fin.ofNat n (j + 1)) := by
  have hne : ∀ {i j : ℕ}, i < n → j < n → i ≠ j → Fin.ofNat n i ≠ Fin.ofNat n j := by
    intro i j hi hj hij h
    have := congrArg Fin.val h
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    exact hij this
  have h0 : (0 : Fin n) = Fin.ofNat n 0 := by apply Fin.ext; simp
  induction k with
  | zero =>
    obtain ⟨a0, a1, _⟩ := edge_limits hn hP hC 0
    have hpoint : IsAccount (fun x : Fin n → Bool => if x = fun _ => true then (1 : ℚ) else 0) :=
      ⟨fun x => by split_ifs <;> norm_num, by simp⟩
    obtain ⟨h1, _, h3⟩ := attachAlone_spec hpoint 0 a0 a1
    refine ⟨h1, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    rw [chord_zero hn hP hC hs, ← h0]; exact h3
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    obtain ⟨g1, g2, g3, g4⟩ := attach_spec h1 (h0 ▸ hne (by omega) hk (by omega) :
      (0 : Fin n) ≠ Fin.ofNat n (k + 1)) (hne (by omega) hk (by omega)) (chord_fits hn hP hC hk) h2
    refine ⟨g1, g3, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [← h3 j hj]
      exact g2 _ _ (hne (by omega) hk (by omega)) (hne (by omega) hk (by omega))
    · rw [(edge_limits hn hP hC j).2.2.2.2.2.2.2]; exact g4

/-- When every cycle condition holds, `fan` is an account with exactly the given table. -/
theorem fan_exact (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P)
    (hs : ∀ s : Fin n → Bool, OddSigns s → excess P s ≤ 0) :
    IsAccount (fan P (n - 1)) ∧
      tableDist (SimpleGraph.cycleGraph n) P (tableOf (fan P (n - 1))) ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := fan_spec hn hP hC hs (n - 1) (by omega)
  have key : ∀ i : Fin n, tableOf (fan P (n - 1)) i (i + 1) = P i (i + 1) := by
    intro i
    by_cases hi : i.val < n - 1
    · have := h3 i.val hi
      rwa [ofNat_succ, ofNat_val'] at this
    · have hi' : i.val = n - 1 := by have := i.2; omega
      have e1 : Fin.ofNat n (n - 1) = i := by rw [← hi', ofNat_val']
      have e2 : i + 1 = 0 := by
        rw [← e1, ← ofNat_succ, show n - 1 + 1 = n by omega]; apply Fin.ext; simp
      obtain ⟨_, _, _, _, _, _, _, h8⟩ := edge_limits hn hP hC (n - 1)
      rw [ofNat_succ, e1, show n - 1 + 1 = n by omega, share_n] at h8
      rw [chord_last hn hP hC hs, e1] at h2
      rw [h8]
      funext a b
      rw [e2, ← tableOf_symm, h2]
      cases a <;> cases b <;> simp only [pairTable] <;> ring
  refine ⟨h1, tableDist_le_iff.2 ⟨le_rfl, fun i j hij => ?_⟩⟩
  refine (tv_eq_zero_iff.2 ?_).le
  rcases eq_next_of_adj hn hij with h | h
  · subst h; exact (key i).symm
  · subst h
    funext a b
    rw [← tableOf_symm, key j, hP.symm _ _ (adj_next hn j)]

/-! ## 7. The distance on a cycle -/

/-- The distance of a table on a cycle from the nearest account. -/
def cycleDistance (P : Table (Fin n) Bool) : ℚ := max 0 (excess P (bestSigns P))

/-- A nearest account. -/
def nearestAccount (P : Table (Fin n) Bool) : (Fin n → Bool) → ℚ :=
  if 0 < excess P (bestSigns P) then breakAccount P (bestSigns P) (excess P (bestSigns P))
  else fan P (n - 1)

theorem nearestAccount_spec (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P) :
    IsAccount (nearestAccount P) ∧
      tableDist (SimpleGraph.cycleGraph n) P (tableOf (nearestAccount P)) ≤ cycleDistance P := by
  unfold nearestAccount cycleDistance
  split_ifs with h
  · obtain ⟨h1, h2⟩ := breakAccount_spec hn hP hC (oddSigns_bestSigns P) h.le
    exact ⟨h1, h2.trans (le_max_right _ _)⟩
  · obtain ⟨h1, h2⟩ := fan_exact hn hP hC fun s hs => (excess_le_bestSigns P hs).trans (not_lt.1 h)
    exact ⟨h1, h2.trans (le_max_left _ _)⟩

/-- **The distance on a cycle, for every consistent table.** -/
theorem cycle_distance (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P) :
    IsDistance (SimpleGraph.cycleGraph n) P (cycleDistance P) :=
  isDistance_of (nearestAccount_spec hn hP hC).1 (nearestAccount_spec hn hP hC).2 fun _ hν =>
    max_le (tableDist_nonneg _ _ _) (excess_le hn hP (oddSigns_bestSigns P) hν)

/-- The formula without the choice of best signs: the distance is the largest of `0` and the
excesses of all odd choices of signs. -/
theorem cycle_distance_eq_greatest (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P) (d : ℚ) :
    IsDistance (SimpleGraph.cycleGraph n) P d ↔
      IsGreatest ({0} ∪ {r | ∃ s : Fin n → Bool, OddSigns s ∧ excess P s = r}) d := by
  have hG : IsGreatest ({0} ∪ {r | ∃ s : Fin n → Bool, OddSigns s ∧ excess P s = r})
      (cycleDistance P) := by
    constructor
    · unfold cycleDistance
      rcases max_choice 0 (excess P (bestSigns P)) with h | h
      · left; exact h
      · right; exact ⟨_, oddSigns_bestSigns P, h.symm⟩
    · rintro r (rfl | ⟨s, hs, rfl⟩)
      · exact le_max_left _ _
      · exact (excess_le_bestSigns P hs).trans (le_max_right _ _)
  constructor
  · intro h; rw [h.unique (cycle_distance hn hP hC)]; exact hG
  · intro h; rw [h.unique hG]; exact cycle_distance hn hP hC

/-- Zero distance, boundary included: every odd signed sum of correlations is at most `n - 2`. -/
theorem cycle_distance_zero_iff (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P) :
    IsDistance (SimpleGraph.cycleGraph n) P 0 ↔
      ∀ s : Fin n → Bool, OddSigns s → ∑ i, spin (s i) * corr (P i (i + 1)) ≤ n - 2 := by
  have hn0 : (0 : ℚ) < 2 * n := by
    have : 0 < n := by omega
    positivity
  have h1 : ∀ s : Fin n → Bool, excess P s ≤ 0 ↔ ∑ i, spin (s i) * corr (P i (i + 1)) ≤ n - 2 := by
    intro s
    unfold excess
    rw [div_le_iff₀ hn0, zero_mul, sub_nonpos]
  rw [cycle_distance_eq_greatest hn hP hC]
  constructor
  · intro h s hs; exact (h1 s).1 (h.2 (Or.inr ⟨s, hs, rfl⟩))
  · intro h
    refine ⟨Or.inl rfl, ?_⟩
    rintro r (rfl | ⟨s, hs, rfl⟩)
    · exact le_rfl
    · exact (h1 s).2 (h s hs)

/-- Every value of a variable has probability one half. -/
def Balanced {V : Type} (G : SimpleGraph V) (P : Table V Bool) : Prop :=
  ∀ i j, G.Adj i j → ∀ a, ∑ b, P i j a b = 1 / 2

theorem Balanced.consistent {V : Type} {G : SimpleGraph V} {P : Table V Bool}
    (h : Balanced G P) : Consistent G P := fun i j k hj hk a => by rw [h i j hj, h i k hk]

/-- The balanced case, with its account. -/
theorem balanced_cycle_distance (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hB : Balanced (SimpleGraph.cycleGraph n) P) :
    IsDistance (SimpleGraph.cycleGraph n) P (cycleDistance P) ∧ IsAccount (nearestAccount P) ∧
      tableDist (SimpleGraph.cycleGraph n) P (tableOf (nearestAccount P)) = cycleDistance P :=
  have h := cycle_distance hn hP hB.consistent
  have g := nearestAccount_spec hn hP hB.consistent
  ⟨h, g.1, le_antisymm g.2 (h.le g.1)⟩

/-! ### The executable answer and its certificate -/

/-- A distance, an account, and the coefficients of a linear functional on tables. -/
structure Answer (n : ℕ) where
  distance : ℚ
  account : (Fin n → Bool) → ℚ
  functional : Fin n → Bool → Bool → ℚ

/-- The value of a functional on a table. -/
def pairing (φ : Fin n → Bool → Bool → ℚ) (Q : Table (Fin n) Bool) : ℚ :=
  ∑ i, ∑ a, ∑ b, φ i a b * Q i (i + 1) a b

/-- The functional of the signs `s`: it equals `(1 - violations) / n` on tables. -/
def signFunctional (s : Fin n → Bool) : Fin n → Bool → Bool → ℚ := fun i a b =>
  1 / n * (1 / n - if (a == b) = s i then 0 else 1)

/-- Compute the distance, a nearest account and a certificate for the lower bound. -/
def solveCycle (P : Table (Fin n) Bool) : Answer n where
  distance := cycleDistance P
  account := nearestAccount P
  functional := if 0 < excess P (bestSigns P) then signFunctional (bestSigns P) else fun _ _ _ => 0

theorem pairing_signFunctional (hn : 3 ≤ n) {Q : Table (Fin n) Bool}
    (hQ : IsTable (SimpleGraph.cycleGraph n) Q) (s : Fin n → Bool) :
    pairing (signFunctional s) Q = excess Q s := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h : ∀ i, ∑ a, ∑ b, signFunctional s i a b * Q i (i + 1) a b
      = 1 / n * (1 / n - miss (Q i (i + 1)) (s i)) := by
    intro i
    have ht := hQ.total _ _ (adj_next hn i)
    simp only [Fintype.sum_bool] at ht ⊢
    rw [show (1 / n * (1 / n - miss (Q i (i + 1)) (s i)) : ℚ) = 1 / n * (1 / n *
      (Q i (i + 1) true true + Q i (i + 1) true false + (Q i (i + 1) false true
        + Q i (i + 1) false false)) - miss (Q i (i + 1)) (s i)) by rw [ht, mul_one]]
    unfold signFunctional miss
    cases s i <;> simp <;> ring
  unfold pairing
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, Finset.sum_sub_distrib, excess_eq hn hQ]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The excess of an account's table is never positive for odd signs. -/
theorem excess_tableOf (hn : 3 ≤ n) {s : Fin n → Bool} (hs : OddSigns s)
    {μ : (Fin n → Bool) → ℚ} (hμ : IsAccount μ) : excess (tableOf μ) s ≤ 0 := by
  refine (excess_le hn (isTable_tableOf _ hμ) hs hμ).trans (tableDist_le_iff.2 ⟨le_rfl, ?_⟩)
  intro i j _; rw [tv_eq_zero_iff.2 rfl]

theorem miss_sub_le_tv {p q : Bool → Bool → ℚ} (h : ∑ a, ∑ b, p a b = ∑ a, ∑ b, q a b)
    (e : Bool) : miss p e - miss q e ≤ tv p q := by
  have := event_le_tv h fun a b => (a == b) = !e
  revert this
  cases e <;> simp [miss]

theorem tv_comm {X : Type} [Fintype X] (p q : X → X → ℚ) : tv p q = tv q p := by
  unfold tv; simp only [abs_sub_comm]

/-- **Correctness of `solveCycle`.** The distance is exact, the account attains it, and the
functional has value `distance` on the table, is never positive on an account, and moves by at most
the distance between two tables. -/
theorem solveCycle_correct (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P) :
    IsDistance (SimpleGraph.cycleGraph n) P (solveCycle P).distance ∧
    IsAccount (solveCycle P).account ∧
    tableDist (SimpleGraph.cycleGraph n) P (tableOf (solveCycle P).account)
      = (solveCycle P).distance ∧
    pairing (solveCycle P).functional P = (solveCycle P).distance ∧
    (∀ μ, IsAccount μ → pairing (solveCycle P).functional (tableOf μ) ≤ 0) ∧
    ∀ Q R, IsTable (SimpleGraph.cycleGraph n) Q → IsTable (SimpleGraph.cycleGraph n) R →
      pairing (solveCycle P).functional Q - pairing (solveCycle P).functional R
        ≤ tableDist (SimpleGraph.cycleGraph n) Q R := by
  have h := cycle_distance hn hP hC
  have g := nearestAccount_spec hn hP hC
  refine ⟨h, g.1, le_antisymm g.2 (h.le g.1), ?_, ?_, ?_⟩
  · simp only [solveCycle, cycleDistance]
    split_ifs with h0
    · rw [pairing_signFunctional hn hP, max_eq_right h0.le]
    · rw [max_eq_left (not_lt.1 h0)]; simp [pairing]
  · intro μ hμ
    simp only [solveCycle]
    split_ifs with h0
    · rw [pairing_signFunctional hn (isTable_tableOf _ hμ)]
      exact excess_tableOf hn (oddSigns_bestSigns P) hμ
    · simp [pairing]
  · intro Q R hQ hR
    simp only [solveCycle]
    split_ifs with h0
    · have hn0 : (0 : ℚ) < n := Nat.cast_pos.2 (by omega)
      rw [pairing_signFunctional hn hQ, pairing_signFunctional hn hR, excess_eq hn hQ,
        excess_eq hn hR, ← sub_div, div_le_iff₀ hn0]
      have h1 : ∑ i, (miss (R i (i + 1)) (bestSigns P i) - miss (Q i (i + 1)) (bestSigns P i))
          ≤ ∑ _i : Fin n, tableDist (SimpleGraph.cycleGraph n) Q R := by
        refine Finset.sum_le_sum fun i _ => ?_
        have ha := adj_next hn i
        refine (miss_sub_le_tv (by rw [hR.total _ _ ha, hQ.total _ _ ha]) _).trans ?_
        rw [tv_comm]; exact tv_le_tableDist Q R ha
      simp only [Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      linarith
    · simp only [pairing, zero_mul, sum_const_zero, sub_zero]; exact tableDist_nonneg _ _ _

end Fan

open Finset


/-! ## 8. Lengths of signed walks

A signed variable is a variable with a value. `flip` changes the value. A length of a step bounds
the probability that the first signed variable holds and the second does not, or the reverse. -/

section Lengths

variable {V : Type}

/-- Change the value of a signed variable. -/
def flip (u : V × Bool) : V × Bool := (u.1, !u.2)

@[simp] theorem flip_flip (u : V × Bool) : flip (flip u) = u := by simp [flip]
@[simp] theorem flip_fst (u : V × Bool) : (flip u).1 = u.1 := rfl
@[simp] theorem flip_snd (u : V × Bool) : (flip u).2 = !u.2 := rfl

theorem flip_ne (u : V × Bool) : flip u ≠ u := by
  intro h; have := congrArg Prod.snd h; revert this; cases u with | mk a b => cases b <;> simp

/-- `WalkLen ℓ u v c`: some walk from `u` to `v` has total length `c`. -/
inductive WalkLen (ℓ : V × Bool → V × Bool → ℚ) : V × Bool → V × Bool → ℚ → Prop
  | nil (u) : WalkLen ℓ u u 0
  | cons (u v w c) : WalkLen ℓ v w c → WalkLen ℓ u w (ℓ u v + c)

theorem WalkLen.snoc {ℓ : V × Bool → V × Bool → ℚ} {u v : V × Bool} {c : ℚ}
    (h : WalkLen ℓ u v c) (w : V × Bool) : WalkLen ℓ u w (c + ℓ v w) := by
  induction h with
  | nil u => simpa [add_comm] using WalkLen.cons u w w 0 (.nil w)
  | cons a b _ c _ ih => rw [add_assoc]; exact .cons _ _ _ _ ih

theorem WalkLen.nonneg {ℓ : V × Bool → V × Bool → ℚ} (h0 : ∀ u v, 0 ≤ ℓ u v) {u v : V × Bool}
    {c : ℚ} (h : WalkLen ℓ u v c) : 0 ≤ c := by
  induction h with
  | nil u => exact le_rfl
  | cons a b _ c _ ih => exact add_nonneg (h0 _ _) ih

/-- Shortest walks exist, because the lengths have a common denominator. -/
theorem exists_shortest [Fintype V] {ℓ : V × Bool → V × Bool → ℚ} (h0 : ∀ u v, 0 ≤ ℓ u v)
    (o : V × Bool) : ∃ h : V × Bool → ℚ,
      ∀ v, WalkLen ℓ o v (h v) ∧ ∀ c, WalkLen ℓ o v c → h v ≤ c := by
  classical
  let N : ℕ := ∏ q : (V × Bool) × (V × Bool), (ℓ q.1 q.2).den
  have hN : (0 : ℚ) < N := by
    exact_mod_cast Finset.prod_pos fun (q : (V × Bool) × (V × Bool)) _ => (ℓ q.1 q.2).pos
  have h1 : ∀ u v, ∃ k : ℕ, ℓ u v = k / N := by
    intro u v
    obtain ⟨r, hr⟩ : (ℓ u v).den ∣ N :=
      Finset.dvd_prod_of_mem (fun q : (V × Bool) × (V × Bool) => (ℓ q.1 q.2).den) (mem_univ (u, v))
    refine ⟨(ℓ u v).num.toNat * r, ?_⟩
    have h2 : (((ℓ u v).num.toNat : ℤ)) = (ℓ u v).num := Int.toNat_of_nonneg (Rat.num_nonneg.2 (h0 u v))
    have h3 : (((ℓ u v).num.toNat : ℕ) : ℚ) = (ℓ u v).num := by exact_mod_cast h2
    have hd : ((ℓ u v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (ℓ u v).den_ne_zero
    have hr0 : (r : ℚ) ≠ 0 := by
      rintro h; rw [hr, Nat.cast_mul, h, mul_zero] at hN; exact lt_irrefl _ hN
    rw [hr, Nat.cast_mul, Nat.cast_mul, h3, mul_div_mul_right _ _ hr0, Rat.num_div_den]
  have h2 : ∀ u v c, WalkLen ℓ u v c → ∃ k : ℕ, c = k / N := by
    intro u v c h
    induction h with
    | nil u => exact ⟨0, by simp⟩
    | cons a b _ c _ ih =>
      obtain ⟨k, hk⟩ := ih; obtain ⟨j, hj⟩ := h1 a b
      exact ⟨j + k, by rw [hk, hj, Nat.cast_add, add_div]⟩
  have h3 : ∀ v, ∃ k : ℕ, WalkLen ℓ o v ((k : ℚ) / N) := by
    intro v
    have h := (WalkLen.nil (ℓ := ℓ) o).snoc v
    obtain ⟨k, hk⟩ := h2 _ _ _ h
    exact ⟨k, hk ▸ h⟩
  refine ⟨fun v => (Nat.find (h3 v) : ℚ) / N, fun v => ⟨Nat.find_spec (h3 v), fun c hc => ?_⟩⟩
  obtain ⟨k, rfl⟩ := h2 _ _ _ hc
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.find_min' (h3 v) hc) hN.le

/-- The probability of a signed variable. -/
def signedShare (M : V → ℚ) (u : V × Bool) : ℚ := if u.2 then M u.1 else 1 - M u.1

theorem signedShare_flip (M : V → ℚ) (u : V × Bool) :
    signedShare M (flip u) = 1 - signedShare M u := by
  obtain ⟨i, b⟩ := u; cases b <;> simp [signedShare, flip]

/-- Lengths with which every walk from a signed variable to its opposite has length at least one,
and which respect the single probabilities. -/
structure Lengths (M : V → ℚ) (ℓ : V × Bool → V × Bool → ℚ) : Prop where
  symm : ∀ u v, ℓ u v = ℓ v u
  flips : ∀ u v, ℓ (flip u) (flip v) = ℓ u v
  low : ∀ u v, |signedShare M u - signedShare M v| ≤ ℓ u v
  odd : ∀ u c, WalkLen ℓ u (flip u) c → 1 ≤ c

variable {M : V → ℚ}

theorem signedShare_mem (hM : ∀ i, 0 ≤ M i ∧ M i ≤ 1) (u : V × Bool) :
    0 ≤ signedShare M u ∧ signedShare M u ≤ 1 := by
  obtain ⟨h0, h1⟩ := hM u.1
  unfold signedShare; split_ifs <;> constructor <;> linarith

/-- Settle all pairs of one variable `o`: the two lengths of each such pair add up to one. -/
theorem settle_star [Fintype V] [DecidableEq V] (hM : ∀ i, 0 ≤ M i ∧ M i ≤ 1)
    {ℓ : V × Bool → V × Bool → ℚ} (hℓ : Lengths M ℓ) (o : V) :
    ∃ ℓ', Lengths M ℓ' ∧ (∀ u v, ℓ' u v ≤ ℓ u v) ∧
      ∀ v, ℓ' (o, true) v + ℓ' (o, true) (flip v) = 1 := by
  have h0 : ∀ u v, 0 ≤ ℓ u v := fun u v => (abs_nonneg _).trans (hℓ.low u v)
  obtain ⟨h, hh⟩ := exists_shortest h0 (o, true)
  have hlip : ∀ u v, |h u - h v| ≤ ℓ u v := by
    intro u v
    have h1 := (hh v).2 _ ((hh u).1.snoc v)
    have h2 := (hh u).2 _ ((hh v).1.snoc u)
    rw [hℓ.symm v u] at h2
    rw [abs_le]; constructor <;> linarith
  have ho : h (o, true) = 0 :=
    le_antisymm ((hh _).2 _ (.nil _)) ((hh _).1.nonneg h0)
  have ho' : 1 ≤ h (o, false) := hℓ.odd (o, true) _ (hh (o, false)).1
  let f : V × Bool → ℚ := fun u => settle (M o) (signedShare M u) (h u) (h (flip u))
  have fflip : ∀ u, f (flip u) = 1 - f u := by
    intro u
    simp only [f, signedShare_flip, flip_flip]
    exact settle_swap (hM o).1 (hM o).2 (signedShare_mem hM u).1 (signedShare_mem hM u).2 _ _
  have flip' : ∀ u v, |f u - f v| ≤ ℓ u v := by
    intro u v
    refine settle_lipschitz _ (hℓ.low u v) (hlip u v) ?_
    have := hlip (flip u) (flip v); rwa [hℓ.flips] at this
  have fo : f (o, true) = 0 := by
    simp only [f, ho, signedShare, ite_true]
    exact settle_start (hM o).1 (hM o).2 ho'
  have fo' : f (o, false) = 1 := by
    have := fflip (o, true); rw [fo] at this; simpa [flip] using this
  have flow : ∀ u, |signedShare M u - M o| ≤ f u := fun u => le_settle _ _ _ _
  have f0 : ∀ u, 0 ≤ f u := fun u => (abs_nonneg _).trans (flow u)
  have f1 : ∀ u, f u ≤ 1 := fun u => by have := f0 (flip u); rw [fflip] at this; linarith
  let ℓ' : V × Bool → V × Bool → ℚ := fun u v =>
    if u.1 = o then (if u.2 then f v else 1 - f v)
    else if v.1 = o then (if v.2 then f u else 1 - f u) else ℓ u v
  have cases_o : ∀ u : V × Bool, u.1 = o → u = (o, true) ∨ u = (o, false) := by
    rintro ⟨i, b⟩ rfl; cases b <;> simp
  have e1 : ∀ v, ℓ' (o, true) v = f v := fun v => by simp [ℓ']
  have e2 : ∀ v, ℓ' (o, false) v = 1 - f v := fun v => by simp [ℓ']
  have e3 : ∀ u, ℓ' u (o, true) = f u := by
    intro u
    by_cases hu : u.1 = o
    · rcases cases_o u hu with rfl | rfl
      · rw [e1]
      · rw [e2, fo, fo', sub_zero]
    · simp [ℓ', hu]
  have e4 : ∀ u, ℓ' u (o, false) = 1 - f u := by
    intro u
    by_cases hu : u.1 = o
    · rcases cases_o u hu with rfl | rfl
      · rw [e1, fo, fo', sub_zero]
      · rw [e2]
    · simp [ℓ', hu]
  have e5 : ∀ u v, u.1 ≠ o → v.1 ≠ o → ℓ' u v = ℓ u v := fun u v hu hv => by simp [ℓ', hu, hv]
  -- every pair is of one of these kinds
  have split : ∀ (Q : V × Bool → V × Bool → Prop), (∀ v, Q (o, true) v) → (∀ v, Q (o, false) v) →
      (∀ u, Q u (o, true)) → (∀ u, Q u (o, false)) → (∀ u v, u.1 ≠ o → v.1 ≠ o → Q u v) →
      ∀ u v, Q u v := by
    intro Q q1 q2 q3 q4 q5 u v
    by_cases hu : u.1 = o
    · rcases cases_o u hu with rfl | rfl <;> [exact q1 v; exact q2 v]
    · by_cases hv : v.1 = o
      · rcases cases_o v hv with rfl | rfl <;> [exact q3 u; exact q4 u]
      · exact q5 u v hu hv
  have flip_t : flip (o, true) = (o, false) := rfl
  have flip_f : flip (o, false) = (o, true) := rfl
  have flip2 : ∀ u v, |f u - f v| ≤ ℓ' u v := by
    apply split
    · intro v; rw [e1, fo, zero_sub, abs_neg, abs_of_nonneg (f0 v)]
    · intro v; rw [e2, fo', abs_of_nonneg (by linarith [f1 v])]
    · intro u; rw [e3, fo, sub_zero, abs_of_nonneg (f0 u)]
    · intro u; rw [e4, fo', abs_sub_comm, abs_of_nonneg (by linarith [f1 u])]
    · intro u v hu hv; rw [e5 u v hu hv]; exact flip' u v
  have walks : ∀ u v c, WalkLen ℓ' u v c →
      WalkLen ℓ u v c ∨ f u + f v ≤ c ∨ (1 - f u) + (1 - f v) ≤ c := by
    intro u v c hw
    have lipw : ∀ u v c, WalkLen ℓ' u v c → |f u - f v| ≤ c := by
      intro u v c hw
      induction hw with
      | nil u => simp
      | cons a b w c _ ih => exact (abs_sub_le _ (f b) _).trans (add_le_add (flip2 a b) ih)
    induction hw with
    | nil u => left; exact .nil u
    | cons a b w c hw ih =>
      have hl := abs_le.1 (lipw _ _ _ hw)
      have hab := abs_le.1 (flip2 a b)
      by_cases ha : a.1 = o
      · rcases cases_o a ha with rfl | rfl
        · right; left; rw [e1, fo]; linarith
        · right; right; rw [e2, fo']; linarith
      · by_cases hb : b.1 = o
        · rcases cases_o b hb with rfl | rfl
          · right; left; rw [e3]; rw [fo] at hl; linarith
          · right; right; rw [e4]; rw [fo'] at hl; linarith
        · rcases ih with ih | ih | ih
          · left; rw [e5 a b ha hb]; exact .cons _ _ _ _ ih
          · right; left; linarith
          · right; right; linarith
  refine ⟨ℓ', ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply split
    · intro v; rw [e1, e3]
    · intro v; rw [e2, e4]
    · intro v; rw [e1, e3]
    · intro v; rw [e2, e4]
    · intro u v hu hv; rw [e5 u v hu hv, e5 v u hv hu, hℓ.symm]
  · apply split
    · intro v; rw [flip_t, e1, e2, fflip]; ring
    · intro v; rw [flip_f, e1, e2, fflip]
    · intro v; rw [flip_t, e3, e4, fflip]; ring
    · intro v; rw [flip_f, e3, e4, fflip]
    · intro u v hu hv; rw [e5 u v hu hv, e5 (flip u) (flip v) hu hv, hℓ.flips]
  · have st : signedShare M (o, true) = M o := by simp [signedShare]
    have sf : signedShare M (o, false) = 1 - M o := by simp [signedShare]
    have low2 : ∀ u, |1 - M o - signedShare M u| ≤ 1 - f u := by
      intro u
      have := flow (flip u)
      rw [fflip, signedShare_flip] at this
      rwa [show 1 - M o - signedShare M u = 1 - signedShare M u - M o by ring]
    apply split
    · intro v; rw [e1, st, abs_sub_comm]; exact flow v
    · intro v; rw [e2, sf]; exact low2 v
    · intro v; rw [e3, st]; exact flow v
    · intro v; rw [e4, sf, abs_sub_comm]; exact low2 v
    · intro u v hu hv; rw [e5 u v hu hv]; exact hℓ.low u v
  · intro u c hc
    rcases walks _ _ _ hc with h | h | h
    · exact hℓ.odd u c h
    · rw [fflip] at h; linarith
    · rw [fflip] at h; linarith
  · apply split
    · intro v; rw [e1]; have := abs_le.1 (flip' (o, true) v); rw [fo] at this; linarith
    · intro v; rw [e2]; have := abs_le.1 (flip' (o, false) v); rw [fo'] at this; linarith
    · intro v; rw [e3]; have := abs_le.1 (flip' v (o, true)); rw [fo] at this; linarith
    · intro v; rw [e4]; have := abs_le.1 (flip' v (o, false)); rw [fo'] at this; linarith
    · intro u v hu hv; rw [e5 u v hu hv]
  · intro v; rw [e1, e1, fflip]; ring

theorem Lengths.nonneg {ℓ : V × Bool → V × Bool → ℚ} (h : Lengths M ℓ) (u v : V × Bool) :
    0 ≤ ℓ u v := (abs_nonneg _).trans (h.low u v)

theorem Lengths.pair {ℓ : V × Bool → V × Bool → ℚ} (h : Lengths M ℓ) (u v : V × Bool) :
    1 ≤ ℓ u v + ℓ u (flip v) := by
  have h1 := h.odd u _ (.cons _ v _ _ (.cons _ (flip u) _ _ (.nil _)))
  rw [add_zero, ← h.flips v, flip_flip, h.symm (flip v)] at h1
  exact h1

theorem Lengths.triangle {ℓ : V × Bool → V × Bool → ℚ} (h : Lengths M ℓ) (u v w : V × Bool) :
    1 ≤ ℓ u v + ℓ v w + ℓ w (flip u) := by
  have h1 := h.odd u _ (.cons _ v _ _ (.cons _ w _ _ (.cons _ (flip u) _ _ (.nil _))))
  linarith

/-- Differences for all pairs of variables that fit together on every triple. -/
structure Complete (M : V → ℚ) (p : V → V → ℚ) : Prop where
  self : ∀ i, p i i = 0
  symm : ∀ i j, p i j = p j i
  fits : ∀ i j k, Fits (M i) (M j) (M k) (p i j) (p i k) (p j k)

/-- **Completion.** Lengths can be lowered to differences for all pairs at once. -/
theorem exists_complete [Fintype V] [DecidableEq V] (hM : ∀ i, 0 ≤ M i ∧ M i ≤ 1)
    {ℓ : V × Bool → V × Bool → ℚ} (hℓ : Lengths M ℓ) :
    ∃ p, Complete M p ∧ ∀ i j, p i j ≤ ℓ (i, true) (j, true) ∧ 1 - p i j ≤ ℓ (i, true) (j, false) := by
  have h : ∀ S : Finset V, ∃ L, Lengths M L ∧ (∀ u v, L u v ≤ ℓ u v) ∧
      ∀ o ∈ S, ∀ v, L (o, true) v + L (o, true) (flip v) = 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨ℓ, hℓ, fun _ _ => le_rfl, fun o ho => absurd ho (Finset.notMem_empty o)⟩
    | insert o S _ ih =>
      obtain ⟨L, h1, h2, h3⟩ := ih
      obtain ⟨L', g1, g2, g3⟩ := settle_star hM h1 o
      refine ⟨L', g1, fun u v => (g2 u v).trans (h2 u v), fun o' ho' v => ?_⟩
      rcases Finset.mem_insert.1 ho' with rfl | ho'
      · exact g3 v
      · refine le_antisymm ?_ (g1.pair _ _)
        rw [← h3 o' ho' v]; exact add_le_add (g2 _ _) (g2 _ _)
  obtain ⟨L, h1, h2, h3⟩ := h univ
  have hs : ∀ i j, L (i, true) (j, false) = 1 - L (i, true) (j, true) := fun i j => by
    have := h3 i (mem_univ i) (j, true); simp only [flip, Bool.not_true] at this; linarith
  have hs' : ∀ i j, L (i, false) (j, true) = 1 - L (i, true) (j, true) := fun i j => by
    rw [← hs]; exact h1.flips (i, true) (j, false)
  have st : ∀ i, signedShare M (i, true) = M i := fun i => by simp [signedShare]
  have sf : ∀ i, signedShare M (i, false) = 1 - M i := fun i => by simp [signedShare]
  have low1 : ∀ i j, |M i - M j| ≤ L (i, true) (j, true) := fun i j => by
    have := h1.low (i, true) (j, true); rwa [st, st] at this
  have low2 : ∀ i j, L (i, true) (j, true) ≤ 1 - |M i + M j - 1| := fun i j => by
    have := h1.low (i, true) (j, false)
    rw [st, sf, hs, show M i - (1 - M j) = M i + M j - 1 by ring] at this; linarith
  refine ⟨fun i j => L (i, true) (j, true), ⟨?_, fun i j => h1.symm _ _, ?_⟩, fun i j => ⟨h2 _ _, ?_⟩⟩
  · intro i
    have e1 := h1.odd (i, true) _ (.cons _ (i, false) _ _ (.nil _))
    rw [hs] at e1
    have e2 := h1.nonneg (i, true) (i, true)
    linarith
  · intro i j k
    refine ⟨low1 i j, low2 i j, low1 i k, low2 i k, low1 j k, low2 j k, ?_, ?_, ?_, ?_⟩
    · have := h1.triangle (i, true) (k, true) (j, true)
      simp only [flip, Bool.not_true, hs] at this
      rw [h1.symm (k, true) (j, true), h1.symm (j, true) (i, true)] at this; linarith
    · have := h1.triangle (i, true) (j, true) (k, true)
      simp only [flip, Bool.not_true] at this
      rw [h1.symm (k, true) (i, false), hs' i k] at this; linarith
    · have := h1.triangle (j, true) (i, true) (k, true)
      simp only [flip, Bool.not_true] at this
      rw [h1.symm (k, true) (j, false), hs' j k, h1.symm (j, true) (i, true)] at this; linarith
    · have := h1.triangle (i, true) (j, false) (k, true)
      simp only [flip, Bool.not_true] at this
      rw [h1.symm (k, true) (i, false), hs' i k, hs' j k, hs i j] at this; linarith
  · rw [← hs]; exact h2 _ _

end Lengths

end CommonAccount

#print axioms CommonAccount.unmeetable_lower_bound
#print axioms CommonAccount.breakAccount_spec
#print axioms CommonAccount.fan_exact
#print axioms CommonAccount.cycle_distance
#print axioms CommonAccount.cycle_distance_eq_greatest
#print axioms CommonAccount.cycle_distance_zero_iff
#print axioms CommonAccount.solveCycle_correct
#print axioms CommonAccount.exists_complete
