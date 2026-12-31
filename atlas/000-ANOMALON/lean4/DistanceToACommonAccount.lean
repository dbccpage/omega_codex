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

/-- A family of demands on pairs of which no assignment meets more than `m`. The total probability
of the demands under a table bounds the distance from below, for any finite set of values. -/
theorem demand_lower_bound {G : SimpleGraph V} {P : Table V X} (hP : IsTable G P)
    {ι : Type} [Fintype ι] (e : ι → V × V) (he : ∀ k, G.Adj (e k).1 (e k).2)
    (R : ι → X → X → Prop) [∀ k a b, Decidable (R k a b)]
    {m : ℕ} (hR : ∀ x : V → X, (univ.filter fun k => R k (x (e k).1) (x (e k).2)).card ≤ m)
    {μ : (V → X) → ℚ} (hμ : IsAccount μ) :
    (∑ k, ∑ a, ∑ b, if R k a b then P (e k).1 (e k).2 a b else 0) - m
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
      ≤ (m : ℚ) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ x, (m : ℚ) * μ x := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hR x) (hμ.nonneg x)
      _ = _ := by rw [← Finset.mul_sum, hμ.total, mul_one]
  have h4 := Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset ι)) => h1 k
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h2] at h4
  linarith

/-- The case of demands that no assignment meets in full. -/
theorem unmeetable_lower_bound {G : SimpleGraph V} {P : Table V X} (hP : IsTable G P)
    {ι : Type} [Fintype ι] (e : ι → V × V) (he : ∀ k, G.Adj (e k).1 (e k).2)
    (R : ι → X → X → Prop) [∀ k a b, Decidable (R k a b)]
    (hR : ∀ x : V → X, ∃ k, ¬ R k (x (e k).1) (x (e k).2))
    {μ : (V → X) → ℚ} (hμ : IsAccount μ) :
    (∑ k, ∑ a, ∑ b, if R k a b then P (e k).1 (e k).2 a b else 0) - (Fintype.card ι - 1)
      ≤ Fintype.card ι * tableDist G P (tableOf μ) := by
  obtain ⟨x₀⟩ : Nonempty (V → X) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hμ.total; simp at this
  obtain ⟨k₀, _⟩ := hR x₀
  have hc : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨k₀⟩
  have h := demand_lower_bound hP e he R (m := Fintype.card ι - 1) (fun x => by
    obtain ⟨k, hk⟩ := hR x
    have : (univ.filter fun k => R k (x (e k).1) (x (e k).2)).card < Fintype.card ι := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => by
        simpa [hk] using h (mem_univ k)⟩
    omega) hμ
  rwa [Nat.cast_sub hc, Nat.cast_one] at h

/-- What an account says about the variables `c i`, for any choice `c` of variables. -/
def restrict {W : Type} [Fintype W] [DecidableEq W] (c : W → V) (μ : (V → X) → ℚ) : (W → X) → ℚ :=
  fun y => ∑ x, if (fun i => x (c i)) = y then μ x else 0

theorem isAccount_restrict {W : Type} [Fintype W] [DecidableEq W] (c : W → V)
    {μ : (V → X) → ℚ} (hμ : IsAccount μ) : IsAccount (restrict c μ) := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hμ.nonneg x; exact le_rfl], ?_⟩
  unfold restrict
  rw [Finset.sum_comm, ← hμ.total]
  exact Finset.sum_congr rfl fun x _ => by simp

theorem tableOf_restrict {W : Type} [Fintype W] [DecidableEq W] (c : W → V)
    (μ : (V → X) → ℚ) (i j : W) : tableOf (restrict c μ) i j = tableOf μ (c i) (c j) := by
  funext a b
  unfold tableOf restrict
  calc _ = ∑ y : W → X, ∑ x, (if (fun i => x (c i)) = y then
            (if x (c i) = a ∧ x (c j) = b then μ x else 0) else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs with h
          · refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs with h1 h2 h2
            · rfl
            · exact absurd ⟨(congrFun h1 i).trans h.1, (congrFun h1 j).trans h.2⟩ h2
            · rfl
          · refine (Finset.sum_eq_zero fun x _ => ?_).symm
            split_ifs with h1 h2
            · exact absurd ⟨(congrFun h1 i).symm.trans h2.1, (congrFun h1 j).symm.trans h2.2⟩ h
            · rfl
            · rfl
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => by simp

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

open Finset


/-! ## 9. Closed walks and cycles of a graph -/

section Walks

theorem WalkLen.toFun {V : Type} {ℓ : V × Bool → V × Bool → ℚ} {u v : V × Bool} {c : ℚ}
    (h : WalkLen ℓ u v c) : ∃ (m : ℕ) (x : ℕ → V × Bool), x 0 = u ∧ x m = v ∧
      c = ∑ i ∈ range m, ℓ (x i) (x (i + 1)) := by
  induction h with
  | nil u => exact ⟨0, fun _ => u, rfl, rfl, by simp⟩
  | cons a b w c _ ih =>
    obtain ⟨m, x, h0, h1, h2⟩ := ih
    refine ⟨m + 1, fun i => if i = 0 then a else x (i - 1), by simp, by simp [h1], ?_⟩
    rw [Finset.sum_range_succ']
    simp [h0, h2, add_comm]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The table that a cycle of `G` sees. -/
def pull {W : Type} {X : Type} (c : W → V) (P : Table V X) : Table W X := fun i j => P (c i) (c j)

/-- The cycle conditions of all cycles of `G`, relaxed by `d` on each edge. -/
def CyclesWithin (G : SimpleGraph V) (P : Table V Bool) (d : ℚ) : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (c : SimpleGraph.Copy (SimpleGraph.cycleGraph n) G)
    (s : Fin n → Bool), OddSigns s → excess (pull c P) s ≤ d

theorem isTable_pull {W : Type} {H : SimpleGraph W} {G : SimpleGraph V} {P : Table V Bool}
    (hP : IsTable G P) (c : H →g G) : IsTable H (pull c P) :=
  ⟨fun i j h => hP.nonneg _ _ (c.map_adj h), fun i j h => hP.total _ _ (c.map_adj h),
    fun i j h => hP.symm _ _ (c.map_adj h)⟩

theorem consistent_pull {W : Type} {H : SimpleGraph W} {G : SimpleGraph V} {P : Table V Bool}
    (hC : Consistent G P) (c : H →g G) : Consistent H (pull c P) :=
  fun _ _ _ h h' => hC _ _ _ (c.map_adj h) (c.map_adj h')

open Classical in
/-- Lengths from a table: the violation plus `d` on edges, one on pairs without an edge. -/
noncomputable def edgeLength (G : SimpleGraph V) (P : Table V Bool) (d : ℚ) :
    V × Bool → V × Bool → ℚ := fun u v =>
  if u.1 = v.1 then (if u.2 = v.2 then 0 else 1)
  else if G.Adj u.1 v.1 then miss (P u.1 v.1) (u.2 == v.2) + d else 1

variable {G : SimpleGraph V} {P : Table V Bool} {d : ℚ}

theorem edgeLength_nonneg (hP : IsTable G P) (hd : 0 ≤ d) (u v : V × Bool) :
    0 ≤ edgeLength G P d u v := by
  unfold edgeLength
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact zero_le_one
  · exact add_nonneg (miss_nonneg (hP.nonneg _ _ h3) _) hd
  · exact zero_le_one

/-- A closed walk that ends at the opposite value has length at least one. The proof cuts the walk
at a repeated variable until it is a cycle of the graph. -/
theorem edgeLength_odd (hP : IsTable G P) (hd : 0 ≤ d) (hcyc : CyclesWithin G P d) :
    ∀ (m : ℕ) (x : ℕ → V × Bool), x m = flip (x 0) →
      1 ≤ ∑ i ∈ range m, edgeLength G P d (x i) (x (i + 1)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x hx
  have h0 := edgeLength_nonneg (G := G) (P := P) hP hd
  by_cases hrep : ∃ i j, i < j ∧ j ≤ m ∧ ¬(i = 0 ∧ j = m) ∧ (x i).1 = (x j).1
  · obtain ⟨i, j, hij, hjm, hne, hv⟩ := hrep
    by_cases hs : (x i).2 = (x j).2
    · -- the walk returns to the same signed variable: drop the detour
      have he : x i = x j := Prod.ext hv hs
      let y : ℕ → V × Bool := fun t => if t ≤ i then x t else x (t + (j - i))
      have hy : y (m - (j - i)) = flip (y 0) := by
        simp only [y, Nat.zero_le, ite_true]
        rw [← hx]
        split_ifs with h
        · have h1 : m - (j - i) = i := by omega
          have h2 : j = m := by omega
          rw [h1, he, h2]
        · congr 1; omega
      refine (ih _ (by omega) y hy).trans ?_
      have hm : m = i + ((j - i) + (m - j)) := by omega
      have hm' : m - (j - i) = i + (m - j) := by omega
      rw [hm', Finset.sum_range_add]
      conv_rhs => rw [hm, Finset.sum_range_add, Finset.sum_range_add]
      have e1 : ∑ t ∈ range i, edgeLength G P d (y t) (y (t + 1))
          = ∑ t ∈ range i, edgeLength G P d (x t) (x (t + 1)) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have := Finset.mem_range.1 ht
        simp only [y, show t ≤ i by omega, show t + 1 ≤ i by omega, ite_true]
      have e2 : ∑ t ∈ range (m - j), edgeLength G P d (y (i + t)) (y (i + t + 1))
          = ∑ t ∈ range (m - j), edgeLength G P d (x (i + (j - i + t))) (x (i + (j - i + t) + 1)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have e3 : y (i + t + 1) = x (i + (j - i + t) + 1) := by
          simp only [y, show ¬ (i + t + 1 ≤ i) by omega, ite_false]; congr 1; omega
        have e4 : y (i + t) = x (i + (j - i + t)) := by
          by_cases ht : t = 0
          · subst ht; simp only [y, add_zero, le_refl, ite_true, he]; congr 1; omega
          · simp only [y, show ¬ (i + t ≤ i) by omega, ite_false]; congr 1; omega
        rw [e3, e4]
      rw [e1, e2]
      have : 0 ≤ ∑ t ∈ range (j - i), edgeLength G P d (x (i + t)) (x (i + t + 1)) :=
        Finset.sum_nonneg fun t _ => h0 _ _
      linarith
    · -- the walk meets the opposite value: keep only the part in between
      have he : x j = flip (x i) := by
        refine Prod.ext hv.symm ?_
        simp only [flip_snd]
        revert hs; cases (x i).2 <;> cases (x j).2 <;> decide
      have h1 := ih (j - i) (by omega) (fun t => x (i + t)) (by
        simp only [add_zero]; rw [← he]; congr 1; omega)
      refine h1.trans ?_
      have hm : m = i + ((j - i) + (m - j)) := by omega
      conv_rhs => rw [hm, Finset.sum_range_add, Finset.sum_range_add]
      have h2 : 0 ≤ ∑ t ∈ range i, edgeLength G P d (x t) (x (t + 1)) :=
        Finset.sum_nonneg fun t _ => h0 _ _
      have h3 : 0 ≤ ∑ t ∈ range (m - j),
          edgeLength G P d (x (i + (j - i + t))) (x (i + (j - i + t) + 1)) :=
        Finset.sum_nonneg fun t _ => h0 _ _
      simp only [← add_assoc] at h3 ⊢
      linarith
  · have hinj : ∀ i j, i < j → j ≤ m → ¬(i = 0 ∧ j = m) → (x i).1 ≠ (x j).1 :=
      fun i j h1 h2 h3 h4 => hrep ⟨i, j, h1, h2, h3, h4⟩
    have hx1 : (x m).1 = (x 0).1 := by rw [hx]; rfl
    by_cases hadj : ∀ i < m, m ≠ 1 → G.Adj (x i).1 (x (i + 1)).1
    · rcases Nat.lt_or_ge m 3 with hm | hm
      · interval_cases m
        · exact absurd hx.symm (flip_ne _)
        · simp only [Finset.sum_range_one, zero_add, hx]
          simp [edgeLength, flip]
        · have ha := hadj 0 (by norm_num) (by norm_num)
          have hb := hadj 1 (by norm_num) (by norm_num)
          simp only [zero_add, Nat.reduceAdd, hx1] at ha hb
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp only [zero_add, Nat.reduceAdd, hx]
          unfold edgeLength
          simp only [flip_fst, flip_snd, ha.ne, ha.ne', ha, hb, ite_true, ite_false]
          have h1 : miss (P (x 1).1 (x 0).1) ((x 1).2 == !(x 0).2)
              = miss (P (x 0).1 (x 1).1) (!((x 0).2 == (x 1).2)) := by
            have hs := hP.symm _ _ ha
            unfold miss
            cases (x 0).2 <;> cases (x 1).2 <;> simp [hs] <;> ring
          have h2 := miss_add (hP.total _ _ ha)
          rw [h1]
          cases ((x 0).2 == (x 1).2) <;> simp only [Bool.not_true, Bool.not_false] <;> linarith
      · haveI : NeZero m := ⟨by omega⟩
        let c : Fin m → V := fun i => (x i.val).1
        have hci : Function.Injective c := by
          intro i j h
          by_contra hne
          have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
          have hi := i.2; have hj := j.2
          rcases Nat.lt_or_gt_of_ne hne' with h1 | h1
          · exact hinj _ _ h1 hj.le (by omega) h
          · exact hinj _ _ h1 hi.le (by omega) h.symm
        have hstep : ∀ i : Fin m, c (i + 1) = (x (i.val + 1)).1 := by
          intro i
          rcases next_val hm i with ⟨_, h2⟩ | ⟨h1, h2⟩
          · simp only [c, h2]
          · simp only [c, h2]; rw [h1, hx1]
        have hca : ∀ i : Fin m, G.Adj (c i) (c (i + 1)) := by
          intro i; rw [hstep]; exact hadj i.val i.2 (by omega)
        let f : SimpleGraph.cycleGraph m →g G := ⟨c, by
          intro i j h
          rcases eq_next_of_adj hm h with h | h
          · subst h; exact hca i
          · subst h; exact (hca j).symm⟩
        let C : SimpleGraph.Copy (SimpleGraph.cycleGraph m) G := ⟨f, hci⟩
        let s : Fin m → Bool := fun i => (x i.val).2 == (x (i.val + 1)).2
        have hs : OddSigns s := by
          unfold OddSigns
          simp only [s, spin_beq]
          rw [Fin.prod_univ_eq_prod_range fun i => spin (x i).2 * spin (x (i + 1)).2]
          have : ∀ k, ∏ i ∈ range k, spin (x i).2 * spin (x (i + 1)).2
              = spin (x 0).2 * spin (x k).2 := by
            intro k
            induction k with
            | zero => simp [spin_mul_self]
            | succ k ih =>
              rw [Finset.prod_range_succ, ih]
              have := spin_mul_self (x k).2
              linear_combination spin (x 0).2 * spin (x (k + 1)).2 * this
          rw [this, hx, flip_snd, spin_not, mul_neg, spin_mul_self]
        have h1 : excess (pull (⇑f) P) s ≤ d := hcyc m hm C s hs
        rw [excess_eq hm (isTable_pull hP f), div_le_iff₀ (Nat.cast_pos.2 (by omega))] at h1
        have h2 : ∑ i ∈ range m, edgeLength G P d (x i) (x (i + 1))
            = ∑ i : Fin m, (miss (pull C P i (i + 1)) (s i) + d) := by
          rw [← Fin.sum_univ_eq_sum_range fun i => edgeLength G P d (x i) (x (i + 1))]
          refine Finset.sum_congr rfl fun i _ => ?_
          have ha := hadj i.val i.2 (by omega)
          unfold edgeLength
          rw [ite_eq_right ha.ne, ite_eq_left ha]
          have : pull C P i (i + 1) = P (x i.val).1 (x (i.val + 1)).1 := by
            change P (c i) (c (i + 1)) = _; rw [hstep]
          rw [this]
        rw [h2, Finset.sum_add_distrib]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h3 : ∑ i : Fin m, miss (pull C P i (i + 1)) (s i)
          = ∑ i : Fin m, miss (pull (⇑f) P i (i + 1)) (s i) := rfl
        rw [h3]
        linarith
    · push Not at hadj
      obtain ⟨i, hi, hm1, hna⟩ := hadj
      have h1 : edgeLength G P d (x i) (x (i + 1)) = 1 := by
        unfold edgeLength
        rw [ite_eq_right (hinj i (i + 1) (by omega) (by omega) (by omega)), ite_eq_right hna]
      rw [← h1]
      exact Finset.single_le_sum (f := fun i => edgeLength G P d (x i) (x (i + 1)))
        (fun _ _ => h0 _ _) (Finset.mem_range.2 hi)

open Classical in
/-- The probability that a variable has the value `true`; `1/2` for a variable on no edge. -/
noncomputable def varShare (G : SimpleGraph V) (P : Table V Bool) (i : V) : ℚ :=
  if h : ∃ j, G.Adj i j then ∑ b, P i h.choose true b else 1 / 2

theorem varShare_eq (hC : Consistent G P) {i j : V} (h : G.Adj i j) :
    ∑ b, P i j true b = varShare G P i := by
  have h' : ∃ j, G.Adj i j := ⟨j, h⟩
  unfold varShare
  rw [dite_eq_left h']
  exact hC _ _ _ h h'.choose_spec true

theorem varShare_mem (hP : IsTable G P) (i : V) : 0 ≤ varShare G P i ∧ varShare G P i ≤ 1 := by
  unfold varShare
  split_ifs with h
  · have h0 := hP.nonneg _ _ h.choose_spec
    have h1 := hP.total _ _ h.choose_spec
    simp only [Fintype.sum_bool] at h1 ⊢
    have a := h0 true true; have b := h0 true false; have c := h0 false true
    have e := h0 false false
    constructor <;> linarith
  · norm_num

theorem edge_eq_pairTable (hP : IsTable G P) (hC : Consistent G P) {i j : V} (h : G.Adj i j) :
    P i j = pairTable (varShare G P i) (varShare G P j) (miss (P i j) true) := by
  have h1 := eq_pairTable (hP.total _ _ h)
  rw [varShare_eq hC h] at h1
  rw [show ∑ a, P i j a true = varShare G P j by
    rw [← varShare_eq hC h.symm]; exact Finset.sum_congr rfl fun a _ => (hP.symm _ _ h _ _).symm] at h1
  exact h1

theorem lengths_edgeLength (hP : IsTable G P) (hC : Consistent G P) (hd : 0 ≤ d)
    (hcyc : CyclesWithin G P d) : Lengths (varShare G P) (edgeLength G P d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩
    unfold edgeLength
    by_cases h : i = j
    · subst h; simp [eq_comm]
    · by_cases ha : G.Adj i j
      · simp only [h, Ne.symm h, ha, ha.symm, ite_true, ite_false]
        have hs := hP.symm _ _ ha
        unfold miss
        cases a <;> cases b <;> simp [hs] <;> ring
      · have ha' : ¬ G.Adj j i := fun h' => ha h'.symm
        simp [h, Ne.symm h, ha, ha']
  · rintro ⟨i, a⟩ ⟨j, b⟩
    simp only [edgeLength, flip]
    cases a <;> cases b <;> simp <;> congr!
  · rintro ⟨i, a⟩ ⟨j, b⟩
    obtain ⟨i0, i1⟩ := varShare_mem hP i
    obtain ⟨j0, j1⟩ := varShare_mem hP j
    unfold edgeLength
    by_cases h : i = j
    · subst h
      cases a <;> cases b <;> simp [signedShare, abs_le] <;> constructor <;> linarith
    · by_cases ha : G.Adj i j
      · simp only [h, ha, ite_true, ite_false]
        have e1 := varShare_eq hC ha
        have e2 := varShare_eq hC ha.symm
        have hs := hP.symm _ _ ha
        have h0 := hP.nonneg _ _ ha
        have ht := hP.total _ _ ha
        simp only [Fintype.sum_bool, hs] at e1 e2 ht
        have h1 := h0 true true; have h2 := h0 true false; have h3 := h0 false true
        have h4 := h0 false false
        cases a <;> cases b <;> simp [signedShare, miss, abs_le] <;> constructor <;> linarith
      · simp only [h, ha, ite_false]
        cases a <;> cases b <;> simp [signedShare, abs_le] <;> constructor <;> linarith
  · intro u c hc
    obtain ⟨m, x, h0, h1, rfl⟩ := hc.toFun
    exact edgeLength_odd hP hd hcyc m x (by rw [h0, h1])

theorem tv_pairTable (a b p q : ℚ) : tv (pairTable a b p) (pairTable a b q) = |p - q| := by
  have h1 : |(a + b - p) / 2 - (a + b - q) / 2| = |p - q| / 2 := by
    rw [show (a + b - p) / 2 - (a + b - q) / 2 = -((p - q) / 2) by ring, abs_neg, abs_div]; norm_num
  have h2 : |(p + a - b) / 2 - (q + a - b) / 2| = |p - q| / 2 := by
    rw [show (p + a - b) / 2 - (q + a - b) / 2 = (p - q) / 2 by ring, abs_div]; norm_num
  have h3 : |(p - a + b) / 2 - (q - a + b) / 2| = |p - q| / 2 := by
    rw [show (p - a + b) / 2 - (q - a + b) / 2 = (p - q) / 2 by ring, abs_div]; norm_num
  have h4 : |1 - (a + b + p) / 2 - (1 - (a + b + q) / 2)| = |p - q| / 2 := by
    rw [show 1 - (a + b + p) / 2 - (1 - (a + b + q) / 2) = -((p - q) / 2) by ring, abs_neg, abs_div]
    norm_num
  simp only [tv, Fintype.sum_bool, pairTable, h1, h2, h3, h4]
  ring

/-- **Repair, for every graph.** If all cycles are within `d`, there are differences for all pairs
of variables that fit on every triple, keep every single distribution, and differ from the table by
at most `d` on each edge. No condition on the graph is needed here. -/
theorem exists_repair (hP : IsTable G P) (hC : Consistent G P) (hd : 0 ≤ d)
    (hcyc : CyclesWithin G P d) :
    ∃ p, Complete (varShare G P) p ∧ ∀ i j, G.Adj i j →
      tv (P i j) (pairTable (varShare G P i) (varShare G P j) (p i j)) ≤ d := by
  obtain ⟨p, h1, h2⟩ := exists_complete (varShare_mem hP) (lengths_edgeLength hP hC hd hcyc)
  refine ⟨p, h1, fun i j h => ?_⟩
  obtain ⟨h3, h4⟩ := h2 i j
  simp only [edgeLength, h.ne, h, ite_true, ite_false] at h3 h4
  have h5 := miss_add (hP.total _ _ h)
  conv_lhs => rw [edge_eq_pairTable hP hC h]
  rw [tv_pairTable, abs_le]
  simp only [beq_self_eq_true, show (true == false) = false from rfl] at h3 h4
  constructor <;> linarith

end Walks

open Finset


/-! ## 10. Graphs without four connected, pairwise touching parts -/

section Minor

variable {V : Type}

/-- The complete graph on `k` vertices is a minor of `G`: there are `k` disjoint connected sets of
vertices with an edge between any two of them. -/
def HasCliqueMinor (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ B : Fin k → Set V, (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

theorem connected_single (G : SimpleGraph V) (v : V) : (G.induce ({v} : Set V)).Connected := by
  haveI : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  refine ⟨?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rw [Set.mem_singleton_iff] at hx hy
  subst hx; subst hy
  exact SimpleGraph.Reachable.refl _

theorem connected_drop_leaf {G : SimpleGraph V} {C : Set V} (hC : (G.induce C).Connected) {y q : V}
    (hy : ∀ x ∈ C, G.Adj y x → x = q) (hq : q ∈ C) (hqy : q ≠ y) :
    (G.induce (C \ {y})).Connected := by
  have h1 : ((G.induce C).induce {v : C | v.1 ≠ y}).Preconnected := by
    refine hC.preconnected.induce_of_degree_eq_one ?_
    rintro ⟨v, hv⟩ hvy
    simp only [ne_eq, Set.mem_setOf_eq, not_not] at hvy
    subst hvy
    rintro ⟨a, ha⟩ h1 ⟨b, hb⟩ h2
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
      at h1 h2
    exact Subtype.ext ((hy a ha h1).trans (hy b hb h2).symm)
  let f : (G.induce C).induce {v : C | v.1 ≠ y} →g G.induce (C \ {y}) :=
    ⟨fun v => ⟨v.1.1, v.1.2, v.2⟩, fun h => h⟩
  have h2 : (G.induce (C \ {y})).Preconnected :=
    h1.map f fun ⟨v, hv, hvy⟩ => ⟨⟨⟨v, hv⟩, hvy⟩, rfl⟩
  haveI : Nonempty ↥(C \ {y}) := ⟨⟨q, hq, hqy⟩⟩
  exact ⟨h2⟩

theorem minor_of_four {G : SimpleGraph V} {S₀ S₁ S₂ S₃ : Set V}
    (c0 : (G.induce S₀).Connected) (c1 : (G.induce S₁).Connected) (c2 : (G.induce S₂).Connected)
    (c3 : (G.induce S₃).Connected) (d01 : Disjoint S₀ S₁) (d02 : Disjoint S₀ S₂)
    (d03 : Disjoint S₀ S₃) (d12 : Disjoint S₁ S₂) (d13 : Disjoint S₁ S₃) (d23 : Disjoint S₂ S₃)
    (a01 : ∃ x ∈ S₀, ∃ y ∈ S₁, G.Adj x y) (a02 : ∃ x ∈ S₀, ∃ y ∈ S₂, G.Adj x y)
    (a03 : ∃ x ∈ S₀, ∃ y ∈ S₃, G.Adj x y) (a12 : ∃ x ∈ S₁, ∃ y ∈ S₂, G.Adj x y)
    (a13 : ∃ x ∈ S₁, ∃ y ∈ S₃, G.Adj x y) (a23 : ∃ x ∈ S₂, ∃ y ∈ S₃, G.Adj x y) :
    HasCliqueMinor G 4 := by
  have sw : ∀ {S T : Set V}, (∃ x ∈ S, ∃ y ∈ T, G.Adj x y) → ∃ x ∈ T, ∃ y ∈ S, G.Adj x y :=
    fun ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, h.symm⟩
  refine ⟨![S₀, S₁, S₂, S₃], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | (apply Disjoint.symm; assumption)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | (apply sw; assumption)

variable [Fintype V] [DecidableEq V]

open Classical in
/-- A connected set spans at least one edge fewer than it has vertices. -/
theorem connected_degree_sum {G : SimpleGraph V} {C : Finset V}
    (hC : (G.induce (C : Set V)).Connected) :
    2 * C.card ≤ ∑ y ∈ C, (C.filter (G.Adj y)).card + 2 := by
  have h1 := hC.card_vert_le_card_edgeSet_add_one
  have h2 := (G.induce (C : Set V)).sum_degrees_eq_twice_card_edges
  have h3 : ∑ v, (G.induce (C : Set V)).degree v = ∑ y ∈ C, (C.filter (G.Adj y)).card := by
    rw [← Finset.sum_coe_sort C]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact Finset.mem_filter.2 ⟨x.2, hx⟩
    · intro x hx
      obtain ⟨hx, ha⟩ := Finset.mem_filter.1 hx
      exact ⟨⟨x, hx⟩, by rw [SimpleGraph.mem_neighborFinset]; exact ha, rfl⟩
  have h4 : Nat.card (G.induce (C : Set V)).edgeSet = (G.induce (C : Set V)).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  have h5 : Nat.card (C : Set V) = C.card := by simp
  omega

open Classical in
/-- Four parts from a part `R` and a set `A` in which every vertex has three neighbours, `R`
counted once. The proof moves vertices from `A` into `R` for as long as this stays true. -/
theorem minor_of_rooted_core (G : SimpleGraph V) : ∀ (k : ℕ) (A R : Finset V), A.card = k →
    A.Nonempty → Disjoint A R → (G.induce (R : Set V)).Connected →
    (∀ v ∈ A, 3 ≤ (A.filter (G.Adj v)).card + if ∃ r ∈ R, G.Adj v r then 1 else 0) →
    HasCliqueMinor G 4 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A R hk hA hdis hR hdeg
  have notR : ∀ {v}, v ∈ A → v ∉ R := fun hv hr => Finset.disjoint_left.1 hdis hv hr
  -- moving a set into `R`
  have absorb : ∀ X : Finset V, X ⊆ A → X.Nonempty → (A \ X).Nonempty →
      (G.induce ((R ∪ X : Finset V) : Set V)).Connected →
      (∀ v ∈ A \ X, 3 ≤ ((A \ X).filter (G.Adj v)).card
        + if ∃ r ∈ R ∪ X, G.Adj v r then 1 else 0) → HasCliqueMinor G 4 := by
    intro X hX hXn hne hcon h
    refine ih (A \ X).card ?_ (A \ X) (R ∪ X) rfl hne ?_ hcon h
    · rw [← hk]; exact Finset.card_lt_card (Finset.sdiff_ssubset hX hXn)
    · rw [Finset.disjoint_union_right]
      exact ⟨hdis.mono_left Finset.sdiff_subset, Finset.sdiff_disjoint⟩
  by_cases hH : ∃ x ∈ A, ∃ r ∈ R, G.Adj x r
  swap
  · -- nothing touches `R`: start again from a vertex of `A`
    obtain ⟨v, hv⟩ := hA
    have h0 : ∀ w ∈ A, 3 ≤ (A.filter (G.Adj w)).card := by
      intro w hw
      have := hdeg w hw
      rwa [ite_eq_right fun h => hH ⟨w, hw, h⟩, add_zero] at this
    refine ih (A.erase v).card ?_ (A.erase v) {v} rfl ?_ ?_ ?_ ?_
    · rw [← hk]; exact Finset.card_erase_lt_of_mem hv
    · obtain ⟨w, hw⟩ := Finset.card_pos.1 (by have := h0 v hv; omega : 0 < (A.filter (G.Adj v)).card)
      obtain ⟨hw, ha⟩ := Finset.mem_filter.1 hw
      exact ⟨w, Finset.mem_erase.2 ⟨ha.ne', hw⟩⟩
    · simp
    · rw [Finset.coe_singleton]; exact connected_single G v
    · intro w hw
      obtain ⟨hwv, hw⟩ := Finset.mem_erase.1 hw
      have h1 := h0 w hw
      rw [Finset.filter_erase]
      by_cases ha : G.Adj w v
      · rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hv, ha⟩), ite_eq_left ⟨v, by simp, ha⟩]
        omega
      · rw [Finset.erase_eq_of_notMem fun h => ha (Finset.mem_filter.1 h).2]; omega
  obtain ⟨x, hx, r₀, hr₀, hxr⟩ := hH
  by_contra hno
  -- a set that cannot be moved leaves a vertex with too few neighbours
  have stuck : ∀ X : Finset V, X ⊆ A → X.Nonempty → (A \ X).Nonempty →
      (G.induce ((R ∪ X : Finset V) : Set V)).Connected → ∃ w ∈ A \ X,
        (∃ c ∈ X, G.Adj w c) ∧ ((A \ X).filter (G.Adj w)).card ≤ 1 := by
    intro X hX hXn hne hcon
    by_contra hc
    refine hno (absorb X hX hXn hne hcon fun v hv => ?_)
    have hvA := (Finset.mem_sdiff.1 hv).1
    by_cases ht : ∃ c ∈ X, G.Adj v c
    · obtain ⟨c, hcX, hac⟩ := ht
      rw [ite_eq_left ⟨c, Finset.mem_union_right _ hcX, hac⟩]
      have : ¬ ((A \ X).filter (G.Adj v)).card ≤ 1 := fun h => hc ⟨v, hv, ⟨c, hcX, hac⟩, h⟩
      omega
    · have h1 : (A \ X).filter (G.Adj v) = A.filter (G.Adj v) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hu => ht ⟨u, hu, h.2⟩⟩, h.2⟩⟩
      have h2 : (∃ r ∈ R ∪ X, G.Adj v r) ↔ ∃ r ∈ R, G.Adj v r := by
        constructor
        · rintro ⟨r, hr, ha⟩
          rcases Finset.mem_union.1 hr with hr | hr
          · exact ⟨r, hr, ha⟩
          · exact absurd ⟨r, hr, ha⟩ ht
        · rintro ⟨r, hr, ha⟩; exact ⟨r, Finset.mem_union_left _ hr, ha⟩
      rw [h1]; simp only [h2]; exact hdeg v hvA
  -- thin vertices touch `R` and have two neighbours in `A`
  let thin : V → Prop := fun z => (∃ r ∈ R, G.Adj z r) ∧ (A.filter (G.Adj z)).card = 2
  have joinR : ∀ C : Finset V, (G.induce (C : Set V)).Connected → (∃ c ∈ C, ∃ r ∈ R, G.Adj c r) →
      (G.induce ((R ∪ C : Finset V) : Set V)).Connected := by
    rintro C hC ⟨c, hc, r, hr, ha⟩
    rw [Finset.coe_union]
    exact SimpleGraph.connected_induce_union hR.preconnected hC.preconnected hr hc ha.symm
  obtain ⟨z, hzA, hz⟩ : ∃ z ∈ A, thin z := by
    have hxd := hdeg x hx
    have hne : (A \ {x}).Nonempty := by
      obtain ⟨w, hw⟩ := Finset.card_pos.1 (by split_ifs at hxd <;> omega :
        0 < (A.filter (G.Adj x)).card)
      obtain ⟨hw, ha⟩ := Finset.mem_filter.1 hw
      exact ⟨w, by simp [hw, ha.ne']⟩
    have hcx : (G.induce (({x} : Finset V) : Set V)).Connected := by
      rw [Finset.coe_singleton]; exact connected_single G x
    obtain ⟨w, hw, ⟨c, hc, hwc⟩, hle⟩ := stuck {x} (by simpa using hx) (by simp) hne
      (joinR {x} hcx ⟨x, by simp, r₀, hr₀, hxr⟩)
    rw [Finset.mem_singleton] at hc
    subst hc
    have hwA := (Finset.mem_sdiff.1 hw).1
    refine ⟨w, hwA, ?_⟩
    have hd := hdeg w hwA
    have h1 : (A \ {c}).filter (G.Adj w) = (A.filter (G.Adj w)).erase c := by
      ext u; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
      tauto
    rw [h1, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hx, hwc⟩)] at hle
    by_cases ht : ∃ r ∈ R, G.Adj w r
    · rw [ite_eq_left ht] at hd; exact ⟨ht, by omega⟩
    · rw [ite_eq_right ht] at hd; omega
  -- a largest connected set of thin vertices that is not all of `A`
  let F : Finset (Finset V) := A.powerset.filter fun C =>
    C.Nonempty ∧ C ≠ A ∧ (∀ c ∈ C, thin c) ∧ (G.induce (C : Set V)).Connected
  have hzF : {z} ∈ F := by
    refine Finset.mem_filter.2 ⟨by simpa using hzA, by simp, ?_, by simpa using hz, ?_⟩
    · intro h
      have h1 : (A.filter (G.Adj z)).card ≤ 1 := by
        rw [← h]; exact (Finset.card_filter_le _ _).trans (by simp)
      have := hz.2; omega
    · rw [Finset.coe_singleton]; exact connected_single G z
  obtain ⟨C, hCF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨_, hzF⟩
  obtain ⟨hCA, ⟨c₀, hc₀⟩, hCne, hCthin, hCcon⟩ := Finset.mem_filter.1 hCF
  rw [Finset.mem_powerset] at hCA
  have hACne : (A \ C).Nonempty :=
    Finset.sdiff_nonempty.2 fun h => hCne (Finset.Subset.antisymm hCA h)
  obtain ⟨r₁, hr₁, hcr₁⟩ := (hCthin c₀ hc₀).1
  obtain ⟨w, hw, ⟨c₁, hc₁, hwc₁⟩, hle⟩ := stuck C hCA ⟨c₀, hc₀⟩ hACne
    (joinR C hCcon ⟨c₀, hc₀, r₁, hr₁, hcr₁⟩)
  obtain ⟨hwA, hwC⟩ := Finset.mem_sdiff.1 hw
  have hsplit : ∀ v, (A.filter (G.Adj v)).card
      = (C.filter (G.Adj v)).card + ((A \ C).filter (G.Adj v)).card := by
    intro v
    rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.union_sdiff_of_subset hCA]
    exact Finset.disjoint_filter_filter Finset.disjoint_sdiff
  -- `w` has two neighbours in `C`
  have htwo : 1 < (C.filter (G.Adj w)).card := by
    have h1 := hsplit w
    by_cases hwt : thin w
    · have h2 : insert w C = A := by
        by_contra hne
        have hins : insert w C ∈ F := by
          refine Finset.mem_filter.2 ⟨?_, by simp, hne, ?_, ?_⟩
          · rw [Finset.mem_powerset]; exact Finset.insert_subset hwA hCA
          · intro c hc
            rcases Finset.mem_insert.1 hc with rfl | hc
            · exact hwt
            · exact hCthin c hc
          · rw [Finset.coe_insert, Set.insert_eq]
            exact SimpleGraph.connected_induce_union (connected_single G w).preconnected
              hCcon.preconnected rfl hc₁ hwc₁
        have := hmax _ hins
        rw [Finset.card_insert_of_notMem hwC] at this
        omega
      have h3 : (A \ C).filter (G.Adj w) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun u hu ha => ?_
        rw [← h2] at hu
        simp only [Finset.mem_sdiff, Finset.mem_insert] at hu
        rcases hu with ⟨rfl | hu, hu'⟩
        · exact G.loopless.irrefl _ ha
        · exact hu' hu
      rw [h3, Finset.card_empty, hwt.2] at h1
      omega
    · have h2 := hdeg w hwA
      have h3 : 3 ≤ (A.filter (G.Adj w)).card := by
        by_cases ht : ∃ r ∈ R, G.Adj w r
        · rw [ite_eq_left ht] at h2
          have : (A.filter (G.Adj w)).card ≠ 2 := fun h => hwt ⟨ht, h⟩
          omega
        · rw [ite_eq_right ht] at h2; omega
      omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.1 htwo
  obtain ⟨hy₁, hwy₁⟩ := Finset.mem_filter.1 hy₁
  obtain ⟨hy₂, hwy₂⟩ := Finset.mem_filter.1 hy₂
  -- only `y₁` and `y₂` have a neighbour outside `C`, and it is `w`
  have hout : ∑ y ∈ C, ((A \ C).filter (G.Adj y)).card ≤ 2 := by
    have h1 := connected_degree_sum hCcon
    have h2 : ∑ y ∈ C, (A.filter (G.Adj y)).card = 2 * C.card := by
      rw [Finset.sum_congr rfl fun c hc => (hCthin c hc).2]; simp [mul_comm]
    rw [Finset.sum_congr rfl fun y _ => hsplit y, Finset.sum_add_distrib] at h2
    omega
  have hmemw : ∀ y, G.Adj w y → w ∈ (A \ C).filter (G.Adj y) := fun y h =>
    Finset.mem_filter.2 ⟨hw, h.symm⟩
  have hy₂' : y₂ ∈ C.erase y₁ := Finset.mem_erase.2 ⟨hy12.symm, hy₂⟩
  rw [← Finset.add_sum_erase C _ hy₁, ← Finset.add_sum_erase _ _ hy₂'] at hout
  have p1 : 1 ≤ ((A \ C).filter (G.Adj y₁)).card := Finset.card_pos.2 ⟨w, hmemw y₁ hwy₁⟩
  have p2 : 1 ≤ ((A \ C).filter (G.Adj y₂)).card := Finset.card_pos.2 ⟨w, hmemw y₂ hwy₂⟩
  have p3 : ∑ y ∈ (C.erase y₁).erase y₂, ((A \ C).filter (G.Adj y)).card = 0 := by omega
  have only : ∀ y ∈ C, ∀ v ∈ A \ C, G.Adj y v → v = w ∧ (y = y₁ ∨ y = y₂) := by
    intro y hy v hv ha
    have hmem : v ∈ (A \ C).filter (G.Adj y) := Finset.mem_filter.2 ⟨hv, ha⟩
    by_cases e1 : y = y₁
    · subst e1
      exact ⟨Finset.card_le_one.1 (by omega) _ hmem _ (hmemw _ hwy₁), Or.inl rfl⟩
    · by_cases e2 : y = y₂
      · subst e2
        exact ⟨Finset.card_le_one.1 (by omega) _ hmem _ (hmemw _ hwy₂), Or.inr rfl⟩
      · have h0 := (Finset.sum_eq_zero_iff.1 p3) y
          (Finset.mem_erase.2 ⟨e2, Finset.mem_erase.2 ⟨e1, hy⟩⟩)
        rw [Finset.card_eq_zero] at h0
        rw [h0] at hmem; exact absurd hmem (Finset.notMem_empty _)
  -- cut `C` at its end `y₁`
  have hdeg1 : (C.filter (G.Adj y₁)).card = 1 := by
    have h1 := hsplit y₁
    rw [(hCthin y₁ hy₁).2] at h1
    omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hdeg1
  have hq' : q ∈ C.filter (G.Adj y₁) := by rw [hq]; simp
  obtain ⟨hqC, hyq⟩ := Finset.mem_filter.1 hq'
  have hrest : (G.induce ((C : Set V) \ {y₁})).Connected := by
    refine connected_drop_leaf hCcon (q := q) ?_ hqC hyq.ne'
    intro x hx ha
    have : x ∈ C.filter (G.Adj y₁) := Finset.mem_filter.2 ⟨hx, ha⟩
    rwa [hq, Finset.mem_singleton] at this
  -- `S` contains `R`, is connected and touches `w`
  have finish : ∀ S : Set V, (R : Set V) ⊆ S → (G.induce S).Connected → w ∉ S →
      (∀ c ∈ C, c ∉ S) → (∃ s ∈ S, G.Adj s w) → HasCliqueMinor G 4 := by
    intro S hRS hS hwS hCS hsw
    obtain ⟨a, ha, haR⟩ := (hCthin y₁ hy₁).1
    obtain ⟨b, hb, hbR⟩ := (hCthin y₂ hy₂).1
    refine minor_of_four hS (connected_single G w) (connected_single G y₁) hrest ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_
    · exact Set.disjoint_singleton_right.2 hwS
    · exact Set.disjoint_singleton_right.2 (hCS _ hy₁)
    · exact Set.disjoint_left.2 fun u hu hu' => hCS u hu'.1 hu
    · rw [Set.disjoint_singleton_right, Set.mem_singleton_iff]
      intro h; exact hwC (h ▸ hy₁)
    · rw [Set.disjoint_singleton_left]; exact fun h => hwC h.1
    · rw [Set.disjoint_singleton_left]; exact fun h => h.2 rfl
    · obtain ⟨s, hs, h⟩ := hsw; exact ⟨s, hs, w, rfl, h⟩
    · exact ⟨a, hRS ha, y₁, rfl, haR.symm⟩
    · exact ⟨b, hRS hb, y₂, ⟨hy₂, hy12.symm⟩, hbR.symm⟩
    · exact ⟨w, rfl, y₁, rfl, hwy₁⟩
    · exact ⟨w, rfl, y₂, ⟨hy₂, hy12.symm⟩, hwy₂⟩
    · exact ⟨y₁, rfl, q, ⟨hqC, hyq.ne'⟩, hyq⟩
  by_cases hwR : ∃ r ∈ R, G.Adj w r
  · obtain ⟨r, hr, ha⟩ := hwR
    exact hno (finish R subset_rfl hR (fun h => notR hwA h) (fun c hc h => notR (hCA hc) h)
      ⟨r, hr, ha.symm⟩)
  · -- `w` has one more neighbour `t`
    have h1 := hdeg w hwA
    rw [ite_eq_right hwR, add_zero, hsplit w] at h1
    have h2 : (C.filter (G.Adj w)).card ≤ 2 := by
      have : C.filter (G.Adj w) ⊆ {y₁, y₂} := by
        intro y hy
        obtain ⟨hy, ha⟩ := Finset.mem_filter.1 hy
        simpa using (only y hy w hw ha.symm).2
      exact (Finset.card_le_card this).trans Finset.card_le_two
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (by omega : ((A \ C).filter (G.Adj w)).card = 1)
    have ht' : t ∈ (A \ C).filter (G.Adj w) := by rw [ht]; simp
    obtain ⟨htAC, hwt⟩ := Finset.mem_filter.1 ht'
    obtain ⟨htA, htC⟩ := Finset.mem_sdiff.1 htAC
    by_cases htR : ∃ r ∈ R, G.Adj t r
    · obtain ⟨r, hr, ha⟩ := htR
      refine hno (finish ({t} ∪ R) Set.subset_union_right
        (SimpleGraph.connected_induce_union (connected_single G t).preconnected hR.preconnected
          rfl hr ha) ?_ ?_ ⟨t, Or.inl rfl, hwt.symm⟩)
      · rintro (h | h)
        · exact hwt.ne h
        · exact notR hwA h
      · rintro c hc (h | h)
        · rw [Set.mem_singleton_iff] at h; subst h; exact htC hc
        · exact notR (hCA hc) h
    · -- move `C` and `w` into `R`
      have hX : insert w C ⊆ A := Finset.insert_subset hwA hCA
      have hcon : (G.induce ((insert w C : Finset V) : Set V)).Connected := by
        rw [Finset.coe_insert, Set.insert_eq]
        exact SimpleGraph.connected_induce_union (connected_single G w).preconnected
          hCcon.preconnected rfl hy₁ hwy₁
      obtain ⟨v, hv, ⟨c, hc, hvc⟩, hle'⟩ := stuck (insert w C) hX (by simp)
        ⟨t, by simp [htA, htC, hwt.ne']⟩
        (joinR _ hcon ⟨c₀, Finset.mem_insert_of_mem hc₀, r₁, hr₁, hcr₁⟩)
      obtain ⟨hvA, hvX⟩ := Finset.mem_sdiff.1 hv
      rw [Finset.mem_insert, not_or] at hvX
      have hvAC : v ∈ A \ C := Finset.mem_sdiff.2 ⟨hvA, hvX.2⟩
      have hvw : G.Adj v w := by
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact hvc
        · exact absurd (only c hc v hvAC hvc.symm).1 hvX.1
      have hvt : v = t := by
        have : v ∈ (A \ C).filter (G.Adj w) := Finset.mem_filter.2 ⟨hvAC, hvw.symm⟩
        rwa [ht, Finset.mem_singleton] at this
      subst hvt
      have h3 := hdeg v hvA
      rw [ite_eq_right htR, add_zero] at h3
      have h4 : (A.filter (G.Adj v)).erase w ⊆ (A \ insert w C).filter (G.Adj v) := by
        intro u hu
        obtain ⟨huw, hu⟩ := Finset.mem_erase.1 hu
        obtain ⟨huA, ha⟩ := Finset.mem_filter.1 hu
        refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨huA, fun h => ?_⟩, ha⟩
        rcases Finset.mem_insert.1 h with h | h
        · exact huw h
        · exact hvX.1 (only u h v hvAC ha.symm).1
      have h5 := Finset.card_le_card h4
      rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hwA, hvw⟩)] at h5
      omega

open Classical in
/-- If every vertex of a nonempty set has three neighbours in it, there are four parts. -/
theorem minor_of_core (G : SimpleGraph V) {A : Finset V} (hA : A.Nonempty)
    (h : ∀ v ∈ A, 3 ≤ (A.filter (G.Adj v)).card) : HasCliqueMinor G 4 := by
  obtain ⟨v, hv⟩ := hA
  refine minor_of_rooted_core G _ (A.erase v) {v} rfl ?_ (by simp) ?_ ?_
  · obtain ⟨w, hw⟩ := Finset.card_pos.1 (by have := h v hv; omega : 0 < (A.filter (G.Adj v)).card)
    obtain ⟨hw, ha⟩ := Finset.mem_filter.1 hw
    exact ⟨w, Finset.mem_erase.2 ⟨ha.ne', hw⟩⟩
  · rw [Finset.coe_singleton]; exact connected_single G v
  · intro w hw
    obtain ⟨_, hw⟩ := Finset.mem_erase.1 hw
    have h1 := h w hw
    rw [Finset.filter_erase]
    by_cases ha : G.Adj w v
    · rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hv, ha⟩), ite_eq_left ⟨v, by simp, ha⟩]
      omega
    · rw [Finset.erase_eq_of_notMem fun h => ha (Finset.mem_filter.1 h).2]; omega

/-- Bypassing a vertex `v` by an edge between two of its neighbours makes no new minor. -/
theorem minor_of_bypass {G H : SimpleGraph V} {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b)
    (hH : ∀ x y, H.Adj x y → x ≠ v ∧ y ≠ v ∧ (G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)))
    {k : ℕ} (hk : 2 ≤ k) (h : HasCliqueMinor H k) : HasCliqueMinor G k := by
  classical
  obtain ⟨B, h1, h2, h3⟩ := h
  have hv : ∀ i, v ∉ B i := by
    intro i hi
    obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by
      by_cases h0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; intro h; have := congrArg Fin.val h; simp at this⟩
      · exact ⟨_, h0⟩
    obtain ⟨x, hx, y, _, hxy⟩ := h3 i j hj
    obtain ⟨p⟩ := (h1 i).preconnected ⟨v, hi⟩ ⟨x, hx⟩
    cases p with
    | nil => exact (hH _ _ hxy).1 rfl
    | cons h _ => exact (hH _ _ h).1 rfl
  let D : Fin k → Set V := fun i => if a ∈ B i then insert v (B i) else B i
  have hBD : ∀ i, B i ⊆ D i := by
    intro i; simp only [D]; split_ifs
    · exact Set.subset_insert _ _
    · exact subset_rfl
  have hDv : ∀ i x, x ∈ D i → x ∈ B i ∨ (x = v ∧ a ∈ B i) := by
    intro i x hx
    simp only [D] at hx
    split_ifs at hx with h
    · rcases hx with rfl | hx
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl hx
    · exact Or.inl hx
  refine ⟨D, ?_, ?_, ?_⟩
  · intro i
    -- every step inside `B i` is a walk inside `D i`
    have step : ∀ x y : B i, (H.induce (B i)).Reachable x y →
        (G.induce (D i)).Reachable ⟨x, hBD i x.2⟩ ⟨y, hBD i y.2⟩ := by
      rintro x y ⟨p⟩
      induction p with
      | nil => exact .refl _
      | @cons x z y hxz _ ih =>
        refine .trans ?_ ih
        obtain ⟨_, _, h | ⟨hx, hz⟩ | ⟨hx, hz⟩⟩ := hH _ _ hxz
        · exact SimpleGraph.Adj.reachable h
        · have hvD : v ∈ D i := by
            have : a ∈ B i := hx ▸ x.2
            simp only [D, this, ite_true]; exact Set.mem_insert _ _
          have e1 : (G.induce (D i)).Adj ⟨x, hBD i x.2⟩ ⟨v, hvD⟩ := by
            have hx' : (x : V) = _ := hx; change G.Adj (x : V) v; rw [hx']; exact ha.symm
          have e2 : (G.induce (D i)).Adj ⟨v, hvD⟩ ⟨z, hBD i z.2⟩ := by
            have hz' : (z : V) = _ := hz; change G.Adj v (z : V); rw [hz']; exact hb
          exact e1.reachable.trans e2.reachable
        · have hvD : v ∈ D i := by
            have : a ∈ B i := hz ▸ z.2
            simp only [D, this, ite_true]; exact Set.mem_insert _ _
          have e1 : (G.induce (D i)).Adj ⟨x, hBD i x.2⟩ ⟨v, hvD⟩ := by
            have hx' : (x : V) = _ := hx; change G.Adj (x : V) v; rw [hx']; exact hb.symm
          have e2 : (G.induce (D i)).Adj ⟨v, hvD⟩ ⟨z, hBD i z.2⟩ := by
            have hz' : (z : V) = _ := hz; change G.Adj v (z : V); rw [hz']; exact ha
          exact e1.reachable.trans e2.reachable
    obtain ⟨⟨x₀, hx₀⟩⟩ := (h1 i).nonempty
    haveI : Nonempty (D i) := ⟨⟨x₀, hBD i hx₀⟩⟩
    have toBase : ∀ x : D i, (G.induce (D i)).Reachable x ⟨x₀, hBD i hx₀⟩ := by
      rintro ⟨x, hx⟩
      rcases hDv i x hx with h | ⟨rfl, h⟩
      · exact step ⟨x, h⟩ ⟨x₀, hx₀⟩ ((h1 i).preconnected _ _)
      · have e : (G.induce (D i)).Adj ⟨x, hx⟩ ⟨a, hBD i h⟩ := ha
        exact e.reachable.trans (step ⟨a, h⟩ ⟨x₀, hx₀⟩ ((h1 i).preconnected _ _))
    exact ⟨fun x y => (toBase x).trans (toBase y).symm⟩
  · intro i j hij
    refine Set.disjoint_left.2 fun x hx hy => ?_
    have hd := Set.disjoint_left.1 (h2 i j hij)
    rcases hDv i x hx with h4 | ⟨h4, h5⟩ <;> rcases hDv j _ hy with h6 | ⟨h6, h7⟩
    · exact hd h4 h6
    · exact hv i (h6 ▸ h4)
    · exact hv j (h4 ▸ h6)
    · exact hd h5 h7
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := h3 i j hij
    obtain ⟨_, _, h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hH _ _ hxy
    · exact ⟨x, hBD i hx, y, hBD j hy, h⟩
    · exact ⟨v, by simp only [D, hx, ite_true]; exact Set.mem_insert _ _, y, hBD j hy, hb⟩
    · exact ⟨x, hBD i hx, v, by simp only [D, hy, ite_true]; exact Set.mem_insert _ _, hb.symm⟩

theorem minor_mono {G H : SimpleGraph V} (hH : H ≤ G) {k : ℕ} (h : HasCliqueMinor H k) :
    HasCliqueMinor G k := by
  obtain ⟨B, h1, h2, h3⟩ := h
  refine ⟨B, fun i => (h1 i).mono fun x y h => hH h, h2, fun i j hij => ?_⟩
  obtain ⟨x, hx, y, hy, h⟩ := h3 i j hij
  exact ⟨x, hx, y, hy, hH h⟩

end Minor

/-! ## 11. An account from differences that fit -/

section Eliminate

variable {V : Type} [Fintype V] [DecidableEq V]

theorem pairTable_swap (a b p : ℚ) (x y : Bool) : pairTable a b p x y = pairTable b a p y x := by
  cases x <;> cases y <;> simp only [pairTable] <;> ring

open Classical in
/-- Take away a vertex with at most two neighbours, join these two, build the account for the rest,
and draw the vertex again from its triple. -/
theorem account_of_complete {M : V → ℚ} {p : V → V → ℚ} (hM : ∀ i, 0 ≤ M i ∧ M i ≤ 1)
    (hp : Complete M p) : ∀ (k : ℕ) (S : Finset V) (H : SimpleGraph V), S.card = k →
    (∀ i j, H.Adj i j → i ∈ S) → ¬ HasCliqueMinor H 4 → ∃ μ, IsAccount μ ∧
      (∀ i ∈ S, tableOf μ i i = pairTable (M i) (M i) 0) ∧
      ∀ i j, H.Adj i j → tableOf μ i j = pairTable (M i) (M j) (p i j) := by
  intro k
  induction k with
  | zero =>
    intro S H hS hadj _
    rw [Finset.card_eq_zero] at hS
    subst hS
    refine ⟨fun x => if x = fun _ => true then 1 else 0,
      ⟨fun x => by split_ifs <;> norm_num, by simp⟩, fun i hi => absurd hi (Finset.notMem_empty i),
      fun i j h => absurd (hadj i j h) (Finset.notMem_empty i)⟩
  | succ k ih =>
    intro S H hS hadj hminor
    have hSn : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v, hv, hdeg⟩ : ∃ v ∈ S, (S.filter (H.Adj v)).card ≤ 2 := by
      by_contra hc
      push Not at hc
      exact hminor (minor_of_core H hSn hc)
    have hcard : (S.erase v).card = k := by rw [Finset.card_erase_of_mem hv]; omega
    have hnb : ∀ u, H.Adj v u → u ∈ S.filter (H.Adj v) := fun u h =>
      Finset.mem_filter.2 ⟨hadj _ _ h.symm, h⟩
    by_cases h0 : S.filter (H.Adj v) = ∅
    · -- no neighbour
      have hno : ∀ u, ¬ H.Adj v u := fun u h => by
        have := hnb u h; rw [h0] at this; exact Finset.notMem_empty _ this
      obtain ⟨μ, h1, h2, h3⟩ := ih (S.erase v) H hcard (fun i j h => Finset.mem_erase.2
        ⟨by rintro rfl; exact hno _ h, hadj i j h⟩) hminor
      obtain ⟨g1, g2, g3⟩ := attachAlone_spec h1 v (hM v).1 (hM v).2
      refine ⟨_, g1, fun i hi => ?_, fun i j h => ?_⟩
      · by_cases hiv : i = v
        · subst hiv; exact g3
        · rw [g2 i i hiv hiv]; exact h2 i (Finset.mem_erase.2 ⟨hiv, hi⟩)
      · rw [g2 i j (by rintro rfl; exact hno _ h) (by rintro rfl; exact hno _ h.symm)]
        exact h3 i j h
    · obtain ⟨a, b, hab⟩ : ∃ a b, S.filter (H.Adj v) = {a, b} := by
        have h1 : (S.filter (H.Adj v)).card = 1 ∨ (S.filter (H.Adj v)).card = 2 := by
          have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0); omega
        rcases h1 with h1 | h1
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1; exact ⟨a, a, by rw [ha]; simp⟩
        · obtain ⟨a, b, _, h⟩ := Finset.card_eq_two.1 h1; exact ⟨a, b, h⟩
      have ha' : a ∈ S.filter (H.Adj v) := by rw [hab]; simp
      have hb' : b ∈ S.filter (H.Adj v) := by rw [hab]; simp
      obtain ⟨haS, hva⟩ := Finset.mem_filter.1 ha'
      obtain ⟨hbS, hvb⟩ := Finset.mem_filter.1 hb'
      have hnb' : ∀ u, H.Adj v u → u = a ∨ u = b := fun u h => by
        have := hnb u h; rw [hab] at this; simpa using this
      let H' : SimpleGraph V :=
        { Adj := fun x y => x ≠ v ∧ y ≠ v ∧ x ≠ y ∧
            (H.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
          symm := ⟨by
            rintro x y ⟨h1, h2, h3, h4⟩
            refine ⟨h2, h1, h3.symm, ?_⟩
            rcases h4 with h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
            · exact Or.inr (Or.inl ⟨h.2, h.1⟩)⟩
          loopless := ⟨fun x h => h.2.2.1 rfl⟩ }
      obtain ⟨μ, h1, h2, h3⟩ := ih (S.erase v) H' hcard
        (by
          rintro i j ⟨hi, _, _, h | h | h⟩
          · exact Finset.mem_erase.2 ⟨hi, hadj _ _ h⟩
          · exact Finset.mem_erase.2 ⟨hi, h.1 ▸ haS⟩
          · exact Finset.mem_erase.2 ⟨hi, h.1 ▸ hbS⟩)
        (fun h => hminor (minor_of_bypass (H := H') hva hvb (fun x y h => ⟨h.1, h.2.1, h.2.2.2⟩)
          (by norm_num) h))
      have hTab : tableOf μ a b = pairTable (M a) (M b) (p a b) := by
        by_cases e : a = b
        · subst e; rw [hp.self]; exact h2 a (Finset.mem_erase.2 ⟨hva.ne', haS⟩)
        · exact h3 a b ⟨hva.ne', hvb.ne', e, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      obtain ⟨g1, g2, g3, g4⟩ := attach_spec h1 hva.ne' hvb.ne' (hp.fits a b v) hTab
      have toV : ∀ u, H.Adj v u → tableOf (attach μ a b v (M a) (M b) (M v) (p a b) (p a v) (p b v))
          u v = pairTable (M u) (M v) (p u v) := by
        intro u hu
        rcases hnb' u hu with rfl | rfl
        · exact g3
        · exact g4
      refine ⟨_, g1, fun i hi => ?_, fun i j h => ?_⟩
      · by_cases hiv : i = v
        · subst hiv; exact tableOf_self_of_pair g1 g3
        · rw [g2 i i hiv hiv]; exact h2 i (Finset.mem_erase.2 ⟨hiv, hi⟩)
      · by_cases hj : j = v
        · subst hj; exact toV i h.symm
        · by_cases hi : i = v
          · subst hi
            funext x y
            rw [← tableOf_symm, toV j h, pairTable_swap, hp.symm]
          · rw [g2 i j hi hj]; exact h3 i j ⟨hi, hj, h.ne, Or.inl h⟩

variable {G : SimpleGraph V} {P : Table V Bool} {d : ℚ}

/-- Without a `K₄` minor, a table whose cycles are all within `d` is within `d` of an account. -/
theorem exists_account_within (hG : ¬ HasCliqueMinor G 4) (hP : IsTable G P) (hC : Consistent G P)
    (hd : 0 ≤ d) (hcyc : CyclesWithin G P d) :
    ∃ μ, IsAccount μ ∧ tableDist G P (tableOf μ) ≤ d := by
  obtain ⟨p, h1, h2⟩ := exists_repair hP hC hd hcyc
  obtain ⟨μ, g1, _, g3⟩ := account_of_complete (varShare_mem hP) h1 _ univ G rfl
    (fun i _ _ => mem_univ i) hG
  exact ⟨μ, g1, tableDist_le_iff.2 ⟨hd, fun i j h => by rw [g3 i j h]; exact h2 i j h⟩⟩

end Eliminate

open Finset


/-! ## 12. The distance on a graph without a `K₄` minor -/

section Graphs

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {P : Table V Bool} {d : ℚ}

/-- `r` is the distance of the table on some cycle of `G`. -/
def IsCycleDistance (G : SimpleGraph V) (P : Table V Bool) (r : ℚ) : Prop :=
  ∃ (n : ℕ) (c : SimpleGraph.Copy (SimpleGraph.cycleGraph n) G), 3 ≤ n ∧
    IsDistance (SimpleGraph.cycleGraph n) (pull c P) r

/-- An account on all variables is an account on every cycle, and no edge gets worse. -/
theorem tableDist_restrict_le {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (c : H →g G) (P : Table V Bool) (μ : (V → Bool) → ℚ) :
    tableDist H (pull c P) (tableOf (restrict c μ)) ≤ tableDist G P (tableOf μ) :=
  tableDist_le_iff.2 ⟨tableDist_nonneg _ _ _, fun i j h => by
    rw [tableOf_restrict]; exact tv_le_tableDist P (tableOf μ) (c.map_adj h)⟩

theorem cycleDistance_le_account {r : ℚ} (h : IsCycleDistance G P r) {μ : (V → Bool) → ℚ}
    (hμ : IsAccount μ) : r ≤ tableDist G P (tableOf μ) := by
  obtain ⟨n, c, _, hr⟩ := h
  exact (hr.le (isAccount_restrict c hμ)).trans (tableDist_restrict_le c.toHom P μ)

theorem cyclesWithin_iff (hP : IsTable G P) (hC : Consistent G P) (hd : 0 ≤ d) :
    CyclesWithin G P d ↔ ∀ r, IsCycleDistance G P r → r ≤ d := by
  constructor
  · rintro h r ⟨n, c, hn, hr⟩
    haveI : NeZero n := ⟨by omega⟩
    rw [hr.unique (cycle_distance hn (isTable_pull hP c.toHom) (consistent_pull hC c.toHom))]
    exact max_le hd (h n hn c _ (oddSigns_bestSigns _))
  · intro h n _ hn c s hs
    have h1 := cycle_distance hn (isTable_pull hP c.toHom) (consistent_pull hC c.toHom)
    exact ((excess_le_bestSigns _ hs).trans (le_max_right _ _)).trans (h _ ⟨n, c, hn, h1⟩)

/-- Finitely many cycles, so there is a largest cycle distance. -/
theorem exists_greatest_cycleDistance (hP : IsTable G P) (hC : Consistent G P) :
    ∃ d, IsGreatest ({0} ∪ {r | IsCycleDistance G P r}) d := by
  classical
  let F : (Σ n : Fin (Fintype.card V + 1), (Fin n.val → V)) → ℚ := fun q =>
    if h : NeZero q.1.val then @cycleDistance q.1.val h (pull q.2 P) else 0
  have hfin : ({0} ∪ {r | IsCycleDistance G P r} : Set ℚ).Finite := by
    refine (Set.finite_singleton 0).union ((Set.finite_range F).subset ?_)
    rintro r ⟨n, c, hn, hr⟩
    haveI hz : NeZero n := ⟨by omega⟩
    have hle : n ≤ Fintype.card V := by
      simpa using Fintype.card_le_of_injective c.toHom c.injective'
    refine ⟨⟨⟨n, by omega⟩, c⟩, ?_⟩
    simp only [F]
    rw [dite_eq_left hz]
    exact (hr.unique (cycle_distance hn (isTable_pull hP c.toHom) (consistent_pull hC c.toHom))).symm
  obtain ⟨d, hd, hmax⟩ := Set.exists_max_image _ id hfin ⟨0, Or.inl rfl⟩
  exact ⟨d, hd, fun r hr => hmax r hr⟩

/-- **On a graph without a `K₄` minor the distance is the largest cycle distance** (zero when there
is no cycle). -/
theorem distance_eq_greatest_cycle (hG : ¬ HasCliqueMinor G 4) (hP : IsTable G P)
    (hC : Consistent G P) (d : ℚ) :
    IsDistance G P d ↔ IsGreatest ({0} ∪ {r | IsCycleDistance G P r}) d := by
  obtain ⟨e, he⟩ := exists_greatest_cycleDistance hP hC
  have he0 : 0 ≤ e := he.2 (Or.inl rfl)
  have h1 : IsDistance G P e := by
    obtain ⟨μ, hμ, hle⟩ := exists_account_within hG hP hC he0
      ((cyclesWithin_iff hP hC he0).2 fun r hr => he.2 (Or.inr hr))
    refine isDistance_of hμ hle fun ν hν => ?_
    rcases he.1 with h | h
    · rw [Set.mem_singleton_iff.1 h]; exact tableDist_nonneg _ _ _
    · exact cycleDistance_le_account h hν
  constructor
  · intro h; rw [h.unique h1]; exact he
  · intro h; rw [h.unique he]; exact h1

/-! ### Every `K₄` minor carries a counterexample -/

/-- The table given by one probability for all variables and differences for all pairs. -/
def tableFrom (m : ℚ) (p : V → V → ℚ) : Table V Bool := fun i j => pairTable m m (p i j)

theorem miss_pairTable (a b p : ℚ) (e : Bool) :
    miss (pairTable a b p) e = if e then p else 1 - p := by
  cases e <;> simp [miss, pairTable] <;> ring

variable {m : ℚ} {p : V → V → ℚ}

theorem isTable_tableFrom (G : SimpleGraph V) (hp : Complete (fun _ : V => m) p) :
    IsTable G (tableFrom m p) := by
  refine ⟨fun i j _ a b => ?_, fun i j _ => ?_, fun i j _ a b => ?_⟩
  · have h := hp.fits i j j
    have h1 := h.p1; have h2 := h.p2
    have h2' : |m + m - 1| ≤ 1 - p i j := by linarith
    rw [abs_le] at h1 h2'
    cases a <;> cases b <;> simp only [tableFrom, pairTable] <;> linarith
  · simp only [tableFrom, pairTable, Fintype.sum_bool]; ring
  · rw [tableFrom, tableFrom, pairTable_swap, hp.symm]

theorem tableFrom_margin (m : ℚ) (p : V → V → ℚ) (i j : V) (a : Bool) :
    ∑ b, tableFrom m p i j a b = if a then m else 1 - m := by
  cases a <;> simp [tableFrom, pairTable] <;> ring

theorem consistent_tableFrom (G : SimpleGraph V) (m : ℚ) (p : V → V → ℚ) :
    Consistent G (tableFrom m p) := fun i j k _ _ a => by
  rw [tableFrom_margin, tableFrom_margin]

/-- Differences that fit on every triple satisfy every cycle condition. -/
theorem cyclesWithin_tableFrom (G : SimpleGraph V) (hp : Complete (fun _ : V => m) p) :
    CyclesWithin G (tableFrom m p) 0 := by
  intro n _ hn c s hs
  have h0 := excess_eq hn (isTable_pull (isTable_tableFrom G hp) c.toHom) s
  change excess (pull c.toHom (tableFrom m p)) s ≤ 0
  rw [h0]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
  have key : ∀ k, (if turn s k then p (c 0) (c (Fin.ofNat n k)) else 1 - p (c 0) (c (Fin.ofNat n k)))
      ≤ ∑ i ∈ range k, step (pull c (tableFrom m p)) i (s (Fin.ofNat n i)) := by
    intro k
    induction k with
    | zero =>
      have : Fin.ofNat n 0 = 0 := by apply Fin.ext; simp
      simp [turn, this, hp.self]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h := hp.fits (c 0) (c (Fin.ofNat n k)) (c (Fin.ofNat n (k + 1)))
      have h1 := h.tp; have h2 := h.tq; have h3 := h.tr; have h4 := h.tt
      have h5 : step (pull c (tableFrom m p)) k (s (Fin.ofNat n k))
          = if s (Fin.ofNat n k) then p (c (Fin.ofNat n k)) (c (Fin.ofNat n (k + 1)))
            else 1 - p (c (Fin.ofNat n k)) (c (Fin.ofNat n (k + 1))) := by
        rw [ofNat_succ]; exact miss_pairTable _ _ _ _
      rw [h5, turn]
      revert ih
      cases turn s k <;> cases s (Fin.ofNat n k) <;> simp [-Fin.ofNat_eq_cast] <;> intro ih <;> linarith
  have h := key n
  have h0 : Fin.ofNat n n = 0 := by apply Fin.ext; simp
  rw [turn_odd hs, h0, hp.self] at h
  have h1 : ∑ i ∈ range n, step (pull c (tableFrom m p)) i (s (Fin.ofNat n i))
      = ∑ i : Fin n, miss (pull c (tableFrom m p) i (i + 1)) (s i) := by
    rw [← Fin.sum_univ_eq_sum_range fun i => step (pull c (tableFrom m p)) i (s (Fin.ofNat n i))]
    exact Finset.sum_congr rfl fun i _ => by unfold step; rw [ofNat_val']
  rw [h1] at h
  simp only [Bool.false_eq_true, ite_false, sub_zero] at h
  change 1 - ∑ i : Fin n, miss (pull c (tableFrom m p) i (i + 1)) (s i) ≤ 0
  linarith

theorem Complete.comp {W : Type} (hp : Complete (fun _ : V => m) p) (z : W → V) :
    Complete (fun _ : W => m) fun i j => p (z i) (z j) :=
  ⟨fun _ => hp.self _, fun _ _ => hp.symm _ _, fun _ _ _ => hp.fits _ _ _⟩

/-- A table on the complete graph on `k` vertices moves to every graph with that minor: it keeps
the differences that fit, and an account for it would give one on the complete graph. -/
theorem carry_minor {k : ℕ} (hk : 2 ≤ k) {q : Fin k → Fin k → ℚ}
    (hq : Complete (fun _ : Fin k => m) q) (hG : HasCliqueMinor G k) :
    ∃ p : V → V → ℚ, Complete (fun _ : V => m) p ∧ (IsDistance G (tableFrom m p) 0 →
      IsDistance (⊤ : SimpleGraph (Fin k)) (tableFrom m q) 0) := by
  classical
  obtain ⟨B, h1, h2, h3⟩ := hG
  haveI : NeZero k := ⟨by omega⟩
  let z : V → Fin k := fun v => if h : ∃ i, v ∈ B i then h.choose else 0
  have hz : ∀ i v, v ∈ B i → z v = i := by
    intro i v hv
    have h : ∃ i, v ∈ B i := ⟨i, hv⟩
    simp only [z]
    rw [dite_eq_left h]
    by_contra hne
    exact Set.disjoint_left.1 (h2 _ _ hne) h.choose_spec hv
  refine ⟨fun v w => q (z v) (z w), hq.comp z, fun h => ?_⟩
  obtain ⟨μ, hμ, hP⟩ := isDistance_zero_iff.1 h
  have hr : ∀ i, ∃ r, r ∈ B i := fun i => (h1 i).nonempty.elim fun v => ⟨v.1, v.2⟩
  choose r hr using hr
  -- on the support, each part is constant
  have hconst : ∀ x, μ x ≠ 0 → ∀ i v, v ∈ B i → x v = x (r i) := by
    intro x hx i
    have step : ∀ a b : B i, (G.induce (B i)).Reachable a b → x a.1 = x b.1 := by
      rintro a b ⟨w⟩
      induction w with
      | nil => rfl
      | @cons a b _ hab _ ih =>
        rw [← ih]
        have hab' : G.Adj a.1 b.1 := hab
        have h4 := le_tableOf hμ.nonneg x a.1 b.1
        rw [← hP _ _ hab'] at h4
        have h5 : 0 < μ x := lt_of_le_of_ne (hμ.nonneg x) (Ne.symm hx)
        simp only [tableFrom, hz i _ a.2, hz i _ b.2, hq.self] at h4
        by_contra hne
        have h6 : pairTable m m 0 (x a.1) (x b.1) = 0 := by
          revert hne
          cases x a.1 <;> cases x b.1 <;> simp [pairTable]
        rw [h6] at h4; linarith
    intro v hv
    exact step ⟨v, hv⟩ ⟨r i, hr i⟩ ((h1 i).preconnected _ _)
  refine isDistance_zero_iff.2 ⟨restrict r μ, isAccount_restrict r hμ, fun i j hij => ?_⟩
  rw [tableOf_restrict]
  obtain ⟨u, hu, w, hw, huw⟩ := h3 i j ((SimpleGraph.top_adj i j).1 hij)
  have h4 := hP u w huw
  simp only [tableFrom, hz i u hu, hz j w hw] at h4 ⊢
  rw [h4]
  funext a b
  unfold tableOf
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : μ x = 0
  · simp [hx]
  · rw [hconst x hx i u hu, hconst x hx j w hw]

/-- Two thirds for every pair of different variables. -/
def twoThirds (k : ℕ) : Fin k → Fin k → ℚ := fun i j => if i = j then 0 else 2 / 3

theorem complete_twoThirds (k : ℕ) {m : ℚ} (h1 : 1 / 3 ≤ m) (h2 : m ≤ 2 / 3) :
    Complete (fun _ : Fin k => m) (twoThirds k) := by
  have h3 : |m + m - 1| ≤ 1 / 3 := by rw [abs_le]; constructor <;> linarith
  refine ⟨fun i => by simp [twoThirds], fun i j => by simp [twoThirds, eq_comm], fun i j k => ?_⟩
  unfold twoThirds
  constructor <;> (try simp only [sub_self, abs_zero]) <;> split_ifs <;> first
    | linarith
    | (subst_vars; simp_all)

/-- Four variables, each `false` with probability `1/3`, no two of them `false` together. -/
def fourTable : Table (Fin 4) Bool := tableFrom (2 / 3) (twoThirds 4)

/-- Five balanced variables, any two different with probability `2/3`. -/
def fiveTable : Table (Fin 5) Bool := tableFrom (1 / 2) (twoThirds 5)

/-- The nearest account of `fourTable`: one or two variables are `false`. -/
def fourAccount : (Fin 4 → Bool) → ℚ := fun x =>
  let f := (univ.filter fun i => x i = false).card
  if f = 1 then 1 / 8 else if f = 2 then 1 / 12 else 0

/-- The nearest account of `fiveTable`: a two-three split. -/
def fiveAccount : (Fin 5 → Bool) → ℚ := fun x =>
  let f := (univ.filter fun i => x i = false).card
  if f = 2 ∨ f = 3 then 1 / 20 else 0

theorem fourAccount_spec : IsAccount fourAccount ∧
    ∀ i j : Fin 4, i ≠ j → tableOf fourAccount i j = pairTable (5 / 8) (5 / 8) (7 / 12) := by
  refine ⟨⟨fun x => ?_, by decide +kernel⟩, by decide +kernel⟩
  unfold fourAccount; dsimp only; split_ifs <;> norm_num

theorem fiveAccount_spec : IsAccount fiveAccount ∧
    ∀ i j : Fin 5, i ≠ j → tableOf fiveAccount i j = pairTable (1 / 2) (1 / 2) (3 / 5) := by
  refine ⟨⟨fun x => ?_, by decide +kernel⟩, by decide +kernel⟩
  unfold fiveAccount; dsimp only; split_ifs <;> norm_num

/-- The pairs of `k` variables, each once. -/
abbrev Pairs (k : ℕ) := {e : Fin k × Fin k // e.1 < e.2}

/-- **Four variables with every cycle at zero, at distance exactly `1/12`.** -/
theorem four_distance : IsDistance (⊤ : SimpleGraph (Fin 4)) fourTable (1 / 12) := by
  have hT : IsTable (⊤ : SimpleGraph (Fin 4)) fourTable :=
    isTable_tableFrom _ (complete_twoThirds 4 (by norm_num) (by norm_num))
  refine isDistance_of fourAccount_spec.1 (tableDist_le_iff.2 ⟨by norm_num, fun i j h => ?_⟩)
    fun ν hν => ?_
  · have hij : i ≠ j := (SimpleGraph.top_adj i j).1 h
    rw [fourAccount_spec.2 i j hij]
    simp only [fourTable, tableFrom, twoThirds, ite_eq_right hij, tv, Fintype.sum_bool, pairTable]
    norm_num [abs_of_nonneg, abs_of_neg]
  · have h := demand_lower_bound hT (ι := Pairs 4 × Bool) (fun k => k.1.1)
      (fun k => (SimpleGraph.top_adj _ _).2 (ne_of_lt k.1.2))
      (fun k a b => if k.2 then a ≠ b else (a || b) = true) (m := 9) (by decide +kernel) hν
    have h1 : (∑ k : Pairs 4 × Bool, ∑ a, ∑ b, if (if k.2 then a ≠ b else (a || b) = true)
        then fourTable k.1.1.1 k.1.1.2 a b else 0) = 10 := by decide +kernel
    have h2 : Fintype.card (Pairs 4 × Bool) = 12 := by decide +kernel
    rw [h1, h2] at h
    push_cast at h
    linarith

/-- **Five balanced variables with every cycle at zero, at distance exactly `1/15`.** -/
theorem five_distance : IsDistance (⊤ : SimpleGraph (Fin 5)) fiveTable (1 / 15) := by
  have hT : IsTable (⊤ : SimpleGraph (Fin 5)) fiveTable :=
    isTable_tableFrom _ (complete_twoThirds 5 (by norm_num) (by norm_num))
  refine isDistance_of fiveAccount_spec.1 (tableDist_le_iff.2 ⟨by norm_num, fun i j h => ?_⟩)
    fun ν hν => ?_
  · have hij : i ≠ j := (SimpleGraph.top_adj i j).1 h
    rw [fiveAccount_spec.2 i j hij]
    simp only [fiveTable, tableFrom, twoThirds, ite_eq_right hij, tv, Fintype.sum_bool, pairTable]
    norm_num [abs_of_nonneg, abs_of_neg]
  · have h := demand_lower_bound hT (ι := Pairs 5) (fun k => k.1)
      (fun k => (SimpleGraph.top_adj _ _).2 (ne_of_lt k.2))
      (fun _ a b => a ≠ b) (m := 6) (by decide +kernel) hν
    have h1 : (∑ k : Pairs 5, ∑ a, ∑ b, if a ≠ b
        then fiveTable k.1.1 k.1.2 a b else 0) = 20 / 3 := by decide +kernel
    have h2 : Fintype.card (Pairs 5) = 10 := by decide +kernel
    rw [h1, h2] at h
    push_cast at h
    linarith

/-! ### The reverse direction and the smallest examples -/

theorem four_fits : Complete (fun _ : Fin 4 => (2 / 3 : ℚ)) (twoThirds 4) :=
  complete_twoThirds 4 (by norm_num) (by norm_num)

theorem five_fits : Complete (fun _ : Fin 5 => (1 / 2 : ℚ)) (twoThirds 5) :=
  complete_twoThirds 5 (by norm_num) (by norm_num)

theorem cycleDistance_tableFrom (G : SimpleGraph V) (hp : Complete (fun _ : V => m) p) {r : ℚ}
    (h : IsCycleDistance G (tableFrom m p) r) : r = 0 := by
  have h1 := (cyclesWithin_iff (isTable_tableFrom G hp) (consistent_tableFrom G m p) le_rfl).1
    (cyclesWithin_tableFrom G hp) r h
  obtain ⟨n, c, _, hr⟩ := h
  exact le_antisymm h1 hr.nonneg

/-- **Every graph with a `K₄` minor has a consistent table with all cycles at zero and no
account.** -/
theorem counterexample_of_minor (hG : HasCliqueMinor G 4) :
    ∃ P : Table V Bool, IsTable G P ∧ Consistent G P ∧ (∀ r, IsCycleDistance G P r → r = 0) ∧
      ¬ IsDistance G P 0 := by
  obtain ⟨p, h1, h2⟩ := carry_minor (by norm_num) four_fits hG
  refine ⟨tableFrom (2 / 3) p, isTable_tableFrom G h1, consistent_tableFrom G _ p,
    fun r => cycleDistance_tableFrom G h1, fun h => ?_⟩
  have := (h2 h).unique four_distance
  norm_num at this

/-- **The graphs on which the cycles decide the distance are those without a `K₄` minor.** -/
theorem cycles_give_distance_iff (G : SimpleGraph V) :
    (∀ P : Table V Bool, IsTable G P → Consistent G P → ∀ d,
      (IsDistance G P d ↔ IsGreatest ({0} ∪ {r | IsCycleDistance G P r}) d))
      ↔ ¬ HasCliqueMinor G 4 := by
  refine ⟨fun h hG => ?_, fun hG P hP hC d => distance_eq_greatest_cycle hG hP hC d⟩
  obtain ⟨P, hP, hC, h1, h2⟩ := counterexample_of_minor hG
  exact h2 ((h P hP hC 0).2 ⟨Or.inl rfl, fun r hr => hr.elim (fun h => h.le) fun h => (h1 r h).le⟩)

/-- The same graphs are those on which zero on every cycle gives zero. -/
theorem zero_on_cycles_iff (G : SimpleGraph V) :
    (∀ P : Table V Bool, IsTable G P → Consistent G P → (∀ r, IsCycleDistance G P r → r = 0) →
      IsDistance G P 0) ↔ ¬ HasCliqueMinor G 4 := by
  refine ⟨fun h hG => ?_, fun hG P hP hC h => ?_⟩
  · obtain ⟨P, hP, hC, h1, h2⟩ := counterexample_of_minor hG
    exact h2 (h P hP hC h1)
  · exact (distance_eq_greatest_cycle hG hP hC 0).2
      ⟨Or.inl rfl, fun r hr => hr.elim (fun h => h.le) fun h' => (h r h').le⟩

theorem le_card_of_minor {k : ℕ} (h : HasCliqueMinor G k) : k ≤ Fintype.card V := by
  obtain ⟨B, h1, h2, _⟩ := h
  have hr : ∀ i, ∃ r, r ∈ B i := fun i => (h1 i).nonempty.elim fun v => ⟨v.1, v.2⟩
  choose r hr using hr
  have : Function.Injective r := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (h2 i j hne) (hr i) (hij ▸ hr j)
  simpa using Fintype.card_le_of_injective r this

/-- Four vertices are the fewest. -/
theorem zero_on_cycles_of_card_le_three (hV : Fintype.card V ≤ 3) (hP : IsTable G P)
    (hC : Consistent G P) (h : ∀ r, IsCycleDistance G P r → r = 0) : IsDistance G P 0 :=
  (zero_on_cycles_iff G).2 (fun h4 => by have := le_card_of_minor h4; omega) P hP hC h

/-! ### Balanced tables -/

/-- Read every variable against one variable `o`, then give `o` a fair value. -/
def against (o : V) (ν : ({v // v ≠ o} → Bool) → ℚ) : (V → Bool) → ℚ :=
  fun x => ν (fun i => x i.1 == x o) / 2

/-- An assignment is a value at `o` and a comparison of each other variable with it. -/
def splitAt (o : V) : (V → Bool) ≃ Bool × ({v // v ≠ o} → Bool) where
  toFun x := (x o, fun i => x i.1 == x o)
  invFun y := fun v => if h : v = o then y.1 else (y.2 ⟨v, h⟩ == y.1)
  left_inv x := by
    funext v
    by_cases h : v = o
    · simp [h]
    · simp only [h, dite_false]; cases x v <;> cases x o <;> rfl
  right_inv y := by
    obtain ⟨s, y⟩ := y
    ext i
    · simp
    · simp only [i.2, dite_false, dite_true]
      cases y i <;> cases s <;> simp

theorem sum_against (o : V) (ν : ({v // v ≠ o} → Bool) → ℚ) (f : (V → Bool) → Prop)
    [DecidablePred f] : ∑ x, (if f x then against o ν x else 0)
      = ∑ s, ∑ y, if f ((splitAt o).symm (s, y)) then ν y / 2 else 0 := by
  rw [← Fintype.sum_prod_type', ← (splitAt o).symm.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : against o ν ((splitAt o).symm q) = ν q.2 / 2 := by
    unfold against
    rw [show (fun i : {v // v ≠ o} => (splitAt o).symm q i.1 == (splitAt o).symm q o) = q.2 from
      congrArg Prod.snd ((splitAt o).apply_symm_apply q)]
  rw [this]

theorem isAccount_against (o : V) {ν : ({v // v ≠ o} → Bool) → ℚ} (hν : IsAccount ν) :
    IsAccount (against o ν) := by
  refine ⟨fun x => div_nonneg (hν.nonneg _) (by norm_num), ?_⟩
  have h := sum_against o ν (fun _ => True)
  simp only [ite_true, Fintype.sum_bool, ← Finset.sum_div, hν.total] at h
  rw [h]; norm_num

/-- **Balanced tables: enough that one vertex can be removed to leave no `K₄` minor.** -/
theorem balanced_account_within (o : V)
    (hG : ¬ HasCliqueMinor (G.comap (Subtype.val : {v // v ≠ o} → V)) 4)
    (hP : IsTable G P) (hB : Balanced G P) (hd : 0 ≤ d) (hcyc : CyclesWithin G P d) :
    ∃ μ, IsAccount μ ∧ tableDist G P (tableOf μ) ≤ d := by
  obtain ⟨p, h1, h2⟩ := exists_repair hP hB.consistent hd hcyc
  have hv : ∀ i, varShare G P i = 1 / 2 := fun i => by
    unfold varShare
    split_ifs with h
    · exact hB _ _ h.choose_spec true
    · rfl
  simp only [hv] at h2
  have h1' : Complete (fun _ : V => (1 / 2 : ℚ)) p := by
    have : varShare G P = fun _ => 1 / 2 := funext hv
    rwa [this] at h1
  have hM : ∀ i : {v // v ≠ o}, 0 ≤ 1 - p o i.1 ∧ 1 - p o i.1 ≤ 1 := fun i => by
    have h := h1'.fits o i.1 i.1
    have g1 := h.p1; have g2 := h.p2
    norm_num at g1 g2
    constructor <;> linarith
  have hp' : Complete (fun i : {v // v ≠ o} => 1 - p o i.1) fun i j => p i.1 j.1 := by
    refine ⟨fun i => h1'.self _, fun i j => h1'.symm _ _, fun i j k => ?_⟩
    have a := h1'.fits o i.1 j.1
    have b := h1'.fits o i.1 k.1
    have c := h1'.fits o j.1 k.1
    have e := h1'.fits i.1 j.1 k.1
    have a1 := a.tp; have a2 := a.tq; have a3 := a.tr; have a4 := a.tt
    have b1 := b.tp; have b2 := b.tq; have b3 := b.tr; have b4 := b.tt
    have c1 := c.tp; have c2 := c.tq; have c3 := c.tr; have c4 := c.tt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, e.tp, e.tq, e.tr, e.tt⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [le_sub_comm, abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [le_sub_comm, abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [le_sub_comm, abs_le]; constructor <;> linarith
  obtain ⟨ν, g1, g2, g3⟩ := account_of_complete hM hp' _ univ _ rfl (fun i _ _ => mem_univ i) hG
  refine ⟨against o ν, isAccount_against o g1, tableDist_le_iff.2 ⟨hd, fun i j h => ?_⟩⟩
  have hat : ∀ s y, (splitAt o).symm (s, y) o = s := fun s y => by simp [splitAt]
  have hoff : ∀ s y (v : {v // v ≠ o}), (splitAt o).symm (s, y) v.1 = (y v == s) :=
    fun s y v => by simp [splitAt, v.2]
  have hstar : ∀ v : {v // v ≠ o}, ∀ a b,
      tableOf (against o ν) o v.1 a b = pairTable (1 / 2) (1 / 2) (p o v.1) a b := by
    intro v a b
    have h3 := sum_against o ν (fun x => x o = a ∧ x v.1 = b)
    have h4 : ∀ s, (∑ y, if (splitAt o).symm (s, y) o = a ∧ (splitAt o).symm (s, y) v.1 = b
        then ν y / 2 else 0) = if s = a then tableOf ν v v (a == b) (a == b) / 2 else 0 := by
      intro s
      split_ifs with hs
      · unfold tableOf
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hat, hoff, hs]
        cases y v <;> cases a <;> cases b <;> simp
      · exact Finset.sum_eq_zero fun y _ => by rw [hat]; simp [hs]
    unfold tableOf
    rw [h3, Finset.sum_congr rfl fun s _ => h4 s, Finset.sum_ite_eq' univ a, ite_eq_left (mem_univ a),
      g2 v (mem_univ _)]
    cases a <;> cases b <;> simp [pairTable] <;> ring
  have key : ∀ a b, tableOf (against o ν) i j a b = pairTable (1 / 2) (1 / 2) (p i j) a b := by
    intro a b
    by_cases hi : i = o
    · have hj : j ≠ o := fun hj => h.ne (hi.trans hj.symm)
      rw [hi]; exact hstar ⟨j, hj⟩ a b
    by_cases hj : j = o
    · rw [hj, tableOf_symm, hstar ⟨i, hi⟩ b a, pairTable_swap, h1'.symm]
    have h3 := sum_against o ν (fun x => x i = a ∧ x j = b)
    have h4 : ∀ s, (∑ y, if (splitAt o).symm (s, y) i = a ∧ (splitAt o).symm (s, y) j = b
        then ν y / 2 else 0) = tableOf ν ⟨i, hi⟩ ⟨j, hj⟩ (a == s) (b == s) / 2 := by
      intro s
      unfold tableOf
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hoff s y ⟨i, hi⟩, hoff s y ⟨j, hj⟩]
      cases y ⟨i, hi⟩ <;> cases y ⟨j, hj⟩ <;> cases a <;> cases b <;> cases s <;> simp
    unfold tableOf
    rw [h3, Finset.sum_congr rfl fun s _ => h4 s, g3 ⟨i, hi⟩ ⟨j, hj⟩ h, Fintype.sum_bool]
    cases a <;> cases b <;> simp [pairTable] <;> ring
  have : tableOf (against o ν) i j = pairTable (1 / 2) (1 / 2) (p i j) := by
    funext a b; exact key a b
  rw [this]; exact h2 i j h

/-- For a balanced table the distance is still the largest cycle distance under that weaker
condition on the graph. -/
theorem balanced_distance (o : V)
    (hG : ¬ HasCliqueMinor (G.comap (Subtype.val : {v // v ≠ o} → V)) 4)
    (hP : IsTable G P) (hB : Balanced G P) (d : ℚ) :
    IsDistance G P d ↔ IsGreatest ({0} ∪ {r | IsCycleDistance G P r}) d := by
  obtain ⟨e, he⟩ := exists_greatest_cycleDistance hP hB.consistent
  have he0 : 0 ≤ e := he.2 (Or.inl rfl)
  have h1 : IsDistance G P e := by
    obtain ⟨μ, hμ, hle⟩ := balanced_account_within o hG hP hB he0
      ((cyclesWithin_iff hP hB.consistent he0).2 fun r hr => he.2 (Or.inr hr))
    refine isDistance_of hμ hle fun ν hν => ?_
    rcases he.1 with h | h
    · rw [Set.mem_singleton_iff.1 h]; exact tableDist_nonneg _ _ _
    · exact cycleDistance_le_account h hν
  exact ⟨fun h => by rw [h.unique h1]; exact he, fun h => by rw [h.unique he]; exact h1⟩

/-- On at most four vertices every balanced table obeys its cycles, so five are the fewest. -/
theorem balanced_of_card_le_four (hV : Fintype.card V ≤ 4) (hP : IsTable G P)
    (hB : Balanced G P) (d : ℚ) :
    IsDistance G P d ↔ IsGreatest ({0} ∪ {r | IsCycleDistance G P r}) d := by
  by_cases hE : Nonempty V
  · obtain ⟨o⟩ := hE
    refine balanced_distance o (fun h4 => ?_) hP hB d
    have h1 := le_card_of_minor h4
    have h2 : Fintype.card {v // v ≠ o} = Fintype.card V - 1 := by simp
    omega
  · rw [not_nonempty_iff] at hE
    refine distance_eq_greatest_cycle (fun h4 => ?_) hP hB.consistent d
    have h1 := le_card_of_minor h4
    simp at h1

/-- **The two smallest counterexamples in one statement.** Every cycle is at distance zero. -/
theorem smallest_counterexamples :
    (IsTable (⊤ : SimpleGraph (Fin 4)) fourTable ∧ Consistent ⊤ fourTable ∧
      (∀ r, IsCycleDistance ⊤ fourTable r → r = 0) ∧ IsDistance ⊤ fourTable (1 / 12)) ∧
    (IsTable (⊤ : SimpleGraph (Fin 5)) fiveTable ∧ Balanced ⊤ fiveTable ∧
      (∀ r, IsCycleDistance ⊤ fiveTable r → r = 0) ∧ IsDistance ⊤ fiveTable (1 / 15)) := by
  refine ⟨⟨isTable_tableFrom _ four_fits, consistent_tableFrom _ _ _,
    fun r => cycleDistance_tableFrom _ four_fits, four_distance⟩,
    ⟨isTable_tableFrom _ five_fits, fun i j _ a => ?_,
    fun r => cycleDistance_tableFrom _ five_fits, five_distance⟩⟩
  rw [fiveTable, tableFrom_margin]; cases a <;> norm_num

end Graphs

open Finset


/-! ## 13. Degenerate cases and countermodels -/

section Degenerate

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {P : Table V Bool}

/-- With no pairs there is nothing to miss. -/
theorem distance_of_no_edges (h : ∀ i j, ¬ G.Adj i j) (P : Table V Bool) : IsDistance G P 0 :=
  isDistance_zero_iff.2 ⟨fun x => if x = fun _ => true then 1 else 0,
    ⟨fun x => by split_ifs <;> norm_num, by simp⟩, fun i j hij => absurd hij (h i j)⟩

/-- A graph without cycles gives no cycle to test. -/
theorem no_cycle_of_isAcyclic (hG : G.IsAcyclic) {n : ℕ} (hn : 3 ≤ n) :
    IsEmpty (SimpleGraph.Copy (SimpleGraph.cycleGraph n) G) := by
  by_contra h
  rw [not_isEmpty_iff] at h
  obtain ⟨v, p, hp, _⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega)).1 h
  exact hG p hp

/-- A forest has no triangle minor. -/
theorem no_minor_of_isAcyclic (hG : G.IsAcyclic) {k : ℕ} (hk : 3 ≤ k) : ¬ HasCliqueMinor G k := by
  rintro ⟨B, h1, h2, h3⟩
  have e01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
  have e02 : (⟨0, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp
  have e12 : (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by simp
  obtain ⟨u, hu, v, hv, huv⟩ := h3 _ _ e01
  obtain ⟨u', hu', w, hw, huw⟩ := h3 _ _ e02
  obtain ⟨v', hv', w', hw', hvw⟩ := h3 _ _ e12
  have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hG huv
  rw [SimpleGraph.isBridge_iff] at hb
  refine hb ?_
  -- inside one part the edge `uv` is not used
  have inside : ∀ i (a b : V), a ∈ B i → b ∈ B i →
      (G.deleteEdges {s(u, v)}).Reachable a b := by
    intro i a b ha hb
    obtain ⟨p⟩ := (h1 i).preconnected ⟨a, ha⟩ ⟨b, hb⟩
    have : ∀ (x y : B i), (G.induce (B i)).Walk x y →
        (G.deleteEdges {s(u, v)}).Reachable x.1 y.1 := by
      intro x y p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y _ hxy _ ih =>
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
        refine SimpleGraph.deleteEdges_adj.2 ⟨hxy, fun hc => ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hc
        have hne : ∀ z, z ∈ B i → z ∈ B ⟨0, by omega⟩ → i = ⟨0, by omega⟩ := fun z a b => by
          by_contra hh; exact Set.disjoint_left.1 (h2 _ _ hh) a b
        have hne' : ∀ z, z ∈ B i → z ∈ B ⟨1, by omega⟩ → i = ⟨1, by omega⟩ := fun z a b => by
          by_contra hh; exact Set.disjoint_left.1 (h2 _ _ hh) a b
        rcases hc with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact e01 ((hne _ x.2 (a1 ▸ hu)).symm.trans (hne' _ y.2 (a2 ▸ hv)))
        · exact e01 ((hne _ y.2 (a2 ▸ hu)).symm.trans (hne' _ x.2 (a1 ▸ hv)))
    exact this _ _ p
  have across : ∀ (a b : V), G.Adj a b → (∃ i, i ≠ ⟨0, by omega⟩ ∧ i ≠ ⟨1, by omega⟩ ∧ b ∈ B i) →
      (G.deleteEdges {s(u, v)}).Reachable a b := by
    rintro a b hab ⟨i, hi0, hi1, hbi⟩
    refine SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨hab, fun hc => ?_⟩)
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hc
    rcases hc with ⟨_, a2⟩ | ⟨_, a2⟩
    · exact Set.disjoint_left.1 (h2 _ _ hi1) hbi (a2 ▸ hv)
    · exact Set.disjoint_left.1 (h2 _ _ hi0) hbi (a2 ▸ hu)
  exact ((inside _ _ _ hu hu').trans (across _ _ huw ⟨_, e02.symm, e12.symm, hw⟩)).trans
    ((inside _ _ _ hw hw').trans
      ((across _ _ hvw ⟨_, e02.symm, e12.symm, hw'⟩).symm.trans (inside _ _ _ hv' hv)))

/-- On a tree, or any graph without cycles, a consistent table has distance zero. -/
theorem distance_of_isAcyclic (hG : G.IsAcyclic) (hP : IsTable G P) (hC : Consistent G P) :
    IsDistance G P 0 :=
  (zero_on_cycles_iff G).2 (no_minor_of_isAcyclic hG (by norm_num)) P hP hC
    fun r ⟨_, c, hn, _⟩ => ((no_cycle_of_isAcyclic hG hn).false c).elim

/-- The table of one assignment. -/
def certain (x : V → Bool) : Table V Bool := fun i j a b => if x i = a ∧ x j = b then 1 else 0

/-- A deterministic consistent table is the table of one assignment, on every graph. -/
theorem distance_of_deterministic (hP : IsTable G P) (hC : Consistent G P)
    (hD : ∀ i j, G.Adj i j → ∀ a b, P i j a b = 0 ∨ P i j a b = 1) : IsDistance G P 0 := by
  classical
  let x : V → Bool := fun i => decide (varShare G P i = 1)
  refine isDistance_zero_iff.2 ⟨fun y => if y = x then 1 else 0,
    ⟨fun y => by split_ifs <;> norm_num, by simp⟩, fun i j h => ?_⟩
  have h1 := varShare_eq hC h
  have h2 := varShare_eq hC h.symm
  have hx : ∀ i, x i = decide (varShare G P i = 1) := fun _ => rfl
  have ht := hP.total i j h
  simp only [Fintype.sum_bool] at h1 h2 ht
  rw [hP.symm i j h, hP.symm i j h] at h2
  funext a b
  have h3 : tableOf (fun y => if y = x then (1 : ℚ) else 0) i j a b
      = if x i = a ∧ x j = b then 1 else 0 := by
    unfold tableOf
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    simp
  rw [h3, hx, hx, ← h1, ← h2]
  rcases hD i j h true true with a1 | a1 <;> rcases hD i j h true false with a2 | a2 <;>
    rcases hD i j h false true with a3 | a3 <;> rcases hD i j h false false with a4 | a4 <;>
    rw [a1, a2, a3, a4] at ht <;> norm_num at ht <;>
    cases a <;> cases b <;> simp [a1, a2, a3, a4]

end Degenerate

/-! ### Tables on the triangle -/

section Triangle

/-- A balanced triangle given by its three differences. -/
def triangle (u v w : ℚ) : Table (Fin 3) Bool := fun i j => pairTable (1 / 2) (1 / 2)
  (if i = j then 0 else if i.val + j.val = 1 then u else if i.val + j.val = 3 then v else w)

theorem triangle_spec {u v w : ℚ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) :
    IsTable (SimpleGraph.cycleGraph 3) (triangle u v w) ∧
      Balanced (SimpleGraph.cycleGraph 3) (triangle u v w) := by
  have h : ∀ i j : Fin 3, ∀ a b, 0 ≤ triangle u v w i j a b := by
    intro i j a b
    unfold triangle
    split_ifs <;> cases a <;> cases b <;> simp only [pairTable] <;> linarith [hu.1, hu.2, hv.1, hv.2, hw.1, hw.2]
  refine ⟨⟨fun i j _ => h i j, fun i j _ => ?_, fun i j _ a b => ?_⟩, fun i j _ a => ?_⟩
  · simp only [triangle, pairTable, Fintype.sum_bool]; ring
  · unfold triangle; rw [pairTable_swap, add_comm i.val j.val]; simp only [eq_comm]
  · cases a <;> simp only [triangle, pairTable, Fintype.sum_bool] <;> ring

theorem triangle_excess {u v w : ℚ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1)
    (s : Fin 3 → Bool) : excess (triangle u v w) s = (1 - ((if s 0 then u else 1 - u)
      + (if s 1 then v else 1 - v) + (if s 2 then w else 1 - w))) / 3 := by
  rw [excess_eq (by norm_num) (triangle_spec hu hv hw).1, Fin.sum_univ_three]
  rw [show triangle u v w 0 (0 + 1) = pairTable (1 / 2) (1 / 2) u from rfl,
    show triangle u v w 1 (1 + 1) = pairTable (1 / 2) (1 / 2) v from rfl,
    show triangle u v w 2 (2 + 1) = pairTable (1 / 2) (1 / 2) w from rfl]
  simp only [miss_pairTable]
  norm_num

/-- The distance of a balanced triangle: the worst of its four sign patterns. -/
theorem triangle_distance {u v w : ℚ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ 1) (d : ℚ) :
    IsDistance (SimpleGraph.cycleGraph 3) (triangle u v w) d ↔
      IsGreatest {0, (u + v + w - 2) / 3, (u - v - w) / 3, (v - u - w) / 3, (w - u - v) / 3} d := by
  rw [cycle_distance_eq_greatest (by norm_num) (triangle_spec hu hv hw).1
    (triangle_spec hu hv hw).2.consistent]
  have h : ({0} ∪ {r | ∃ s : Fin 3 → Bool, OddSigns s ∧ excess (triangle u v w) s = r} : Set ℚ)
      = {0, (u + v + w - 2) / 3, (u - v - w) / 3, (v - u - w) / 3, (w - u - v) / 3} := by
    ext r
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, Set.mem_insert_iff]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      rw [triangle_excess hu hv hw]
      unfold OddSigns at hs
      rw [Fin.prod_univ_three] at hs
      cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;> rw [h0, h1, h2] at hs <;>
        norm_num [spin] at hs
      · left; simp; ring
      · right; left; simp; ring
      · right; right; left; simp; ring
      · right; right; right; simp; ring
    · have mk : ∀ s : Fin 3 → Bool, (spin (s 0) * spin (s 1) * spin (s 2) = -1) → OddSigns s :=
        fun s h => by unfold OddSigns; rw [Fin.prod_univ_three]; exact h
      rintro (rfl | rfl | rfl | rfl)
      · refine ⟨![false, false, false], mk _ (by norm_num [spin]), ?_⟩
        rw [triangle_excess hu hv hw]; simp; ring
      · refine ⟨![false, true, true], mk _ (by norm_num [spin]), ?_⟩
        rw [triangle_excess hu hv hw]; simp; ring
      · refine ⟨![true, false, true], mk _ (by norm_num [spin]), ?_⟩
        rw [triangle_excess hu hv hw]; simp; ring
      · refine ⟨![true, true, false], mk _ (by norm_num [spin]), ?_⟩
        rw [triangle_excess hu hv hw]; simp; ring
  rw [h]

/-- On the boundary of a cycle condition the distance is exactly zero: here the condition of the
signs `(-,-,-)` holds with equality. -/
theorem boundary_distance :
    IsDistance (SimpleGraph.cycleGraph 3) (triangle (2 / 3) (2 / 3) (2 / 3)) 0 ∧
      excess (triangle (2 / 3) (2 / 3) (2 / 3)) (fun _ => false) = 0 := by
  constructor
  · rw [triangle_distance (by norm_num) (by norm_num) (by norm_num)]
    constructor
    · simp
    · rintro r (rfl | rfl | rfl | rfl | rfl) <;> norm_num
  · rw [triangle_excess (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Exchange the two values of the variables that `f` marks. -/
def relabel {V : Type} (f : V → Bool) (P : Table V Bool) : Table V Bool :=
  fun i j a b => P i j (xor (f i) a) (xor (f j) b)

/-- **The converse fails.** Two balanced triangles have the same distance on every cycle, once zero
and once positive, and no exchange of values takes one to the other. -/
theorem distances_do_not_determine_table :
    (IsDistance (SimpleGraph.cycleGraph 3) (triangle (1 / 2) (1 / 2) (1 / 2)) 0 ∧
      IsDistance (SimpleGraph.cycleGraph 3) (triangle (1 / 4) (1 / 4) (1 / 4)) 0 ∧
      ∀ f, relabel f (triangle (1 / 2) (1 / 2) (1 / 2)) 0 1 ≠ triangle (1 / 4) (1 / 4) (1 / 4) 0 1) ∧
    (IsDistance (SimpleGraph.cycleGraph 3) (triangle 1 1 (1 / 2)) (1 / 6) ∧
      IsDistance (SimpleGraph.cycleGraph 3) (triangle (5 / 6) (5 / 6) (5 / 6)) (1 / 6) ∧
      ∀ f, relabel f (triangle 1 1 (1 / 2)) 0 1 ≠ triangle (5 / 6) (5 / 6) (5 / 6) 0 1) := by
  refine ⟨⟨?_, ?_, by decide +kernel⟩, ?_, ?_, by decide +kernel⟩ <;>
    rw [triangle_distance (by norm_num) (by norm_num) (by norm_num)] <;>
    refine ⟨by norm_num, ?_⟩ <;> rintro r (rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- What does hold: exchanging values never changes a distance. -/
theorem relabel_distance {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : Table V Bool} (f : V → Bool) {d : ℚ} :
    IsDistance G (relabel f P) d ↔ IsDistance G P d := by
  have key : ∀ (P : Table V Bool) (μ : (V → Bool) → ℚ), IsAccount μ →
      ∃ ν, IsAccount ν ∧ tableDist G (relabel f P) (tableOf ν) = tableDist G P (tableOf μ) := by
    intro P μ hμ
    let e : (V → Bool) ≃ (V → Bool) :=
      ⟨fun x i => xor (f i) (x i), fun x i => xor (f i) (x i), fun x => by funext i; simp,
        fun x => by funext i; simp⟩
    refine ⟨fun x => μ (e x), ⟨fun x => hμ.nonneg _, (e.sum_comp μ).trans hμ.total⟩, ?_⟩
    have h1 : ∀ i j, tableOf (fun x => μ (e x)) i j = relabel f (tableOf μ) i j := by
      intro i j; funext a b
      unfold relabel tableOf
      rw [← e.sum_comp fun x => if x i = xor (f i) a ∧ x j = xor (f j) b then μ x else 0]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : (e x i = xor (f i) a ∧ e x j = xor (f j) b) ↔ (x i = a ∧ x j = b) := by
        simp only [e, Equiv.coe_fn_mk]
        cases f i <;> cases f j <;> cases x i <;> cases x j <;> cases a <;> cases b <;> simp
      simp only [this]
    have h2 : ∀ i j, tv (relabel f P i j) (tableOf (fun x => μ (e x)) i j)
        = tv (P i j) (tableOf μ i j) := by
      intro i j
      rw [h1]
      unfold tv relabel
      congr 1
      cases f i <;> cases f j <;> simp only [Fintype.sum_bool, Bool.false_bne, Bool.true_bne,
        Bool.not_true, Bool.not_false] <;> ring
    refine le_antisymm (tableDist_le_iff.2 ⟨tableDist_nonneg _ _ _, fun i j h => ?_⟩)
      (tableDist_le_iff.2 ⟨tableDist_nonneg _ _ _, fun i j h => ?_⟩)
    · rw [h2]; exact tv_le_tableDist _ _ h
    · rw [← h2]; exact tv_le_tableDist _ _ h
  have hinv : relabel f (relabel f P) = P := by
    funext i j a b; simp [relabel]
  have one : ∀ (P : Table V Bool), IsDistance G P d → IsDistance G (relabel f P) d := by
    intro P h
    obtain ⟨μ, hμ, hd⟩ := h.1
    obtain ⟨ν, hν, h1⟩ := key P μ hμ
    refine isDistance_of hν (h1.trans hd).le fun κ hκ => ?_
    obtain ⟨κ', hκ', h2⟩ := key (relabel f P) κ hκ
    rw [← h2, show relabel f (relabel f P) = P by funext i j a b; simp [relabel]]
    exact h.le hκ'
  exact ⟨fun h => hinv ▸ one _ h, one P⟩

/-- Three certain pairs that cannot be read together: `(+,+)`, `(-,+)`, `(+,-)` around the cycle. -/
def clash : Table (Fin 3) Bool := fun i j a b =>
  let v : Fin 3 → Fin 3 → Bool := fun i j =>
    match i.val, j.val with
    | 1, 2 => false
    | 0, 2 => false
    | _, _ => true
  if v i j = a ∧ v j i = b then 1 else 0

/-- **Without consistency the cycle conditions say nothing.** `clash` meets every one of them, and
its distance is `1/2`. -/
theorem clash_distance :
    IsTable (SimpleGraph.cycleGraph 3) clash ∧ ¬ Consistent (SimpleGraph.cycleGraph 3) clash ∧
      (∀ s, OddSigns s → excess clash s ≤ 0) ∧
      IsDistance (SimpleGraph.cycleGraph 3) clash (1 / 2) := by
  have hT : IsTable (SimpleGraph.cycleGraph 3) clash :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  refine ⟨hT, fun h => ?_, by unfold OddSigns; decide +kernel, ?_⟩
  · have := h 1 0 2 (by decide) (by decide) true
    revert this; decide +kernel
  · refine isDistance_of (μ := fun x => (if x = ![true, true, true] then 1 / 2 else 0)
      + if x = ![false, false, true] then 1 / 2 else 0)
      ⟨by decide +kernel, by decide +kernel⟩
      (tableDist_le_iff.2 ⟨by norm_num, by decide +kernel⟩) fun ν hν => ?_
    have h := unmeetable_lower_bound hT (ι := Bool) (fun k => if k then (1, 0) else (1, 2))
      (by decide) (fun k a _ => a = k) (fun x => ⟨!(x 1), by cases hx : x 1 <;> simp [hx]⟩) hν
    have h1 : (∑ k : Bool, ∑ a, ∑ b, if a = k then clash (if k then ((1 : Fin 3), (0 : Fin 3)) else (1, 2)).1
        (if k then ((1 : Fin 3), (0 : Fin 3)) else (1, 2)).2 a b else 0) = 2 := by decide +kernel
    rw [h1, Fintype.card_bool] at h
    push_cast at h
    linarith

end Triangle

open Finset


/-! ## 14. Variables with any finite set of values, on the cycle -/

section Values

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} [NeZero n]

theorem tv_le_one {p q : X → X → ℚ} (hp : ∀ a b, 0 ≤ p a b) (hq : ∀ a b, 0 ≤ q a b)
    (h1 : ∑ a, ∑ b, p a b = 1) (h2 : ∑ a, ∑ b, q a b = 1) : tv p q ≤ 1 := by
  have h : ∑ a, ∑ b, |p a b - q a b| ≤ ∑ a, ∑ b, (p a b + q a b) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      rw [abs_le]; constructor <;> linarith [hp a b, hq a b]
  simp only [Finset.sum_add_distrib, h1, h2] at h
  unfold tv; linarith

theorem tv_swap (p q : X → X → ℚ) : tv (fun a b => p b a) (fun a b => q b a) = tv p q := by
  unfold tv; rw [Finset.sum_comm]

/-- On a cycle it is enough to look at the edges from `i` to `i + 1`. -/
theorem cycle_tableDist_le (hn : 3 ≤ n) {P : Table (Fin n) X}
    (hP : IsTable (SimpleGraph.cycleGraph n) P) {μ : (Fin n → X) → ℚ} {d : ℚ} (hd : 0 ≤ d)
    (h : ∀ i, tv (P i (i + 1)) (tableOf μ i (i + 1)) ≤ d) :
    tableDist (SimpleGraph.cycleGraph n) P (tableOf μ) ≤ d := by
  refine tableDist_le_iff.2 ⟨hd, fun i j hij => ?_⟩
  rcases eq_next_of_adj hn hij with rfl | rfl
  · exact h i
  · have h1 : P (j + 1) j = fun a b => P j (j + 1) b a := by
      funext a b; exact hP.symm _ _ hij.symm b a |>.symm ▸ rfl
    have h2 : tableOf μ (j + 1) j = fun a b => tableOf μ j (j + 1) b a := by
      funext a b; exact tableOf_symm μ j (j + 1) b a
    rw [h1, h2, tv_swap]; exact h j

/-- Cut the cycle at each edge in turn and take the average: the error is spread evenly. -/
theorem cut_average (hn : 3 ≤ n) {P : Table (Fin n) X}
    (hP : IsTable (SimpleGraph.cycleGraph n) P) {μ : Fin n → (Fin n → X) → ℚ} {e : ℚ}
    (hμ : ∀ k, IsAccount (μ k))
    (h1 : ∀ k i, i ≠ k → tableOf (μ k) i (i + 1) = P i (i + 1))
    (h2 : ∀ k, tv (P k (k + 1)) (tableOf (μ k) k (k + 1)) ≤ e) :
    IsAccount (fun x => (∑ k, μ k x) / n) ∧
      tableDist (SimpleGraph.cycleGraph n) P (tableOf fun x => (∑ k, μ k x) / n) ≤ e / n := by
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.2 (by omega)
  have he : 0 ≤ e := (tv_nonneg _ _).trans (h2 0)
  refine ⟨⟨fun x => div_nonneg (Finset.sum_nonneg fun k _ => (hμ k).nonneg x) hn0.le, ?_⟩,
    cycle_tableDist_le hn hP (div_nonneg he hn0.le) fun i => ?_⟩
  · rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl fun k _ => (hμ k).total]
    simp [hn0.ne']
  · have h3 : ∀ a b, tableOf (fun x => (∑ k, μ k x) / n) i (i + 1) a b
        = (∑ k, tableOf (μ k) i (i + 1) a b) / n := by
      intro a b
      unfold tableOf
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    have h4 : ∀ a b, P i (i + 1) a b - tableOf (fun x => (∑ k, μ k x) / n) i (i + 1) a b
        = (P i (i + 1) a b - tableOf (μ i) i (i + 1) a b) / n := by
      intro a b
      have h5 : ∑ k, (P i (i + 1) a b - tableOf (μ k) i (i + 1) a b)
          = P i (i + 1) a b - tableOf (μ i) i (i + 1) a b :=
        Finset.sum_eq_single i (fun k _ hk => by rw [h1 k i hk.symm, sub_self]) (by simp)
      rw [h3, ← h5, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have h6 : tv (P i (i + 1)) (tableOf (fun x => (∑ k, μ k x) / n) i (i + 1))
        = tv (P i (i + 1)) (tableOf (μ i) i (i + 1)) / n := by
      unfold tv
      simp only [h4, abs_div, abs_of_pos hn0, ← Finset.sum_div]
      ring
    rw [h6]
    exact div_le_div_of_nonneg_right (h2 i) hn0.le

theorem ofNat_inj_of_lt {i j : ℕ} (hi : i < n) (hj : j < n) (h : Fin.ofNat n i = Fin.ofNat n j) :
    i = j := by
  have := congrArg Fin.val h
  simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this

/-- Draw the variable `w` again so that its pair with `i` is `p`. Pairs without `w` are kept. -/
theorem extend_account {V : Type} [Fintype V] [DecidableEq V] {μ : (V → X) → ℚ} (hμ : IsAccount μ)
    {i w : V} (hw : i ≠ w) {p : X → X → ℚ} (hp : ∀ a b, 0 ≤ p a b)
    (hm : ∀ a, ∑ x, (if x i = a then μ x else 0) = ∑ b, p a b) :
    ∃ μ', IsAccount μ' ∧ (∀ k l, k ≠ w → l ≠ w → tableOf μ' k l = tableOf μ k l) ∧
      tableOf μ' i w = p := by
  let K : (V → X) → X → ℚ := fun x c => p (x i) c / ∑ b, p (x i) b
  have hK : ∀ x c d, K (Function.update x w c) d = K x d := fun x c d => by
    simp only [K, Function.update_of_ne hw]
  have h0 : ∀ x c, 0 ≤ K x c := fun x c =>
    div_nonneg (hp _ _) (Finset.sum_nonneg fun b _ => hp _ _)
  have hK1 : ∀ x, μ x ≠ 0 → ∑ c, K x c = 1 := fun x hx => by
    simp only [K, ← Finset.sum_div]
    refine div_self fun h => hx (le_antisymm ?_ (hμ.nonneg x))
    rw [← h, ← hm]
    have h4 := Finset.single_le_sum (s := univ) (f := fun y => if y i = x i then μ y else 0)
      (fun y _ => by split_ifs <;> [exact hμ.nonneg y; exact le_rfl]) (mem_univ x)
    simpa only [ite_true] using h4
  refine ⟨resample μ w K, isAccount_resample hμ w K hK h0 hK1,
    fun k l hk hl => tableOf_resample_keep w K hK hK1 hk hl, ?_⟩
  funext a c
  rw [tableOf_resample_new _ K hK hw]
  have h3 : ∀ x : V → X, (if x i = a then μ x * K x c else 0)
      = (if x i = a then μ x else 0) * (p a c / ∑ b, p a b) := by
    intro x; split_ifs with h
    · simp only [K, h]
    · simp
  rw [Finset.sum_congr rfl fun x _ => h3 x, ← Finset.sum_mul, hm]
  by_cases hz : ∑ b, p a b = 0
  · rw [hz, zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => hp _ _).1 hz c (mem_univ c)).symm
  · field_simp

/-- **An open chain always has an account.** With the pair after `k` left out, the rest of a
consistent table on the cycle comes from one account, for any finite set of values. -/
theorem open_chain_account (hn : 3 ≤ n) {P : Table (Fin n) X}
    (hP : IsTable (SimpleGraph.cycleGraph n) P) (hC : Consistent (SimpleGraph.cycleGraph n) P)
    (k : Fin n) : ∃ μ, IsAccount μ ∧ ∀ i, i ≠ k → tableOf μ i (i + 1) = P i (i + 1) := by
  let v : ℕ → Fin n := fun t => k + 1 + Fin.ofNat n t
  have hv : ∀ t, v (t + 1) = v t + 1 := fun t => by
    simp only [v]; rw [ofNat_succ, ← add_assoc]
  have hne : ∀ s t, s < n → t < n → s ≠ t → v s ≠ v t := fun s t hs ht hst h =>
    hst (ofNat_inj_of_lt hs ht (add_left_cancel h))
  have main : ∀ t, t < n → ∃ μ, IsAccount μ ∧
      (∀ j, j < t → tableOf μ (v j) (v j + 1) = P (v j) (v j + 1)) ∧
      ∀ a, ∑ x, (if x (v t) = a then μ x else 0) = ∑ b, P (v t) (v t + 1) a b := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun x => ∑ a, if x = fun _ => a then ∑ b, P (v 0) (v 0 + 1) a b else 0,
        ⟨fun x => Finset.sum_nonneg fun a _ => ?_, ?_⟩, fun j hj => absurd hj (Nat.not_lt_zero j),
        fun a => ?_⟩
      · split_ifs
        · exact Finset.sum_nonneg fun b _ => hP.nonneg _ _ (adj_next hn _) _ _
        · exact le_rfl
      · rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact hP.total _ _ (adj_next hn _)
      · have h1 : ∀ x : Fin n → X, (if x (v 0) = a then
            ∑ a, (if x = fun _ => a then ∑ b, P (v 0) (v 0 + 1) a b else 0) else 0)
            = if x = fun _ => a then ∑ b, P (v 0) (v 0 + 1) a b else 0 := by
          intro x
          split_ifs with h1 h2 h2
          · rw [Finset.sum_eq_single a (fun c _ hc => ite_eq_right fun h => hc ?_) (by simp)]
            · rw [ite_eq_left h2]
            · rw [h] at h1; exact h1
          · refine Finset.sum_eq_zero fun c _ => ite_eq_right fun h => h2 ?_
            rw [h] at h1 ⊢; rw [← h1]
          · exact absurd (by rw [h2]) h1
          · rfl
        rw [Finset.sum_congr rfl fun x _ => h1 x]
        simp
    | succ t ih =>
      intro ht
      obtain ⟨μ, hμ, h1, h2⟩ := ih (by omega)
      have hadj := adj_next hn (v t)
      have hw : v t ≠ v t + 1 := hadj.ne
      obtain ⟨ν, hν, h3, hnew⟩ := extend_account hμ hw (hP.nonneg _ _ hadj) h2
      refine ⟨ν, hν, fun j hj => ?_, fun a => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [h3, h1 j hj]
          · rw [← hv]; exact hne _ _ (by omega) (by omega) (by omega)
          · rw [← hv, ← hv]; exact hne _ _ (by omega) (by omega) (by omega)
        · exact hnew
      · rw [hv]
        have h4 := tableOf_margin ν (v t + 1) (v t) a
        rw [← h4, ← hC _ _ _ hadj.symm (adj_next hn _) a]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [tableOf_symm, hnew, hP.symm _ _ hadj]
  obtain ⟨μ, hμ, h1, _⟩ := main (n - 1) (by omega)
  refine ⟨μ, hμ, fun i hi => ?_⟩
  have h3 : v (i - (k + 1)).val = i := by
    simp only [v]; rw [ofNat_val']; abel
  have h4 : (i - (k + 1)).val < n - 1 := by
    have h5 := (i - (k + 1)).isLt
    by_contra h6
    have h7 : (i - (k + 1)).val = n - 1 := by omega
    have h8 := hv (n - 1)
    rw [show n - 1 + 1 = n by omega, ← h7, h3] at h8
    refine hi (add_right_cancel (b := 1) ?_)
    rw [← h8]
    simp only [v]
    rw [show Fin.ofNat n n = 0 by apply Fin.ext; simp, add_zero]
  have h9 := h1 _ h4
  rwa [h3] at h9

/-- **A bound that does not depend on the number of values.** Every consistent table on a cycle of
length `n` lies within `1 / n` of an account. -/
theorem cycle_distance_le (hn : 3 ≤ n) {P : Table (Fin n) X}
    (hP : IsTable (SimpleGraph.cycleGraph n) P) (hC : Consistent (SimpleGraph.cycleGraph n) P) :
    ∃ μ, IsAccount μ ∧ tableDist (SimpleGraph.cycleGraph n) P (tableOf μ) ≤ 1 / n := by
  choose μ h1 h2 using open_chain_account hn hP hC
  refine ⟨_, cut_average hn hP h1 h2 fun k => ?_⟩
  exact tv_le_one (hP.nonneg _ _ (adj_next hn k)) (tableOf_nonneg (h1 k).nonneg _ _)
    (hP.total _ _ (adj_next hn k)) ((tableOf_total _ _ _).trans (h1 k).total)

/-! ### Tables that follow bijections -/

/-- An account made of the assignments `f c` with weights `w c`. -/
def spread {C : Type} [Fintype C] (w : C → ℚ) (f : C → Fin n → X) : (Fin n → X) → ℚ :=
  fun x => ∑ c, if f c = x then w c else 0

theorem isAccount_spread {C : Type} [Fintype C] {w : C → ℚ} (h0 : ∀ c, 0 ≤ w c)
    (h1 : ∑ c, w c = 1) (f : C → Fin n → X) : IsAccount (spread w f) := by
  refine ⟨fun x => Finset.sum_nonneg fun c _ => by split_ifs <;> [exact h0 c; exact le_rfl], ?_⟩
  unfold spread
  rw [Finset.sum_comm, ← h1]
  exact Finset.sum_congr rfl fun c _ => by simp

theorem tableOf_spread {C : Type} [Fintype C] (w : C → ℚ) (f : C → Fin n → X) (i j : Fin n)
    (a b : X) : tableOf (spread w f) i j a b = ∑ c, if f c i = a ∧ f c j = b then w c else 0 := by
  unfold tableOf spread
  have h : ∀ x : Fin n → X, (if x i = a ∧ x j = b then ∑ c, (if f c = x then w c else 0) else 0)
      = ∑ c, if f c = x then (if f c i = a ∧ f c j = b then w c else 0) else 0 := by
    intro x
    split_ifs with h
    · refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (h1 ▸ h) h2
      · rfl
    · refine (Finset.sum_eq_zero fun c _ => ?_).symm
      split_ifs with h1 h2
      · exact absurd (h1 ▸ h2) h
      · rfl
      · rfl
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => by simp

/-- Two pairs drawn from one source differ in total variation by at most the weight on which they
differ. -/
theorem tv_coupled {C : Type} [Fintype C] {w : C → ℚ} (h0 : ∀ c, 0 ≤ w c) (u v u' v' : C → X) :
    tv (fun a b => ∑ c, if u c = a ∧ v c = b then w c else 0)
      (fun a b => ∑ c, if u' c = a ∧ v' c = b then w c else 0)
      ≤ ∑ c, if u c = u' c ∧ v c = v' c then 0 else w c := by
  have h1 : ∀ a b, |(∑ c, if u c = a ∧ v c = b then w c else 0)
      - ∑ c, if u' c = a ∧ v' c = b then w c else 0|
      ≤ ∑ c, if u c = u' c ∧ v c = v' c then 0 else
        (if u c = a ∧ v c = b then w c else 0) + if u' c = a ∧ v' c = b then w c else 0 := by
    intro a b
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    by_cases h : u c = u' c ∧ v c = v' c
    · rw [ite_eq_left h, h.1, h.2, sub_self, abs_zero]
    · rw [ite_eq_right h, abs_le]
      have := h0 c
      constructor <;> split_ifs <;> linarith
  have h2 := Finset.sum_le_sum fun a (_ : a ∈ univ) => Finset.sum_le_sum fun b (_ : b ∈ univ) => h1 a b
  have h3 : ∑ a, ∑ b, ∑ c, (if u c = u' c ∧ v c = v' c then 0 else
        (if u c = a ∧ v c = b then w c else 0) + if u' c = a ∧ v' c = b then w c else 0)
      = ∑ c, if u c = u' c ∧ v c = v' c then 0 else 2 * w c := by
    have one : ∀ (p q : X) (z : ℚ), ∑ a, ∑ b, (if p = a ∧ q = b then z else 0) = z := by
      intro p q z
      rw [Finset.sum_eq_single p (fun a _ ha => by simp [ha.symm]) (by simp),
        Finset.sum_eq_single q (fun b _ hb => by simp [hb.symm]) (by simp)]
      simp
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : u c = u' c ∧ v c = v' c
    · simp [h]
    · simp only [ite_eq_right h, Finset.sum_add_distrib, one]; ring
  rw [h3] at h2
  have h4 : ∑ c, (if u c = u' c ∧ v c = v' c then 0 else 2 * w c)
      = 2 * ∑ c, if u c = u' c ∧ v c = v' c then 0 else w c := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
  unfold tv
  linarith

theorem tableOf_event (ν : (Fin n → X) → ℚ) (i j : Fin n) (R : X → X → Prop)
    [∀ a b, Decidable (R a b)] : ∑ a, ∑ b, (if R a b then tableOf ν i j a b else 0)
      = ∑ x, if R (x i) (x j) then ν x else 0 := by
  have h : ∀ a b, (if R a b then tableOf ν i j a b else 0)
      = ∑ x, if x i = a ∧ x j = b then (if R (x i) (x j) then ν x else 0) else 0 := by
    intro a b
    unfold tableOf
    split_ifs with h
    · refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (h1.1 ▸ h1.2 ▸ h) h2
      · rfl
    · refine (Finset.sum_eq_zero fun x _ => ?_).symm
      split_ifs with h1 h2
      · exact absurd (h1.1 ▸ h1.2 ▸ h2) h
      · rfl
      · rfl
  simp only [h]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (x i) (fun a _ ha => by simp [ha.symm]) (by simp),
    Finset.sum_eq_single (x j) (fun b _ hb => by simp [hb.symm]) (by simp)]
  simp

/-- Follow the bijections `π` for `k` steps from the vertex `0`. -/
def carry (π : Fin n → X ≃ X) : ℕ → X ≃ X
  | 0 => Equiv.refl X
  | k + 1 => (carry π k).trans (π (Fin.ofNat n k))

theorem carry_last {π : Fin n → X ≃ X} {i : Fin n} (h : i.val + 1 = n) :
    carry π n = (carry π i.val).trans (π i) := by
  have h1 : ∀ m, m = i.val + 1 → carry π m = (carry π i.val).trans (π i) := by
    rintro _ rfl; rw [carry, ofNat_val']
  exact h1 n h.symm

/-- The probability that one trip round the cycle does not return to its start. -/
def movedMass (P : Table (Fin n) X) (π : Fin n → X ≃ X) : ℚ :=
  ∑ a, if carry π n a = a then 0 else ∑ b, P 0 (0 + 1) a b

section Follow

variable {P : Table (Fin n) X} {π : Fin n → X ≃ X}

theorem follow_pair (hn : 3 ≤ n) (hπ : ∀ i a b, P i (i + 1) a b ≠ 0 → b = π i a) (i : Fin n)
    (a b : X) : P i (i + 1) a b = if b = π i a then ∑ b, P i (i + 1) a b else 0 := by
  split_ifs with h
  · subst h
    exact (Finset.sum_eq_single (π i a) (fun b _ hb => by
      by_contra h; exact hb (hπ i a b h)) (by simp)).symm
  · by_contra h'; exact h (hπ i a b h')

/-- Each step carries the single distribution to the next one. -/
theorem follow_step (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P)
    (hπ : ∀ i a b, P i (i + 1) a b ≠ 0 → b = π i a) (i : Fin n) (a : X) :
    ∑ b, P (i + 1) (i + 1 + 1) (π i a) b = ∑ b, P i (i + 1) a b := by
  rw [← hC _ _ _ (adj_next hn i).symm (adj_next hn (i + 1)) (π i a)]
  rw [Finset.sum_congr rfl fun b _ => hP.symm _ _ (adj_next hn i) b (π i a)]
  rw [Finset.sum_eq_single a (fun c _ hc => ?_) (by simp)]
  · rw [follow_pair hn hπ i a, ite_eq_left rfl]
  · by_contra h; exact hc ((π i).injective (hπ i c _ h)).symm

theorem follow_around (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P)
    (hπ : ∀ i a b, P i (i + 1) a b ≠ 0 → b = π i a) (k : ℕ) (a : X) :
    ∑ b, P (Fin.ofNat n k) (Fin.ofNat n k + 1) (carry π k a) b = ∑ b, P 0 (0 + 1) a b := by
  induction k with
  | zero => rw [show Fin.ofNat n 0 = 0 by apply Fin.ext; simp]; rfl
  | succ k ih => rw [ofNat_succ, ← ih]; exact follow_step hn hP hC hπ _ _

/-- The values at `i` when the trip that starts at `0` breaks the pair after `k`. -/
def cutTurn (π : Fin n → X ≃ X) (k i : Fin n) : X ≃ X :=
  if i.val ≤ k.val then carry π i.val else (carry π n).symm.trans (carry π i.val)

theorem cutTurn_next (hn : 3 ≤ n) {k i : Fin n} (h : i ≠ k) (c : X) :
    cutTurn π k (i + 1) c = π i (cutTurn π k i c) := by
  have h1 : i.val ≠ k.val := fun h' => h (Fin.ext h')
  rcases next_val hn i with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have h4 : carry π (i.val + 1) = (carry π i.val).trans (π i) := by
      rw [carry, ofNat_val']
    unfold cutTurn
    rw [h3, h4]
    by_cases h5 : i.val ≤ k.val
    · rw [ite_eq_left h5, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right h5, ite_eq_right (by omega)]; rfl
  · have h4 : carry π n = (carry π i.val).trans (π i) := carry_last h2
    have h5 := k.isLt
    unfold cutTurn
    rw [h3, ite_eq_left (Nat.zero_le _), ite_eq_right (by omega)]
    change c = ((carry π i.val).trans (π i)) ((carry π n).symm c)
    rw [← h4, Equiv.apply_symm_apply]

theorem follow_cutTurn (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P)
    (hπ : ∀ i a b, P i (i + 1) a b ≠ 0 → b = π i a) (k i : Fin n) (c : X) :
    ∑ b, P i (i + 1) (cutTurn π k i c) b = ∑ b, P 0 (0 + 1) c b := by
  have h1 := fun c => follow_around hn hP hC hπ i.val c
  rw [ofNat_val'] at h1
  unfold cutTurn
  split_ifs
  · exact h1 c
  · refine (h1 _).trans ?_
    have h2 := follow_around hn hP hC hπ n ((carry π n).symm c)
    rw [show Fin.ofNat n n = 0 by apply Fin.ext; simp, Equiv.apply_symm_apply] at h2
    exact h2.symm

theorem cutTurn_table (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P)
    (hπ : ∀ i a b, P i (i + 1) a b ≠ 0 → b = π i a) (k i : Fin n) (a b : X) :
    P i (i + 1) a b = ∑ c, if cutTurn π k i c = a ∧ π i (cutTurn π k i c) = b
      then ∑ b, P 0 (0 + 1) c b else 0 := by
  rw [follow_pair hn hπ]
  refine Eq.symm ?_
  rw [Finset.sum_eq_single ((cutTurn π k i).symm a) (fun c _ hc => ?_) (by simp)]
  · rw [Equiv.apply_symm_apply, ← follow_cutTurn hn hP hC hπ k i, Equiv.apply_symm_apply]
    simp only [true_and, eq_comm]
  · refine ite_eq_right fun h => hc ?_
    rw [← h.1, Equiv.symm_apply_apply]

/-- **Tables that follow bijections, upper half.** Break the trip once, at a random pair. -/
theorem follow_upper (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P)
    (hπ : ∀ i a b, P i (i + 1) a b ≠ 0 → b = π i a) :
    ∃ μ, IsAccount μ ∧
      tableDist (SimpleGraph.cycleGraph n) P (tableOf μ) ≤ movedMass P π / n := by
  have h0 : ∀ c, 0 ≤ ∑ b, P 0 (0 + 1) c b := fun c =>
    Finset.sum_nonneg fun b _ => hP.nonneg _ _ (adj_next hn 0) _ _
  let μ : Fin n → (Fin n → X) → ℚ := fun k =>
    spread (fun c => ∑ b, P 0 (0 + 1) c b) fun c i => cutTurn π k i c
  have h1 : ∀ k, IsAccount (μ k) := fun k => isAccount_spread h0 (hP.total _ _ (adj_next hn 0)) _
  refine ⟨_, cut_average hn hP h1 (fun k i hik => ?_) fun k => ?_⟩
  · funext a b
    rw [tableOf_spread, cutTurn_table hn hP hC hπ k i a b]
    simp only [cutTurn_next hn hik]
  · have h2 : P k (k + 1) = fun a b => ∑ c, if cutTurn π k k c = a ∧ π k (cutTurn π k k c) = b
        then ∑ b, P 0 (0 + 1) c b else 0 := by
      funext a b; exact cutTurn_table hn hP hC hπ k k a b
    have h3 : tableOf (μ k) k (k + 1) = fun a b => ∑ c, if cutTurn π k k c = a ∧
        cutTurn π k (k + 1) c = b then ∑ b, P 0 (0 + 1) c b else 0 := by
      funext a b; exact tableOf_spread _ _ _ _ _ _
    rw [h2, h3]
    refine (tv_coupled h0 _ _ _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    by_cases h4 : carry π n c = c
    · rw [ite_eq_left h4]
      refine (ite_eq_left ⟨rfl, ?_⟩).le
      have h5 : (carry π n).symm c = c := by rw [Equiv.symm_apply_eq]; exact h4.symm
      have h6 : cutTurn π k k c = carry π k.val c := by unfold cutTurn; simp
      rw [h6]
      rcases next_val hn k with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · unfold cutTurn
        rw [h8, ite_eq_right (by omega), carry, ofNat_val']
        change _ = π k (carry π k.val ((carry π n).symm c))
        rw [h5]
      · unfold cutTurn
        rw [h8, ite_eq_left (Nat.zero_le _)]
        have h9 : carry π n = (carry π k.val).trans (π k) := carry_last h7
        rw [h9] at h4
        exact h4
    · rw [ite_eq_right h4]
      split_ifs
      · exact h0 c
      · exact le_rfl

/-- `a` lies at `i` on a trip that does not return to its start. -/
def Moved (π : Fin n → X ≃ X) (i : Fin n) (a : X) : Prop :=
  carry π n ((carry π i.val).symm a) ≠ (carry π i.val).symm a

instance (π : Fin n → X ≃ X) (i : Fin n) (a : X) : Decidable (Moved π i a) := by
  unfold Moved; infer_instance

theorem moved_next (hn : 3 ≤ n) {i : Fin n} {a : X} (h : Moved π i a) : Moved π (i + 1) (π i a) := by
  unfold Moved at h ⊢
  rcases next_val hn i with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h3, carry, ofNat_val']
    simpa using h
  · have h4 : carry π n = (carry π i.val).trans (π i) := carry_last h2
    have h5 : π i a = carry π n ((carry π i.val).symm a) := by rw [h4]; simp
    rw [h3, h5]
    change carry π n (carry π n _) ≠ carry π n _
    exact fun h' => h ((carry π n).injective h')

/-- No assignment keeps every pair of a trip that does not return. -/
theorem moved_breaks (hn : 3 ≤ n) (x : Fin n → X)
    (h : ∀ i, Moved π i (x i) → x (i + 1) = π i (x i)) (i : Fin n) : ¬ Moved π i (x i) := by
  intro hi
  have h1 : ∀ k : ℕ, Moved π (i + Fin.ofNat n k) (x (i + Fin.ofNat n k)) := by
    intro k
    induction k with
    | zero => rwa [show Fin.ofNat n 0 = 0 by apply Fin.ext; simp, add_zero]
    | succ k ih => rw [ofNat_succ, ← add_assoc, h _ ih]; exact moved_next hn ih
  have h2 : ∀ j, Moved π j (x j) := fun j => by
    have := h1 (j - i).val
    rwa [ofNat_val', add_sub_cancel] at this
  have h3 : ∀ k, x (Fin.ofNat n k) = carry π k (x 0) := by
    intro k
    induction k with
    | zero => rw [show Fin.ofNat n 0 = 0 by apply Fin.ext; simp]; rfl
    | succ k ih => rw [ofNat_succ, h _ (h2 _), ih]; rfl
  have h4 := h3 n
  rw [show Fin.ofNat n n = 0 by apply Fin.ext; simp] at h4
  exact h2 0 h4.symm

/-- **Tables that follow bijections: the exact distance.** It is the probability that a trip round
the cycle does not return, divided by the number of edges. -/
theorem follow_distance (hn : 3 ≤ n) (hP : IsTable (SimpleGraph.cycleGraph n) P)
    (hC : Consistent (SimpleGraph.cycleGraph n) P)
    (hπ : ∀ i a b, P i (i + 1) a b ≠ 0 → b = π i a) :
    IsDistance (SimpleGraph.cycleGraph n) P (movedMass P π / n) := by
  obtain ⟨μ, hμ, hle⟩ := follow_upper hn hP hC hπ
  refine isDistance_of hμ hle fun ν hν => ?_
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.2 (by omega)
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have htot : ∀ i, ∑ a, ∑ b, P i (i + 1) a b = ∑ a, ∑ b, tableOf ν i (i + 1) a b := fun i => by
    rw [hP.total _ _ (adj_next hn i), tableOf_total, hν.total]
  -- the kept and the broken pairs on trips that do not return
  have hkept : ∀ i, ∑ a, ∑ b, (if Moved π i a ∧ b = π i a then P i (i + 1) a b else 0)
      = movedMass P π := by
    intro i
    have h1 : ∀ a, ∑ b, (if Moved π i a ∧ b = π i a then P i (i + 1) a b else 0)
        = if Moved π i a then ∑ b, P i (i + 1) a b else 0 := by
      intro a
      split_ifs with h
      · refine Finset.sum_congr rfl fun b _ => ?_
        simp only [h, true_and]
        split_ifs with h2
        · rfl
        · by_contra h3; exact h2 (hπ i a b (Ne.symm h3))
      · simp [h]
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← (carry π i.val).sum_comp]
    unfold movedMass
    refine Finset.sum_congr rfl fun c _ => ?_
    have h2 := follow_around hn hP hC hπ i.val c
    rw [ofNat_val'] at h2
    rw [h2]
    have h4 : Moved π i (carry π i.val c) ↔ ¬ carry π n c = c := by
      unfold Moved; rw [Equiv.symm_apply_apply]
    by_cases h3 : carry π n c = c
    · rw [ite_eq_left h3, ite_eq_right fun h => h4.1 h h3]
    · rw [ite_eq_right h3, ite_eq_left (h4.2 h3)]
  have hbroken : ∀ i, ∑ a, ∑ b, (if Moved π i a ∧ b ≠ π i a then P i (i + 1) a b else 0) = 0 := by
    intro i
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h
    · by_contra h2; exact h.2 (hπ i a b h2)
    · rfl
  have hedge : ∀ i, movedMass P π
      - ∑ x, (if Moved π i (x i) ∧ x (i + 1) = π i (x i) then ν x else 0)
      + (n - 1) * ∑ x, (if Moved π i (x i) ∧ x (i + 1) ≠ π i (x i) then ν x else 0)
      ≤ n * tableDist (SimpleGraph.cycleGraph n) P (tableOf ν) := by
    intro i
    have h1 := event_le_tv (htot i) fun a b => Moved π i a ∧ b = π i a
    have h2 := event_le_tv (htot i).symm fun a b => Moved π i a ∧ b ≠ π i a
    rw [hkept, tableOf_event ν i (i + 1) fun a b => Moved π i a ∧ b = π i a] at h1
    rw [hbroken, tableOf_event ν i (i + 1) fun a b => Moved π i a ∧ b ≠ π i a, tv_comm] at h2
    have h3 := tv_le_tableDist P (tableOf ν) (adj_next hn i)
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (sub_nonneg.2 hn1)
    linarith
  have hcount : ∑ i : Fin n, ∑ x, (if Moved π i (x i) ∧ x (i + 1) = π i (x i) then ν x else 0)
      ≤ (n - 1) * ∑ i : Fin n, ∑ x, (if Moved π i (x i) ∧ x (i + 1) ≠ π i (x i) then ν x else 0) := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun (i : Fin n) (x : Fin n → X) =>
      if Moved π i (x i) ∧ x (i + 1) ≠ π i (x i) then ν x else 0), Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hx := hν.nonneg x
    by_cases h : ∃ i, Moved π i (x i) ∧ x (i + 1) ≠ π i (x i)
    · obtain ⟨j, hj⟩ := h
      have h1 : ν x ≤ ∑ i : Fin n, if Moved π i (x i) ∧ x (i + 1) ≠ π i (x i) then ν x else 0 := by
        have h2 := Finset.single_le_sum (s := univ)
          (f := fun i : Fin n => if Moved π i (x i) ∧ x (i + 1) ≠ π i (x i) then ν x else 0)
          (fun i _ => by split_ifs <;> [exact hx; exact le_rfl]) (mem_univ j)
        simp only [ite_eq_left hj] at h2
        exact h2
      have h3 : ∑ i : Fin n, (if Moved π i (x i) ∧ x (i + 1) = π i (x i) then ν x else 0)
          ≤ (n - 1) * ν x := by
        rw [← Finset.add_sum_erase _ _ (mem_univ j), ite_eq_right fun h' => hj.2 h'.2, zero_add]
        refine (Finset.sum_le_card_nsmul _ _ (ν x) fun i _ => by
          split_ifs <;> [exact le_rfl; exact hx]).trans ?_
        rw [Finset.card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega), Nat.cast_one]
      exact h3.trans (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hn1))
    · have h1 : ∀ i, Moved π i (x i) → x (i + 1) = π i (x i) := fun i hi => by
        by_contra h2; exact h ⟨i, hi, h2⟩
      have h2 := moved_breaks hn x h1
      simp [h2]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => hedge i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [div_le_iff₀ hn0]
  have h5 : (n : ℚ) * movedMass P π
      ≤ n * (n * tableDist (SimpleGraph.cycleGraph n) P (tableOf ν)) := by linarith
  have h6 := le_of_mul_le_mul_left h5 hn0
  linarith

end Follow

/-! ### The bound `1 / n` is reached for every number of values -/

/-- All `m + 2` values equally likely; the pair after `0` moves every value up by one, all other
pairs agree. -/
def shiftTable (m n : ℕ) [NeZero n] : Table (Fin n) (Fin (m + 2)) := fun i j a b =>
  if (if i = 0 ∧ j = 1 then b = a + 1 else if i = 1 ∧ j = 0 then a = b + 1 else a = b)
    then 1 / (m + 2) else 0

theorem shift_distance (m : ℕ) (hn : 3 ≤ n) :
    IsTable (SimpleGraph.cycleGraph n) (shiftTable m n) ∧
      Consistent (SimpleGraph.cycleGraph n) (shiftTable m n) ∧
      IsDistance (SimpleGraph.cycleGraph n) (shiftTable m n) (1 / n) := by
  have hm : (0 : ℚ) < m + 2 := by positivity
  have h10 : (1 : Fin n) ≠ 0 := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  have h01 : (0 : Fin n) ≠ 1 := h10.symm
  have hmargin : ∀ i j a, ∑ b, shiftTable m n i j a b = 1 / (m + 2) := by
    intro i j a
    unfold shiftTable
    by_cases h1 : i = 0 ∧ j = 1
    · simp [h1]
    · by_cases h2 : i = 1 ∧ j = 0
      · have h3 : ∀ b, a = b + 1 ↔ b = a - 1 := fun b => by rw [eq_sub_iff_add_eq, eq_comm]
        simp only [ite_eq_right h1, ite_eq_left h2, h3]
        simp
      · simp only [ite_eq_right h1, ite_eq_right h2]; simp
  have hT : IsTable (SimpleGraph.cycleGraph n) (shiftTable m n) := by
    refine ⟨fun i j _ a b => ?_, fun i j _ => ?_, fun i j _ a b => ?_⟩
    · unfold shiftTable; split_ifs <;> positivity
    · simp only [hmargin, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp
    · unfold shiftTable
      by_cases h1 : i = 0 ∧ j = 1
      · simp [h1, h01, h10]
      · by_cases h2 : i = 1 ∧ j = 0
        · simp [h2, h01, h10]
        · have h3 : ¬ (j = 0 ∧ i = 1) := fun h => h2 ⟨h.2, h.1⟩
          have h4 : ¬ (j = 1 ∧ i = 0) := fun h => h1 ⟨h.2, h.1⟩
          simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, eq_comm]
  have hC : Consistent (SimpleGraph.cycleGraph n) (shiftTable m n) := fun i j k _ _ a => by
    rw [hmargin, hmargin]
  let π : Fin n → Fin (m + 2) ≃ Fin (m + 2) := fun i =>
    if i = 0 then Equiv.addRight 1 else Equiv.refl _
  have hπ : ∀ i a b, shiftTable m n i (i + 1) a b ≠ 0 → b = π i a := by
    intro i a b h
    unfold shiftTable at h
    by_cases h1 : i = 0
    · subst h1
      simp only [zero_add, and_self, ite_true] at h
      by_contra h2
      exact h (ite_eq_right fun h3 => h2 (by simp [π, h3]))
    · have h2 : ¬ (i = 1 ∧ i + 1 = 0) := by
        rintro ⟨rfl, h2⟩
        have := congrArg Fin.val h2
        rcases next_val hn (1 : Fin n) with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [h4] at this; simp at this
        · rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at h3; omega
      have h5 : ¬ (i = 0 ∧ i + 1 = 1) := fun h3 => h1 h3.1
      simp only [ite_eq_right h5, ite_eq_right h2] at h
      by_contra h3
      exact h (ite_eq_right fun h4 => h3 (by simp [π, h1, h4]))
  have hcarry : ∀ k, k < n → ∀ a, carry π (k + 1) a = a + 1 := by
    intro k
    induction k with
    | zero =>
      intro _ a
      simp [carry, π]
    | succ k ih =>
      intro hk a
      have h1 : Fin.ofNat n (k + 1) ≠ 0 := fun h => by
        have := ofNat_inj_of_lt (n := n) hk (by omega : 0 < n)
          (h.trans (by apply Fin.ext; simp))
        omega
      change π (Fin.ofNat n (k + 1)) (carry π (k + 1) a) = _
      rw [ih (by omega)]
      simp only [π, ite_eq_right h1, Equiv.refl_apply]
  have h := follow_distance hn hT hC hπ
  have hw : movedMass (shiftTable m n) π = 1 := by
    unfold movedMass
    have h1 : ∀ a, carry π n a ≠ a := fun a => by
      have h2 := hcarry (n - 1) (by omega) a
      rw [show n - 1 + 1 = n by omega] at h2
      rw [h2]
      simp
    simp only [h1, ite_false, hmargin, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  rw [hw] at h
  exact ⟨hT, hC, h⟩

/-- **The largest distance on a cycle of length `n` is `1 / n`, for every number of values from two
up.** -/
theorem greatest_cycle_distance (m : ℕ) (hn : 3 ≤ n) :
    IsGreatest {d | ∃ P : Table (Fin n) (Fin (m + 2)), IsTable (SimpleGraph.cycleGraph n) P ∧
      Consistent (SimpleGraph.cycleGraph n) P ∧ IsDistance (SimpleGraph.cycleGraph n) P d}
      (1 / n : ℚ) := by
  refine ⟨⟨shiftTable m n, shift_distance m hn⟩, ?_⟩
  rintro d ⟨P, hP, hC, hd⟩
  obtain ⟨μ, hμ, h⟩ := cycle_distance_le hn hP hC
  exact (hd.le hμ).trans h

end Values

open Finset


/-! ## 15. Instances, and what stays open -/

/-- With as many vertices as parts, a clique minor means that all pairs are joined. -/
theorem eq_top_of_minor {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasCliqueMinor G k) (hV : Fintype.card V = k) : G = ⊤ := by
  obtain ⟨B, h1, h2, h3⟩ := h
  have hr : ∀ i, ∃ r, r ∈ B i := fun i => (h1 i).nonempty.elim fun v => ⟨v.1, v.2⟩
  choose r hr using hr
  have part : ∀ i j, r j ∈ B i → j = i := fun i j hj => by
    by_contra hne; exact Set.disjoint_left.1 (h2 j i hne) (hr j) hj
  have hinj : Function.Injective r := fun i j hij => part j i (hij ▸ hr j)
  have hbij := (Fintype.bijective_iff_injective_and_card r).2 ⟨hinj, by simp [hV]⟩
  ext v w
  refine ⟨fun h => h.ne, fun hne => ?_⟩
  obtain ⟨i, rfl⟩ := hbij.2 v
  obtain ⟨j, rfl⟩ := hbij.2 w
  obtain ⟨x, hx, y, hy, hxy⟩ := h3 i j fun h => hne (by rw [h])
  obtain ⟨i', rfl⟩ := hbij.2 x
  obtain ⟨j', rfl⟩ := hbij.2 y
  rwa [part i i' hx, part j j' hy] at hxy

/-- Two triangles on a common edge: neither a cycle nor a tree, and in the class of
`cycles_give_distance_iff`. -/
theorem two_triangles_no_minor : ¬ HasCliqueMinor ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 3)}) 4 := by
  intro h
  have h1 := eq_top_of_minor h (by simp)
  have h2 : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 3)}).Adj 0 3 := by rw [h1]; simp
  rw [SimpleGraph.deleteEdges_adj] at h2
  exact h2.2 rfl

/-- The cycle of length four with three agreeing pairs and one pair that always differs. -/
def oneTwist : Table (Fin 4) Bool := fun i j =>
  pairTable (1 / 2) (1 / 2) (if (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then 1 else 0)

/-- `solveCycle` runs: the distance of `oneTwist` is `1/4`. -/
theorem solve_oneTwist : (solveCycle oneTwist).distance = 1 / 4 ∧
    pairing (solveCycle oneTwist).functional oneTwist = 1 / 4 := by decide +kernel

/-
Not proved here.
* Balanced tables on graphs without a `K₅` minor: `balanced_distance` covers the graphs in which
  removing one vertex leaves no `K₄` minor.
* A closed formula for every consistent table with more than two values on a cycle.
-/

end CommonAccount

#print axioms CommonAccount.unmeetable_lower_bound
#print axioms CommonAccount.breakAccount_spec
#print axioms CommonAccount.fan_exact
#print axioms CommonAccount.cycle_distance
#print axioms CommonAccount.cycle_distance_eq_greatest
#print axioms CommonAccount.cycle_distance_zero_iff
#print axioms CommonAccount.solveCycle_correct
#print axioms CommonAccount.exists_complete
#print axioms CommonAccount.exists_repair
#print axioms CommonAccount.minor_of_core
#print axioms CommonAccount.account_of_complete
#print axioms CommonAccount.distance_eq_greatest_cycle
#print axioms CommonAccount.cycles_give_distance_iff
#print axioms CommonAccount.zero_on_cycles_iff
#print axioms CommonAccount.counterexample_of_minor
#print axioms CommonAccount.balanced_distance
#print axioms CommonAccount.balanced_of_card_le_four
#print axioms CommonAccount.smallest_counterexamples
#print axioms CommonAccount.distance_of_isAcyclic
#print axioms CommonAccount.distance_of_deterministic
#print axioms CommonAccount.triangle_distance
#print axioms CommonAccount.boundary_distance
#print axioms CommonAccount.distances_do_not_determine_table
#print axioms CommonAccount.relabel_distance
#print axioms CommonAccount.clash_distance
#print axioms CommonAccount.open_chain_account
#print axioms CommonAccount.cycle_distance_le
#print axioms CommonAccount.follow_distance
#print axioms CommonAccount.shift_distance
#print axioms CommonAccount.greatest_cycle_distance
#print axioms CommonAccount.two_triangles_no_minor
#print axioms CommonAccount.solve_oneTwist
