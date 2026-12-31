import Mathlib

/-!
# 015 — Quantitative directed obstruction duality

Quantitative obstruction witnesses for finite directed graphs with nonnegative
integer edge costs, without assuming vector spaces, inner products, convexity,
or symmetric metrics:
1. Weak duality: every admissible potential lower-bounds every directed path cost.
2. Constructive Bellman–Ford minimum directed distance `minDist : WithTop ℕ`
   via cycle elimination (no `sInf` or classical choice required).
3. Strong duality & attaining potential: for reachable `(s, t)`, `cappedPotential`
   constructively attains `minDist G s t`, proving supremum = minimum path cost.
4. Unreachability & budget obstructions: for unreachable `(s, t)`, admissible
   potential differences are unbounded above; finite budget obstructions hold
   iff an admissible potential exceeds the budget.
5. Upper-bound path receipts and matching dual optimality certificates.
6. Explicit countermodels for asymmetry, zero distance between distinct vertices,
   and destruction of quantitative & directional distinctions under quotients.
7. Extension to protected induced subgraphs with strict separation countermodel.
8. Exact transport (forward path contraction, backward potential pullback, and
   exact preservation under cost-nonincreasing retractions).
-/

namespace DirectedQuantitativeDuality

universe u v w

/-! ## Section 1: Weighted directed graphs, directed paths, and cycle elimination -/

/-- A directed graph with partial nonnegative integer edge costs (`none` = no edge,
    `some c` = admitted directed edge of cost `c : ℕ`, allowing `c = 0`). -/
structure WeightedDigraph (X : Type u) where
  edge : X → X → Option ℕ

/-- Directed paths in `G` from source `s` to target `t`. -/
inductive DPath {X : Type u} (G : WeightedDigraph X) : X → X → Type u where
  | nil (x : X) : DPath G x x
  | cons {x y z : X} {c : ℕ} (h : G.edge x y = some c) (p : DPath G y z) : DPath G x z

/-- Total nonnegative integer cost of a directed path. -/
def DPath.cost {X : Type u} {G : WeightedDigraph X} : ∀ {x y : X}, DPath G x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (c := c) _ p => c + p.cost

/-- Number of edges in a directed path. -/
def DPath.length {X : Type u} {G : WeightedDigraph X} : ∀ {x y : X}, DPath G x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => 1 + p.length

/-- Single-edge directed path. -/
def DPath.single {X : Type u} {G : WeightedDigraph X} {x y : X} {c : ℕ}
    (h : G.edge x y = some c) : DPath G x y :=
  .cons h (.nil y)

/-- Concatenation of directed paths. -/
def DPath.append {X : Type u} {G : WeightedDigraph X} :
    ∀ {x y z : X}, DPath G x y → DPath G y z → DPath G x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

theorem DPath.cost_append {X : Type u} {G : WeightedDigraph X} :
    ∀ {x y z : X} (p : DPath G x y) (q : DPath G y z),
      (p.append q).cost = p.cost + q.cost
  | _, _, _, .nil _, q => by simp [DPath.append, DPath.cost]
  | _, _, _, .cons (c := c) h p, q => by
      simp only [DPath.append, DPath.cost, DPath.cost_append p q, Nat.add_assoc]

theorem DPath.length_append {X : Type u} {G : WeightedDigraph X} :
    ∀ {x y z : X} (p : DPath G x y) (q : DPath G y z),
      (p.append q).length = p.length + q.length
  | _, _, _, .nil _, q => by simp [DPath.append, DPath.length]
  | _, _, _, .cons h p, q => by
      simp only [DPath.append, DPath.length, DPath.length_append p q, Nat.add_assoc]

/-- Reachability predicate: existence of a directed path from `s` to `t`. -/
def Reachable {X : Type u} (G : WeightedDigraph X) (s t : X) : Prop :=
  Nonempty (DPath G s t)

/-- Split off the last edge of any nonempty directed path. -/
theorem DPath.unsnoc {X : Type u} {G : WeightedDigraph X} :
    ∀ {s t : X} (p : DPath G s t), 0 < p.length →
      ∃ (u : X) (c : ℕ) (p₁ : DPath G s u),
        G.edge u t = some c ∧ p₁.length + 1 = p.length ∧ p₁.cost + c = p.cost
  | _, _, .nil _, hpos => False.elim (by simp [DPath.length] at hpos)
  | x, _, .cons (c := c₀) hxy (.nil _), _ =>
      ⟨x, c₀, .nil x, hxy, rfl, by simp [DPath.cost]⟩
  | x, _, .cons (c := c₀) hxy (.cons h' q'), _ => by
      have hpos' : 0 < (DPath.cons h' q').length := by simp [DPath.length]
      obtain ⟨u, c, q₁, hut, hlen, hcost⟩ := DPath.unsnoc (.cons h' q') hpos'
      refine ⟨u, c, .cons hxy q₁, hut, ?_, ?_⟩
      · simp only [DPath.length] at hlen ⊢; omega
      · simp only [DPath.cost] at hcost ⊢; omega

/-- The `k`-th vertex along a directed path `p` (for `k ≤ p.length`). -/
def DPath.vertexAt {X : Type u} {G : WeightedDigraph X} :
    ∀ {s t : X} (p : DPath G s t) (k : ℕ), k ≤ p.length → X
  | x, _, .nil _, _, _ => x
  | x, _, .cons _ _, 0, _ => x
  | _, _, .cons _ p, k + 1, hk => p.vertexAt k (by simp [DPath.length] at hk; omega)

/-- Prefix of `p` of length `k`. -/
def DPath.take {X : Type u} {G : WeightedDigraph X} :
    ∀ {s t : X} (p : DPath G s t) (k : ℕ) (hk : k ≤ p.length),
      DPath G s (p.vertexAt k hk)
  | x, _, .nil _, _, _ => .nil x
  | x, _, .cons _ _, 0, _ => .nil x
  | _, _, .cons h p, k + 1, hk => .cons h (p.take k (by simp [DPath.length] at hk; omega))

/-- Suffix of `p` starting at step `k`. -/
def DPath.drop {X : Type u} {G : WeightedDigraph X} :
    ∀ {s t : X} (p : DPath G s t) (k : ℕ) (hk : k ≤ p.length),
      DPath G (p.vertexAt k hk) t
  | x, _, .nil _, _, _ => .nil x
  | _, _, .cons h p, 0, _ => .cons h p
  | _, _, .cons _ p, k + 1, hk => p.drop k (by simp [DPath.length] at hk; omega)

theorem DPath.take_length {X : Type u} {G : WeightedDigraph X} :
    ∀ {s t : X} (p : DPath G s t) (k : ℕ) (hk : k ≤ p.length),
      (p.take k hk).length = k
  | _, _, .nil _, k, hk => by
      have : k = 0 := by simp [DPath.length] at hk; omega
      subst this; rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ p, k + 1, hk => by
      have ih := DPath.take_length p k (by simp [DPath.length] at hk; omega)
      simp only [DPath.take, DPath.length]
      exact (congrArg (1 + ·) ih).trans (Nat.add_comm 1 k)

theorem DPath.drop_length {X : Type u} {G : WeightedDigraph X} :
    ∀ {s t : X} (p : DPath G s t) (k : ℕ) (hk : k ≤ p.length),
      (p.drop k hk).length = p.length - k
  | _, _, .nil _, k, hk => by
      have : k = 0 := by simp [DPath.length] at hk; omega
      subst this; rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ p, k + 1, hk => by
      have ih := DPath.drop_length p k (by simp [DPath.length] at hk; omega)
      simp only [DPath.drop, DPath.length]
      exact ih.trans (by omega)

theorem DPath.take_cost_add_drop_cost {X : Type u} {G : WeightedDigraph X} :
    ∀ {s t : X} (p : DPath G s t) (k : ℕ) (hk : k ≤ p.length),
      (p.take k hk).cost + (p.drop k hk).cost = p.cost
  | _, _, .nil _, _, _ => rfl
  | _, _, .cons _ _, 0, _ => by simp [DPath.take, DPath.drop, DPath.cost]
  | _, _, .cons (c := c) _ p, k + 1, hk => by
      have ih := DPath.take_cost_add_drop_cost p k (by simp [DPath.length] at hk; omega)
      simp only [DPath.take, DPath.drop, DPath.cost]
      exact (Nat.add_assoc _ _ _).trans (congrArg (c + ·) ih)

theorem DPath.take_cost_mono {X : Type u} {G : WeightedDigraph X} :
    ∀ {s t : X} (p : DPath G s t) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length),
      i ≤ j → (p.take i hi).cost ≤ (p.take j hj).cost
  | _, _, .nil _, _, _, _, _, _ => le_rfl
  | _, _, .cons _ _, 0, _, _, _, _ => Nat.zero_le _
  | _, _, .cons _ _, _ + 1, 0, _, _, hij => False.elim (by omega)
  | _, _, .cons (c := c) _ p, i + 1, j + 1, hi, hj, hij => by
      have ih := DPath.take_cost_mono p (i := i) (j := j)
        (by simp [DPath.length] at hi; omega) (by simp [DPath.length] at hj; omega) (by omega)
      simp only [DPath.take, DPath.cost]
      exact Nat.add_le_add_left ih c

private theorem cast_path_cost {X : Type u} {G : WeightedDigraph X} {x y z : X}
    (h : x = y) (p : DPath G x z) : (h ▸ p).cost = p.cost := by
  subst h; rfl

private theorem cast_path_length {X : Type u} {G : WeightedDigraph X} {x y z : X}
    (h : x = y) (p : DPath G x z) : (h ▸ p).length = p.length := by
  subst h; rfl

/-- Cycle elimination: on a finite vertex set, every path can be shortened to length
    `< Fintype.card X` (hence `≤ Fintype.card X`) without increasing cost (constructive). -/
theorem exists_short_path_le_cost {X : Type u} [Fintype X] (G : WeightedDigraph X) :
    ∀ (n : ℕ) {s t : X} (p : DPath G s t), p.length ≤ n →
      ∃ q : DPath G s t, q.length < Fintype.card X ∧ q.cost ≤ p.cost
  | 0, s, _, p, hp => by
      haveI : Nonempty X := ⟨s⟩
      exact ⟨p, by have := Fintype.card_pos (α := X); omega, le_rfl⟩
  | n + 1, s, t, p, hp => by
      by_cases hshort : p.length < Fintype.card X
      · exact ⟨p, hshort, le_rfl⟩
      · have hlt : Fintype.card X < Fintype.card (Fin (p.length + 1)) := by
          rw [Fintype.card_fin]
          omega
        let f : Fin (p.length + 1) → X := fun k => p.vertexAt k.val (Nat.le_of_lt_succ k.isLt)
        obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
        have hord : ∃ (i j : ℕ) (hi : i ≤ p.length) (hj : j ≤ p.length),
            i < j ∧ p.vertexAt i hi = p.vertexAt j hj := by
          rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h1 | h2
          · exact ⟨a.val, b.val, Nat.le_of_lt_succ a.isLt, Nat.le_of_lt_succ b.isLt, h1, hab⟩
          · exact ⟨b.val, a.val, Nat.le_of_lt_succ b.isLt, Nat.le_of_lt_succ a.isLt, h2, hab.symm⟩
        rcases hord with ⟨i, j, hi, hj, hij, hveq⟩
        let p' : DPath G s t := (p.take i hi).append (hveq.symm ▸ p.drop j hj)
        have hlen' : p'.length ≤ n := by
          dsimp only [p']
          rw [DPath.length_append, DPath.take_length, cast_path_length, DPath.drop_length]
          omega
        have hcost' : p'.cost ≤ p.cost := by
          dsimp only [p']
          rw [DPath.cost_append, cast_path_cost]
          have hmono := DPath.take_cost_mono p hi hj (Nat.le_of_lt hij)
          have hsum := DPath.take_cost_add_drop_cost p j hj
          omega
        obtain ⟨q, hqlen, hqcost⟩ := exists_short_path_le_cost G n p' hlen'
        exact ⟨q, hqlen, Nat.le_trans hqcost hcost'⟩

/-! ## Section 2: Constructive minimum directed path distance `minDist : WithTop ℕ` -/

/-- Bounded-length Bellman–Ford minimum path distance from `s` in at most `k` edges. -/
def distAtMost {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) (s : X) : ℕ → X → WithTop ℕ
  | 0, y => if y = s then (0 : ℕ) else ⊤
  | k + 1, y =>
      min (distAtMost G s k y)
        (Finset.univ.inf fun x : X =>
          match G.edge x y with
          | none => ⊤
          | some c => distAtMost G s k x + (c : ℕ))

/-- Minimum directed path cost from `s` to `t`, taking `⊤` when `t` is unreachable from `s`. -/
def minDist {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) (s t : X) : WithTop ℕ :=
  distAtMost G s (Fintype.card X) t

private theorem finset_inf_le_coe_iff {α : Type u} [DecidableEq α] (s : Finset α)
    (f : α → WithTop ℕ) (d : ℕ) :
    s.inf f ≤ (d : WithTop ℕ) ↔ ∃ a ∈ s, f a ≤ (d : WithTop ℕ) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, top_le_iff]
    exact ⟨fun h => False.elim (WithTop.coe_ne_top h),
           fun ⟨_, ha, _⟩ => by simp at ha⟩
  | insert x t _ ih =>
    rw [Finset.inf_insert, inf_le_iff, ih]
    constructor
    · rintro (hx | ⟨a, ha, hfa⟩)
      · exact ⟨x, Finset.mem_insert_self x t, hx⟩
      · exact ⟨a, Finset.mem_insert_of_mem ha, hfa⟩
    · rintro ⟨a, ha, hfa⟩
      rcases Finset.mem_insert.mp ha with rfl | hat
      · exact Or.inl hfa
      · exact Or.inr ⟨a, hat, hfa⟩

/-- Exact characterization of `distAtMost G s k y` (constructive). -/
theorem distAtMost_le_coe_iff {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) (s : X) :
    ∀ (k : ℕ) (y : X) (d : ℕ),
      distAtMost G s k y ≤ (d : WithTop ℕ) ↔
        ∃ p : DPath G s y, p.length ≤ k ∧ p.cost ≤ d
  | 0, y, d => by
      dsimp only [distAtMost]
      by_cases hys : y = s
      · subst hys
        rw [if_pos rfl]
        exact ⟨fun _ => ⟨DPath.nil y, le_rfl, Nat.zero_le d⟩, fun _ => Nat.cast_le.mpr (Nat.zero_le d)⟩
      · simp only [hys, ↓reduceIte, top_le_iff]
        refine ⟨fun h => False.elim (WithTop.coe_ne_top h), ?_⟩
        rintro ⟨p, hlen, _⟩
        cases p with
        | nil _ => exact absurd rfl hys
        | cons _ _ => simp [DPath.length] at hlen
  | k + 1, y, d => by
      dsimp only [distAtMost]
      rw [min_le_iff, finset_inf_le_coe_iff, distAtMost_le_coe_iff G s k y d]
      constructor
      · rintro (⟨p, hlen, hcost⟩ | ⟨x, _, hx⟩)
        · exact ⟨p, Nat.le_succ_of_le hlen, hcost⟩
        · cases hedge : G.edge x y with
          | none =>
            rw [hedge] at hx
            exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hx))
          | some c =>
            rw [hedge] at hx
            dsimp only at hx
            cases hdx : distAtMost G s k x with
            | top =>
              rw [hdx, top_add, top_le_iff] at hx
              exact False.elim (WithTop.coe_ne_top hx)
            | coe dx =>
              rw [hdx] at hx
              have hle_nat : dx + c ≤ d := by
                have hx' : ((dx + c : ℕ) : WithTop ℕ) ≤ (d : WithTop ℕ) := by
                  rw [Nat.cast_add]
                  exact hx
                exact WithTop.coe_le_coe.mp hx'
              have hdx_le : distAtMost G s k x ≤ (dx : WithTop ℕ) := le_of_eq hdx
              obtain ⟨p₁, hp1_len, hp1_cost⟩ := (distAtMost_le_coe_iff G s k x dx).mp hdx_le
              refine ⟨p₁.append (DPath.single hedge), ?_, ?_⟩
              · rw [DPath.length_append]; simp [DPath.single, DPath.length]; omega
              · rw [DPath.cost_append]; simp [DPath.single, DPath.cost]; omega
      · rintro ⟨p, hlen, hcost⟩
        by_cases hle_k : p.length ≤ k
        · exact Or.inl ⟨p, hle_k, hcost⟩
        · have hpos : 0 < p.length := by omega
          obtain ⟨u, c, p₁, hut, hp1_len, hp1_cost⟩ := p.unsnoc hpos
          right
          refine ⟨u, Finset.mem_univ u, ?_⟩
          rw [hut]
          have hu : distAtMost G s k u ≤ (p₁.cost : WithTop ℕ) :=
            (distAtMost_le_coe_iff G s k u p₁.cost).mpr ⟨p₁, by omega, le_rfl⟩
          calc distAtMost G s k u + (c : WithTop ℕ)
              ≤ (p₁.cost : WithTop ℕ) + (c : WithTop ℕ) := add_le_add_left hu _
            _ = ((p₁.cost + c : ℕ) : WithTop ℕ) := (WithTop.coe_add p₁.cost c).symm
            _ ≤ (d : WithTop ℕ) := Nat.cast_le.mpr (by omega)

/-- Exact characterization of `minDist G s t ≤ d` over all paths of arbitrary length (constructive). -/
theorem minDist_le_coe_iff {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) (s t : X) (d : ℕ) :
    minDist G s t ≤ (d : WithTop ℕ) ↔ ∃ p : DPath G s t, p.cost ≤ d := by
  unfold minDist
  rw [distAtMost_le_coe_iff]
  constructor
  · rintro ⟨p, _, hcost⟩
    exact ⟨p, hcost⟩
  · rintro ⟨p, hcost⟩
    obtain ⟨q, hqlen, hqcost⟩ := exists_short_path_le_cost G p.length p le_rfl
    exact ⟨q, Nat.le_of_lt hqlen, Nat.le_trans hqcost hcost⟩

/-- Every directed path upper-bounds `minDist` (Requirement 6, part 1). -/
theorem minDist_le_path_cost {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) {s t : X} (p : DPath G s t) :
    minDist G s t ≤ (p.cost : WithTop ℕ) :=
  (minDist_le_coe_iff G s t p.cost).mpr ⟨p, le_rfl⟩

theorem minDist_self {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) (s : X) :
    minDist G s s = (0 : ℕ) := by
  have hle : minDist G s s ≤ ((0 : ℕ) : WithTop ℕ) := minDist_le_path_cost G (.nil s)
  cases h : minDist G s s with
  | top =>
    rw [h] at hle
    exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hle))
  | coe d =>
    rw [h] at hle
    have hd0 : d = 0 := Nat.le_zero.mp (WithTop.coe_le_coe.mp hle)
    subst hd0
    rfl

/-- Exact edge triangle inequality for `minDist`. -/
theorem minDist_triangle_edge {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) (s : X) {x y : X} {c : ℕ} (h : G.edge x y = some c) :
    minDist G s y ≤ minDist G s x + (c : WithTop ℕ) := by
  cases hx : minDist G s x with
  | top =>
    change minDist G s y ≤ ⊤ + (c : WithTop ℕ)
    rw [top_add]
    exact le_top
  | coe dx =>
    obtain ⟨p, hp⟩ := (minDist_le_coe_iff G s x dx).mp (le_of_eq hx)
    have hle := minDist_le_path_cost G (p.append (DPath.single h))
    rw [DPath.cost_append] at hle
    have hsingle : (DPath.single h).cost = c := by simp [DPath.single, DPath.cost]
    rw [hsingle] at hle
    calc minDist G s y ≤ ((p.cost + c : ℕ) : WithTop ℕ) := hle
      _ ≤ ((dx + c : ℕ) : WithTop ℕ) := WithTop.coe_le_coe.mpr (Nat.add_le_add_right hp c)
      _ = (dx : WithTop ℕ) + (c : WithTop ℕ) := WithTop.coe_add dx c

/-- Exact attainment of `minDist` by a concrete path when finite (constructive). -/
theorem exists_path_of_minDist_eq_coe {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) {s t : X} {d : ℕ} (h : minDist G s t = (d : WithTop ℕ)) :
    ∃ p : DPath G s t, p.cost = d := by
  obtain ⟨p, hp_le⟩ := (minDist_le_coe_iff G s t d).mp (by rw [h])
  have hp_ge : d ≤ p.cost := by
    have h1 := minDist_le_path_cost G p
    rw [h] at h1
    exact WithTop.coe_le_coe.mp h1
  exact ⟨p, Nat.le_antisymm hp_le hp_ge⟩

theorem minDist_ne_top_iff_reachable {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) (s t : X) :
    minDist G s t ≠ ⊤ ↔ Reachable G s t := by
  constructor
  · intro hne
    cases h : minDist G s t with
    | top => exact False.elim (hne h)
    | coe d =>
      obtain ⟨p, _⟩ := exists_path_of_minDist_eq_coe G h
      exact ⟨p⟩
  · rintro ⟨p⟩ htop
    have hle := minDist_le_path_cost G p
    rw [htop, top_le_iff] at hle
    exact WithTop.coe_ne_top hle

theorem minDist_eq_top_iff_not_reachable {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) (s t : X) :
    minDist G s t = ⊤ ↔ ¬ Reachable G s t := by
  constructor
  · intro htop hreach
    exact (minDist_ne_top_iff_reachable G s t).mpr hreach htop
  · intro hnot
    cases h : minDist G s t with
    | top => rfl
    | coe d =>
      obtain ⟨p, _⟩ := exists_path_of_minDist_eq_coe G h
      exact False.elim (hnot ⟨p⟩)

/-! ## Section 3: Admissible potentials and quantitative duality (Requirements 1–7) -/

/-- An integer potential `φ : X → ℤ` is admissible if `φ(y) - φ(x) ≤ cost(x, y)` on every edge. -/
def AdmissiblePotential {X : Type u} (G : WeightedDigraph X) (φ : X → ℤ) : Prop :=
  ∀ (x y : X) (c : ℕ), G.edge x y = some c → φ y - φ x ≤ (c : ℤ)

/-- Requirement 1 (Weak duality): every admissible potential lower-bounds every path cost
    (100% constructive, works on arbitrary possibly infinite `X`). -/
theorem potential_le_path_cost {X : Type u} {G : WeightedDigraph X} {φ : X → ℤ}
    (hφ : AdmissiblePotential G φ) :
    ∀ {s t : X} (p : DPath G s t), φ t - φ s ≤ (p.cost : ℤ)
  | x, _, .nil _ => by simp [DPath.cost]
  | x, _, .cons (c := c) hxy p => by
      have h1 : φ _ - φ x ≤ (c : ℤ) := hφ _ _ c hxy
      have h2 := potential_le_path_cost hφ p
      simp only [DPath.cost, Nat.cast_add]
      omega

/-- Requirement 3 (Constructive attaining / separating potential):
    `cappedPotential G s M x = min(minDist G s x, M)` (taking `M` on unreachable vertices).
    Capping safely handles edges from unreachable vertices to reachable ones. -/
def cappedPotential {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) (s : X) (M : ℕ) (x : X) : ℤ :=
  match minDist G s x with
  | none => (M : ℤ)
  | some d => (min d M : ℤ)

theorem cappedPotential_admissible {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) (s : X) (M : ℕ) :
    AdmissiblePotential G (cappedPotential G s M) := by
  intro x y c hxy
  have htri := minDist_triangle_edge G s hxy
  unfold cappedPotential
  cases hx : minDist G s x with
  | top =>
    cases hy : minDist G s y with
    | top => simp
    | coe dy =>
      change min (dy : ℤ) (M : ℤ) - (M : ℤ) ≤ (c : ℤ)
      omega
  | coe dx =>
    cases hy : minDist G s y with
    | top =>
      rw [hx, hy] at htri
      change (⊤ : WithTop ℕ) ≤ (dx : WithTop ℕ) + (c : WithTop ℕ) at htri
      rw [← Nat.cast_add, top_le_iff] at htri
      exact False.elim (WithTop.coe_ne_top htri)
    | coe dy =>
      rw [hx, hy] at htri
      have hnat : dy ≤ dx + c := by
        have htri' : ((dy : ℕ) : WithTop ℕ) ≤ ((dx + c : ℕ) : WithTop ℕ) := by
          rw [Nat.cast_add]; exact htri
        exact Nat.cast_le.mp htri'
      change min (dy : ℤ) (M : ℤ) - min (dx : ℤ) (M : ℤ) ≤ (c : ℤ)
      omega

theorem cappedPotential_source {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) (s : X) (M : ℕ) :
    cappedPotential G s M s = 0 := by
  unfold cappedPotential
  rw [minDist_self]
  simp

/-- Requirement 3: Explicit attaining potential when `minDist G s t = d` (constructive). -/
theorem cappedPotential_attains_minDist {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) {s t : X} {d : ℕ} (h : minDist G s t = (d : WithTop ℕ)) :
    AdmissiblePotential G (cappedPotential G s d) ∧
      cappedPotential G s d t - cappedPotential G s d s = (d : ℤ) := by
  refine ⟨cappedPotential_admissible G s d, ?_⟩
  rw [cappedPotential_source]
  unfold cappedPotential
  rw [h]
  simp

/-- Requirement 2 (Strong duality for reachable pairs): the set of admissible potential
    differences `φ(t) - φ(s)` has greatest element (hence supremum) equal to `minDist G s t`. -/
theorem strong_duality_reachable {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) {s t : X} {d : ℕ} (h : minDist G s t = (d : WithTop ℕ)) :
    IsGreatest {k : ℤ | ∃ φ : X → ℤ, AdmissiblePotential G φ ∧ φ t - φ s = k} (d : ℤ) ∧
    sSup {k : ℤ | ∃ φ : X → ℤ, AdmissiblePotential G φ ∧ φ t - φ s = k} = (d : ℤ) := by
  have hgreat : IsGreatest {k : ℤ | ∃ φ : X → ℤ, AdmissiblePotential G φ ∧ φ t - φ s = k} (d : ℤ) := by
    refine ⟨⟨cappedPotential G s d, cappedPotential_attains_minDist G h⟩, ?_⟩
    rintro k ⟨φ, hφ, rfl⟩
    obtain ⟨p, hp⟩ := exists_path_of_minDist_eq_coe G h
    rw [← hp]
    exact potential_le_path_cost hφ p
  exact ⟨hgreat, hgreat.csSup_eq⟩

/-- Requirement 4: For unreachable `s, t`, admissible potential differences are unbounded above
    (constructive). -/
theorem potential_unbounded_of_unreachable {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) {s t : X} (hunreach : ¬ Reachable G s t) (B : ℤ) :
    ∃ φ : X → ℤ, AdmissiblePotential G φ ∧ B < φ t - φ s := by
  let M : ℕ := B.toNat + 1
  refine ⟨cappedPotential G s M, cappedPotential_admissible G s M, ?_⟩
  rw [cappedPotential_source]
  unfold cappedPotential
  have htop : minDist G s t = ⊤ := (minDist_eq_top_iff_not_reachable G s t).mpr hunreach
  rw [htop]
  change B < (M : ℤ) - 0
  omega

/-- Requirement 5 (Finite budget obstruction duality): no path from `s` to `t` has cost `≤ B`
    iff there exists an admissible potential with `φ(t) - φ(s) > B` (100% constructive,
    handling `B = 0`, reachable, and unreachable uniformly via `cappedPotential G s (B + 1)`). -/
theorem budget_obstruction_iff_potential {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) (s t : X) (B : ℕ) :
    (∀ p : DPath G s t, B < p.cost) ↔
      ∃ φ : X → ℤ, AdmissiblePotential G φ ∧ (B : ℤ) < φ t - φ s := by
  constructor
  · intro hobstr
    refine ⟨cappedPotential G s (B + 1), cappedPotential_admissible G s (B + 1), ?_⟩
    rw [cappedPotential_source]
    unfold cappedPotential
    cases h : minDist G s t with
    | top =>
      change (B : ℤ) < ((B + 1 : ℕ) : ℤ) - 0
      omega
    | coe d =>
      obtain ⟨p, hp⟩ := exists_path_of_minDist_eq_coe G h
      have hBd : B < d := hp ▸ hobstr p
      change (B : ℤ) < min (d : ℤ) ((B + 1 : ℕ) : ℤ) - 0
      omega
  · rintro ⟨φ, hφ, hgt⟩ p
    have hle := potential_le_path_cost hφ p
    omega

/-- Requirement 6: A successful path `p` supplies an upper-bound receipt for both
    `minDist` and every admissible potential difference (constructive). -/
theorem path_upper_bound_receipt {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) {s t : X} (p : DPath G s t) :
    minDist G s t ≤ (p.cost : WithTop ℕ) ∧
      ∀ φ : X → ℤ, AdmissiblePotential G φ → φ t - φ s ≤ (p.cost : ℤ) :=
  ⟨minDist_le_path_cost G p, fun _ hφ => potential_le_path_cost hφ p⟩

/-- Requirement 7: Matching path upper receipt and admissible-potential lower receipt
    certify exact optimality of both `p` and `φ` and determine `minDist` (constructive). -/
theorem matching_receipts_certify_optimal {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) {s t : X} (p : DPath G s t) (φ : X → ℤ)
    (hφ : AdmissiblePotential G φ) (hmatch : φ t - φ s = (p.cost : ℤ)) :
    (∀ q : DPath G s t, p.cost ≤ q.cost) ∧
    (∀ ψ : X → ℤ, AdmissiblePotential G ψ → ψ t - ψ s ≤ φ t - φ s) ∧
    minDist G s t = (p.cost : WithTop ℕ) := by
  have hopt_p : ∀ q : DPath G s t, p.cost ≤ q.cost := fun q => by
    have hle := potential_le_path_cost hφ q
    omega
  have hopt_φ : ∀ ψ : X → ℤ, AdmissiblePotential G ψ → ψ t - ψ s ≤ φ t - φ s := fun ψ hψ => by
    rw [hmatch]
    exact potential_le_path_cost hψ p
  have hdist : minDist G s t = (p.cost : WithTop ℕ) := by
    apply le_antisymm (minDist_le_path_cost G p)
    cases h : minDist G s t with
    | top => exact le_top
    | coe d =>
      obtain ⟨q, hq⟩ := exists_path_of_minDist_eq_coe G h
      exact WithTop.coe_le_coe.mpr (hq ▸ hopt_p q)
  exact ⟨hopt_p, hopt_φ, hdist⟩

/-! ## Section 4: Protected induced subgraphs -/

/-- The induced weighted digraph on the subtype `{x : X // Prot x}` of protected vertices
    (requires no decidability of `Prot` and enforces `Prot` even on zero-length paths). -/
def protectedSubgraph {X : Type u} (G : WeightedDigraph X) (Prot : X → Prop) :
    WeightedDigraph {x : X // Prot x} where
  edge x y := G.edge x.val y.val

/-- Lift a protected path back to `G` with identical cost. -/
def liftProtectedPath {X : Type u} {G : WeightedDigraph X} {Prot : X → Prop} :
    ∀ {s t : {x : X // Prot x}}, DPath (protectedSubgraph G Prot) s t → DPath G s.val t.val
  | _, _, .nil x => .nil x.val
  | _, _, .cons h p => .cons h (liftProtectedPath p)

theorem liftProtectedPath_cost {X : Type u} {G : WeightedDigraph X} {Prot : X → Prop} :
    ∀ {s t : {x : X // Prot x}} (p : DPath (protectedSubgraph G Prot) s t),
      (liftProtectedPath p).cost = p.cost
  | _, _, .nil _ => rfl
  | _, _, .cons _ p => by simp [liftProtectedPath, DPath.cost, liftProtectedPath_cost p]

/-- Restricting to protected vertices can only increase minimum directed path cost. -/
theorem minDist_le_protected_minDist {X : Type u} [Fintype X] [DecidableEq X]
    (G : WeightedDigraph X) (Prot : X → Prop) [Fintype {x : X // Prot x}]
    (s t : {x : X // Prot x}) :
    minDist G s.val t.val ≤ minDist (protectedSubgraph G Prot) s t := by
  cases h : minDist (protectedSubgraph G Prot) s t with
  | top => exact le_top
  | coe d =>
    obtain ⟨p, hp⟩ := exists_path_of_minDist_eq_coe (protectedSubgraph G Prot) h
    have hle := minDist_le_path_cost G (liftProtectedPath p)
    rwa [liftProtectedPath_cost, hp] at hle

/-- Every globally admissible potential restricts to an admissible potential on the protected subgraph. -/
theorem admissible_restrict_protected {X : Type u} {G : WeightedDigraph X} (Prot : X → Prop)
    {φ : X → ℤ} (hφ : AdmissiblePotential G φ) :
    AdmissiblePotential (protectedSubgraph G Prot) (fun x => φ x.val) :=
  fun x y c h => hφ x.val y.val c h

/-! ## Section 5: Transport of quantitative obstructions under cost-nonincreasing maps -/

/-- A map `f : X → Y` is cost-nonincreasing from `G` to `H` when every `G`-edge `x → y`
    of cost `c` maps to an `H`-path `f(x) ⇝ f(y)` of cost `≤ c`. -/
def CostNonincreasing {X : Type u} {Y : Type v}
    (G : WeightedDigraph X) (H : WeightedDigraph Y) (f : X → Y) : Prop :=
  ∀ (x y : X) (c : ℕ), G.edge x y = some c →
    ∃ p : DPath H (f x) (f y), p.cost ≤ c

/-- Edge-level cost-nonincreasing map (allowing edge collapse `f x = f y`). -/
def EdgeCostNonincreasing {X : Type u} {Y : Type v}
    (G : WeightedDigraph X) (H : WeightedDigraph Y) (f : X → Y) : Prop :=
  ∀ (x y : X) (c : ℕ), G.edge x y = some c →
    f x = f y ∨ ∃ c' : ℕ, H.edge (f x) (f y) = some c' ∧ c' ≤ c

theorem costNonincreasing_of_edgeCostNonincreasing {X : Type u} {Y : Type v}
    {G : WeightedDigraph X} {H : WeightedDigraph Y} {f : X → Y}
    (hf : EdgeCostNonincreasing G H f) :
    CostNonincreasing G H f := by
  intro x y c hxy
  rcases hf x y c hxy with heq | ⟨c', h', hc'⟩
  · have hnil : ∀ {a b : Y}, a = b → ∃ p : DPath H a b, p.cost ≤ c := by
      rintro a _ rfl
      exact ⟨DPath.nil a, Nat.zero_le c⟩
    exact hnil heq
  · exact ⟨DPath.single h', by simp [DPath.single, DPath.cost, hc']⟩

/-- Forward path transport: every path in `G` maps to a path in `H` of cost `≤ p.cost`. -/
theorem path_transport_cost_le {X : Type u} {Y : Type v}
    {G : WeightedDigraph X} {H : WeightedDigraph Y} {f : X → Y}
    (hf : CostNonincreasing G H f) :
    ∀ {s t : X} (p : DPath G s t), ∃ q : DPath H (f s) (f t), q.cost ≤ p.cost
  | x, _, .nil _ => ⟨.nil (f x), le_rfl⟩
  | _, _, .cons (c := c) hxy p => by
      obtain ⟨q₁, hq₁⟩ := hf _ _ c hxy
      obtain ⟨q₂, hq₂⟩ := path_transport_cost_le hf p
      refine ⟨q₁.append q₂, ?_⟩
      rw [DPath.cost_append]
      simp only [DPath.cost]
      omega

/-- Cost-nonincreasing maps are distance-nonincreasing (`minDist H (f s) (f t) ≤ minDist G s t`). -/
theorem minDist_map_le {X : Type u} {Y : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {G : WeightedDigraph X} {H : WeightedDigraph Y} {f : X → Y}
    (hf : CostNonincreasing G H f) (s t : X) :
    minDist H (f s) (f t) ≤ minDist G s t := by
  cases h : minDist G s t with
  | top => exact le_top
  | coe d =>
    obtain ⟨p, hp⟩ := exists_path_of_minDist_eq_coe G h
    obtain ⟨q, hq⟩ := path_transport_cost_le hf p
    calc minDist H (f s) (f t) ≤ (q.cost : WithTop ℕ) := minDist_le_path_cost H q
      _ ≤ (p.cost : WithTop ℕ) := WithTop.coe_le_coe.mpr hq
      _ = (d : WithTop ℕ) := by rw [hp]

/-- Exact backward potential pullback (reflection of quantitative obstructions, constructive):
    every admissible potential `ψ` on `H` pulls back to an admissible potential `ψ ∘ f` on `G`
    with identical potential difference. -/
theorem pullback_admissible_potential {X : Type u} {Y : Type v}
    {G : WeightedDigraph X} {H : WeightedDigraph Y} {f : X → Y}
    (hf : CostNonincreasing G H f) {ψ : Y → ℤ} (hψ : AdmissiblePotential H ψ) :
    AdmissiblePotential G (ψ ∘ f) := by
  intro x y c hxy
  obtain ⟨q, hq⟩ := hf x y c hxy
  have hle := potential_le_path_cost hψ q
  change ψ (f y) - ψ (f x) ≤ (c : ℤ)
  omega

/-- Reflection of budget obstructions along cost-nonincreasing maps (constructive). -/
theorem budget_obstruction_reflects {X : Type u} {Y : Type v}
    {G : WeightedDigraph X} {H : WeightedDigraph Y} {f : X → Y}
    (hf : CostNonincreasing G H f) {s t : X} {B : ℕ}
    (hH : ∃ ψ : Y → ℤ, AdmissiblePotential H ψ ∧ (B : ℤ) < ψ (f t) - ψ (f s)) :
    ∃ φ : X → ℤ, AdmissiblePotential G φ ∧ (B : ℤ) < φ t - φ s := by
  rcases hH with ⟨ψ, hψ, hgt⟩
  exact ⟨ψ ∘ f, pullback_admissible_potential hf hψ, hgt⟩

/-- Exact preservation AND reflection of quantitative obstructions under a cost-nonincreasing
    retraction pair `(f, g)` (`g (f s) = s`, `g (f t) = t`). -/
theorem minDist_exact_of_retraction {X : Type u} {Y : Type v}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {G : WeightedDigraph X} {H : WeightedDigraph Y} {f : X → Y} {g : Y → X}
    (hf : CostNonincreasing G H f) (hg : CostNonincreasing H G g)
    {s t : X} (hs : g (f s) = s) (ht : g (f t) = t) :
    minDist H (f s) (f t) = minDist G s t := by
  apply le_antisymm (minDist_map_le hf s t)
  have hback := minDist_map_le hg (f s) (f t)
  rwa [hs, ht] at hback

/-- Canonical quotient weighted digraph induced by `q : X → Y`, taking the minimum cost
    across all source edges crossing `q⁻¹(y₁) → q⁻¹(y₂)`. -/
def quotientGraph {X : Type u} {Y : Type v} [Fintype X] [DecidableEq Y]
    (G : WeightedDigraph X) (q : X → Y) : WeightedDigraph Y where
  edge y₁ y₂ :=
    show WithTop ℕ from Finset.univ.inf fun p : X × X =>
      if q p.1 = y₁ ∧ q p.2 = y₂ then (show WithTop ℕ from G.edge p.1 p.2) else ⊤

theorem quotientGraph_edgeCostNonincreasing {X : Type u} {Y : Type v}
    [Fintype X] [DecidableEq Y] (G : WeightedDigraph X) (q : X → Y) :
    EdgeCostNonincreasing G (quotientGraph G q) q := by
  intro x y c hxy
  right
  have hle : (show WithTop ℕ from (quotientGraph G q).edge (q x) (q y)) ≤ (c : WithTop ℕ) := by
    have hinf := Finset.inf_le (f := fun p : X × X =>
      if q p.1 = q x ∧ q p.2 = q y then (show WithTop ℕ from G.edge p.1 p.2) else ⊤)
      (Finset.mem_univ (x, y))
    change (show WithTop ℕ from (quotientGraph G q).edge (q x) (q y)) ≤
      (if q x = q x ∧ q y = q y then (show WithTop ℕ from G.edge x y) else ⊤) at hinf
    rw [if_pos ⟨rfl, rfl⟩, hxy] at hinf
    exact hinf
  cases hq : (quotientGraph G q).edge (q x) (q y) with
  | none =>
    rw [hq] at hle
    exact False.elim (WithTop.coe_ne_top (top_le_iff.mp (show (⊤ : WithTop ℕ) ≤ (c : WithTop ℕ) from hle)))
  | some c' =>
    rw [hq] at hle
    exact ⟨c', rfl, WithTop.coe_le_coe.mp (show WithTop.some c' ≤ WithTop.some c from hle)⟩

/-! ## Section 6: Countermodels (Requirements 8, 9, 10 and protected subgraph separation) -/

/- Requirement 8 countermodels: directed distance is asymmetric (both finite-vs-infinite
    and finite-vs-finite `1 ≠ 3`). -/
namespace CountermodelAsymmetry

def G_oneWay : WeightedDigraph Bool where
  edge a b := if a = false ∧ b = true then some 1 else none

theorem oneWay_forward : minDist G_oneWay false true = (1 : ℕ) := by
  let hp : DPath G_oneWay false true := DPath.single (show G_oneWay.edge false true = some 1 from rfl)
  have hφ : AdmissiblePotential G_oneWay (fun b => if b then 1 else 0) := by
    intro x y c h
    cases x <;> cases y <;> simp [G_oneWay] at h
    subst h; decide
  exact (matching_receipts_certify_optimal G_oneWay hp (fun b => if b then 1 else 0) hφ rfl).2.2

theorem oneWay_reverse_unreachable : minDist G_oneWay true false = ⊤ := by
  rw [minDist_eq_top_iff_not_reachable]
  rintro ⟨p⟩
  cases p with
  | cons h _ =>
    rename_i y _
    cases y <;> simp [G_oneWay] at h

theorem oneWay_asymmetric : minDist G_oneWay false true ≠ minDist G_oneWay true false := by
  rw [oneWay_forward, oneWay_reverse_unreachable]
  exact WithTop.coe_ne_top

def G_finiteAsym : WeightedDigraph Bool where
  edge a b :=
    match a, b with
    | false, true => some 1
    | true, false => some 3
    | _, _ => none

theorem finiteAsym_dists :
    minDist G_finiteAsym false true = (1 : ℕ) ∧
    minDist G_finiteAsym true false = (3 : ℕ) ∧
    minDist G_finiteAsym false true ≠ minDist G_finiteAsym true false := by
  have h1 : minDist G_finiteAsym false true = (1 : ℕ) := by
    let hp : DPath G_finiteAsym false true := DPath.single (show G_finiteAsym.edge false true = some 1 from rfl)
    have hφ : AdmissiblePotential G_finiteAsym (fun b => if b then 1 else 0) := by
      intro x y c h; cases x <;> cases y <;> simp [G_finiteAsym] at h <;> subst h <;> decide
    exact (matching_receipts_certify_optimal G_finiteAsym hp _ hφ rfl).2.2
  have h2 : minDist G_finiteAsym true false = (3 : ℕ) := by
    let hp : DPath G_finiteAsym true false := DPath.single (show G_finiteAsym.edge true false = some 3 from rfl)
    have hφ : AdmissiblePotential G_finiteAsym (fun b => if b then 0 else 3) := by
      intro x y c h; cases x <;> cases y <;> simp [G_finiteAsym] at h <;> subst h <;> decide
    exact (matching_receipts_certify_optimal G_finiteAsym hp _ hφ rfl).2.2
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro heq
  exact absurd (WithTop.coe_eq_coe.mp heq) (by decide)

end CountermodelAsymmetry

/- Requirement 9 countermodel: zero directed distance (even mutually zero!) does not
    imply equality of vertices. -/
namespace CountermodelZeroDistanceDistinct

def G_zero : WeightedDigraph Bool where
  edge a b := if a ≠ b then some 0 else none

theorem zero_dist_both_ways :
    (false : Bool) ≠ true ∧
    minDist G_zero false true = (0 : ℕ) ∧
    minDist G_zero true false = (0 : ℕ) := by
  have h0 : AdmissiblePotential G_zero (fun _ => 0) := fun _ _ _ _ => by simp
  have hft : minDist G_zero false true = (0 : ℕ) :=
    (matching_receipts_certify_optimal G_zero
      (DPath.single (show G_zero.edge false true = some 0 from rfl)) _ h0 rfl).2.2
  have htf : minDist G_zero true false = (0 : ℕ) :=
    (matching_receipts_certify_optimal G_zero
      (DPath.single (show G_zero.edge true false = some 0 from rfl)) _ h0 rfl).2.2
  exact ⟨by decide, hft, htf⟩

end CountermodelZeroDistanceDistinct

/- Requirement 10 countermodel: an equality-invariant quotient map `q : Fin 3 → Bool`
    (merging `1` and `2` while keeping `0` separate) destroys BOTH a quantitative
    obstruction (`minDist 0 2 = 11 > 10` collapses to `1 ≤ 10`) AND a directional
    irreversibility (`minDist 2 1 = ⊤` collapses to `0`). -/
namespace CountermodelQuotientDestroysObstruction

def v0 : Fin 3 := ⟨0, by decide⟩
def v1 : Fin 3 := ⟨1, by decide⟩
def v2 : Fin 3 := ⟨2, by decide⟩

private theorem fin3_cases (x : Fin 3) : x = v0 ∨ x = v1 ∨ x = v2 := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)
  | n + 3, hn => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 n) hn)

def G : WeightedDigraph (Fin 3) where
  edge x y :=
    match x.val, y.val with
    | 0, 1 => some 1
    | 1, 2 => some 10
    | _, _ => none

def q (x : Fin 3) : Bool :=
  match x.val with
  | 0 => false
  | _ => true

def Gq : WeightedDigraph Bool := quotientGraph G q

theorem G_dist_0_2 : minDist G v0 v2 = (11 : ℕ) := by
  let hp : DPath G v0 v2 :=
    .cons (show G.edge v0 v1 = some 1 from rfl)
      (DPath.single (show G.edge v1 v2 = some 10 from rfl))
  let φ : Fin 3 → ℤ := fun x => match x.val with | 0 => 0 | 1 => 1 | _ => 11
  have hφ : AdmissiblePotential G φ := by
    intro x y c h
    rcases fin3_cases x with rfl | rfl | rfl <;>
      rcases fin3_cases y with rfl | rfl | rfl <;>
      simp [G, v0, v1, v2] at h
    · subst h; decide
    · subst h; decide
  exact (matching_receipts_certify_optimal G hp φ hφ rfl).2.2

theorem G_reverse_2_1_unreachable : minDist G v2 v1 = ⊤ := by
  rw [minDist_eq_top_iff_not_reachable]
  rintro ⟨p⟩
  cases p with
  | cons h _ =>
    rename_i y _ _
    rcases fin3_cases y with rfl | rfl | rfl <;> simp [G, v0, v1, v2] at h

theorem quotient_destroys_quantitative_and_directional :
    minDist Gq (q v0) (q v2) ≤ (1 : ℕ) ∧ minDist Gq (q v2) (q v1) = (0 : ℕ) := by
  refine ⟨?_, ?_⟩
  · have hstep := quotientGraph_edgeCostNonincreasing G q v0 v1 1 rfl
    rcases hstep with heq | ⟨c', hc', hle⟩
    · exact (by first | cases heq | exact absurd heq (by simp))
    · have hpath : minDist Gq false true ≤ (c' : WithTop ℕ) :=
        minDist_le_path_cost Gq (DPath.single hc')
      exact le_trans hpath (WithTop.coe_le_coe.mpr hle)
  · exact minDist_self Gq true

end CountermodelQuotientDestroysObstruction

/- Protected subgraph separation countermodel:
    `0 → 1` (cost 1), `1 → 2` (cost 1), `0 → 2` (cost 10), with `1` unprotected (`¬ Prot 1`).
    Unprotected `minDist 0 2 = 2`, while protected `minDist 0 2 = 10` (strictly greater,
    certified by a protected potential that does not extend to an admissible potential on `G`). -/
namespace CountermodelProtectedSubgraph

def v0 : Fin 3 := ⟨0, by decide⟩
def v1 : Fin 3 := ⟨1, by decide⟩
def v2 : Fin 3 := ⟨2, by decide⟩

private theorem fin3_cases (x : Fin 3) : x = v0 ∨ x = v1 ∨ x = v2 := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)
  | n + 3, hn => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 n) hn)

def G : WeightedDigraph (Fin 3) where
  edge x y :=
    match x.val, y.val with
    | 0, 1 => some 1
    | 1, 2 => some 1
    | 0, 2 => some 10
    | _, _ => none

def Prot (x : Fin 3) : Prop := x ≠ v1

instance : DecidablePred Prot := fun x => inferInstanceAs (Decidable (x ≠ v1))

def s0 : {x : Fin 3 // Prot x} := ⟨v0, by decide⟩
def s2 : {x : Fin 3 // Prot x} := ⟨v2, by decide⟩

theorem unprotected_dist : minDist G v0 v2 = (2 : ℕ) := by
  let hp : DPath G v0 v2 :=
    .cons (show G.edge v0 v1 = some 1 from rfl)
      (DPath.single (show G.edge v1 v2 = some 1 from rfl))
  let φ : Fin 3 → ℤ := fun x => match x.val with | 0 => 0 | 1 => 1 | _ => 2
  have hφ : AdmissiblePotential G φ := by
    intro x y c h
    rcases fin3_cases x with rfl | rfl | rfl <;>
      rcases fin3_cases y with rfl | rfl | rfl <;>
      simp [G, v0, v1, v2] at h <;> subst h <;> decide
  exact (matching_receipts_certify_optimal G hp φ hφ rfl).2.2

theorem protected_dist : minDist (protectedSubgraph G Prot) s0 s2 = (10 : ℕ) := by
  let hp : DPath (protectedSubgraph G Prot) s0 s2 :=
    DPath.single (show (protectedSubgraph G Prot).edge s0 s2 = some 10 from rfl)
  let φ : {x : Fin 3 // Prot x} → ℤ := fun x => if x.val = v0 then 0 else 10
  have hφ : AdmissiblePotential (protectedSubgraph G Prot) φ := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ c h
    rcases fin3_cases x with rfl | rfl | rfl
    · rcases fin3_cases y with rfl | rfl | rfl
      · simp [protectedSubgraph, G, v0, v1, v2] at h
      · exact False.elim (hy rfl)
      · simp [protectedSubgraph, G, v0, v1, v2] at h; subst h; simp [φ, v0, v2]
    · exact False.elim (hx rfl)
    · rcases fin3_cases y with rfl | rfl | rfl <;> simp [protectedSubgraph, G, v0, v1, v2] at h
  exact (matching_receipts_certify_optimal (protectedSubgraph G Prot) hp φ hφ rfl).2.2

theorem protected_dist_strictly_larger :
    minDist G v0 v2 < minDist (protectedSubgraph G Prot) s0 s2 := by
  rw [unprotected_dist, protected_dist]
  exact WithTop.coe_lt_coe.mpr (by decide)

end CountermodelProtectedSubgraph

end DirectedQuantitativeDuality

#print axioms DirectedQuantitativeDuality.exists_short_path_le_cost
#print axioms DirectedQuantitativeDuality.distAtMost_le_coe_iff
#print axioms DirectedQuantitativeDuality.minDist_le_coe_iff
#print axioms DirectedQuantitativeDuality.minDist_triangle_edge
#print axioms DirectedQuantitativeDuality.exists_path_of_minDist_eq_coe
#print axioms DirectedQuantitativeDuality.minDist_ne_top_iff_reachable
#print axioms DirectedQuantitativeDuality.potential_le_path_cost
#print axioms DirectedQuantitativeDuality.cappedPotential_admissible
#print axioms DirectedQuantitativeDuality.cappedPotential_attains_minDist
#print axioms DirectedQuantitativeDuality.strong_duality_reachable
#print axioms DirectedQuantitativeDuality.potential_unbounded_of_unreachable
#print axioms DirectedQuantitativeDuality.budget_obstruction_iff_potential
#print axioms DirectedQuantitativeDuality.path_upper_bound_receipt
#print axioms DirectedQuantitativeDuality.matching_receipts_certify_optimal
#print axioms DirectedQuantitativeDuality.minDist_le_protected_minDist
#print axioms DirectedQuantitativeDuality.admissible_restrict_protected
#print axioms DirectedQuantitativeDuality.path_transport_cost_le
#print axioms DirectedQuantitativeDuality.minDist_map_le
#print axioms DirectedQuantitativeDuality.pullback_admissible_potential
#print axioms DirectedQuantitativeDuality.budget_obstruction_reflects
#print axioms DirectedQuantitativeDuality.minDist_exact_of_retraction
#print axioms DirectedQuantitativeDuality.quotientGraph_edgeCostNonincreasing
#print axioms DirectedQuantitativeDuality.CountermodelAsymmetry.oneWay_asymmetric
#print axioms DirectedQuantitativeDuality.CountermodelAsymmetry.finiteAsym_dists
#print axioms DirectedQuantitativeDuality.CountermodelZeroDistanceDistinct.zero_dist_both_ways
#print axioms DirectedQuantitativeDuality.CountermodelQuotientDestroysObstruction.quotient_destroys_quantitative_and_directional
#print axioms DirectedQuantitativeDuality.CountermodelProtectedSubgraph.protected_dist_strictly_larger