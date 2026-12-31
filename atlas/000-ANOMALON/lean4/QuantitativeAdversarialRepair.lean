import Mathlib

/-!
# 019 — Quantitative adversarial repair

Minimax reachability-cost duality for finite protected two-player games with
adversarial branching, nonnegative (possibly zero) costs, zero-cost cycles,
and unreachable targets:
1. Finite protected games `ProtectedGame X Act` with partial actions
   (`outcomes x a = []` = disabled), intermediate protection enforced on every
   adversarial outcome, empty-menu / zero-cost / unprotected-start handling.
2. Exact winning strategy trees `WinTree` (arbitrary history-dependent
   strategies) and constructive cycle elimination proving depth `< |states|`.
3. Constructive bounded-horizon value iteration `valAtMost` stabilizing at
   `minimaxVal` with exact Bellman fixed-point equation.
4. Lexicographic `(val, rank)` extraction of a memoryless positional optimal
   strategy `optPosStrategy` that strictly descends `Prod.Lex (<) (<)` on every
   adversarial branch — provably terminating even in the presence of zero-cost
   cycles — and attains `minimaxVal`.
5. Matching lower-bound certificates (`LowerCertTop`, `LowerCertNat` via
   `cappedVal`) and explicit positional adversarial counter-strategy
   `optAdvStrategy`, proving exact minimax duality, budget obstruction duality,
   unbounded lower bounds and trapping invariants for unreachable targets, and
   matching dual optimality certificates.
6. Explicit countermodels for zero-cost cycle traps (both solvable and
   unsolvable), adversarial branching vs. optimistic shortest paths, and
   protection-induced cost increase / inexpressibility.
-/

namespace QuantitativeAdversarialRepair

universe u v

/-! ## Section 1: Finite protected games and list extremal helpers -/

/-- A finite protected quantitative reachability game with adversarial branching.
    At state `x`, Repairer chooses `a ∈ menu` with `outcomes x a ≠ []` and all
    outcomes protected; Adversary then chooses any `(y, c) ∈ outcomes x a`,
    moving to `y` at nonnegative integer cost `c : ℕ` (allowing `c = 0`). -/
structure ProtectedGame (X : Type u) (Act : Type v) where
  menu : List Act
  Prot : X → Prop
  Goal : X → Prop
  outcomes : X → Act → List (X × ℕ)

/-- An action `a` is protected-admissible at `x` if `Prot x`, `a ∈ menu`,
    `outcomes x a` is nonempty, and every adversarial outcome stays in `Prot`. -/
def AdmissibleAction {X : Type u} {Act : Type v}
    (G : ProtectedGame X Act) (x : X) (a : Act) : Prop :=
  G.Prot x ∧ a ∈ G.menu ∧ G.outcomes x a ≠ [] ∧ ∀ p ∈ G.outcomes x a, G.Prot p.1

/-- Maximum of a list of natural numbers (`0` on `[]`). -/
def listMaxNat : List ℕ → ℕ
  | [] => 0
  | n :: rest => max n (listMaxNat rest)

/-- Sum of a list of natural numbers. -/
def listSumNat : List ℕ → ℕ
  | [] => 0
  | n :: rest => n + listSumNat rest

/-- Supremum of a list in `WithTop ℕ` (`0` on `[]`). -/
def listSupTop : List (WithTop ℕ) → WithTop ℕ
  | [] => (0 : ℕ)
  | a :: rest => max a (listSupTop rest)

/-- Infimum of a list in `WithTop ℕ` (`⊤` on `[]`). -/
def listInfTop : List (WithTop ℕ) → WithTop ℕ
  | [] => ⊤
  | a :: rest => min a (listInfTop rest)

theorem le_listMaxNat_of_mem : ∀ {L : List ℕ} {n : ℕ}, n ∈ L → n ≤ listMaxNat L
  | [], _, h => by cases h
  | a :: rest, n, h => by
      rcases List.mem_cons.mp h with rfl | htail
      · exact le_max_left _ _
      · exact le_trans (le_listMaxNat_of_mem htail) (le_max_right a _)

theorem listMaxNat_le_iff : ∀ {L : List ℕ} {B : ℕ}, listMaxNat L ≤ B ↔ ∀ n ∈ L, n ≤ B
  | [], _ => ⟨fun _ _ h => (by cases h), fun _ => Nat.zero_le _⟩
  | a :: rest, B => by
      simp only [listMaxNat, max_le_iff, listMaxNat_le_iff]
      constructor
      · rintro ⟨ha, hrest⟩ n hn
        rcases List.mem_cons.mp hn with rfl | ht
        · exact ha
        · exact hrest n ht
      · intro hall
        exact ⟨hall a List.mem_cons_self, fun n hn => hall n (List.mem_cons_of_mem a hn)⟩

theorem le_listSumNat_of_mem : ∀ {L : List ℕ} {n : ℕ}, n ∈ L → n ≤ listSumNat L
  | [], _, h => by cases h
  | a :: rest, n, h => by
      rcases List.mem_cons.mp h with rfl | htail
      · simp [listSumNat]
      · have ih := le_listSumNat_of_mem htail
        simp only [listSumNat]
        omega

theorem listSupTop_le_iff_of_ne_nil :
    ∀ {L : List (WithTop ℕ)} (hne : L ≠ []) {v : WithTop ℕ},
      listSupTop L ≤ v ↔ ∀ a ∈ L, a ≤ v
  | [], hne, _ => False.elim (hne rfl)
  | [a], _, v => by
      simp only [listSupTop, List.mem_singleton, forall_eq]
      have h0 : ((0 : ℕ) : WithTop ℕ) ≤ a := zero_le
      rw [max_eq_left h0]
  | a :: b :: rest, _, v => by
      simp only [listSupTop, max_le_iff,
        listSupTop_le_iff_of_ne_nil (List.cons_ne_nil b rest)]
      constructor
      · rintro ⟨ha, hrest⟩ x hx
        rcases List.mem_cons.mp hx with rfl | ht
        · exact ha
        · exact (listSupTop_le_iff_of_ne_nil (List.cons_ne_nil b rest)).mp
            (by simpa only [listSupTop, max_le_iff] using hrest) x ht
      · intro hall
        have h := (listSupTop_le_iff_of_ne_nil (List.cons_ne_nil b rest)).mpr
          fun x hx => hall x (List.mem_cons_of_mem a hx)
        exact ⟨hall a List.mem_cons_self, by simpa only [listSupTop, max_le_iff] using h⟩

theorem exists_mem_eq_listSupTop :
    ∀ {L : List (WithTop ℕ)} (_hne : L ≠ []), ∃ a ∈ L, a = listSupTop L
  | [], hne => False.elim (hne rfl)
  | [a], _ => by
      refine ⟨a, List.mem_singleton.mpr rfl, ?_⟩
      simp only [listSupTop]
      exact (max_eq_left (zero_le)).symm
  | a :: b :: rest, _ => by
      obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_listSupTop (L := b :: rest) (List.cons_ne_nil b rest)
      rcases le_total a (listSupTop (b :: rest)) with hle | hge
      · refine ⟨m, List.mem_cons_of_mem a hm, ?_⟩
        rw [hmeq]; exact (max_eq_right hle).symm
      · refine ⟨a, List.mem_cons_self, ?_⟩
        exact (max_eq_left hge).symm

theorem listInfTop_le_of_mem : ∀ {L : List (WithTop ℕ)} {a : WithTop ℕ}, a ∈ L → listInfTop L ≤ a
  | [], _, h => by cases h
  | x :: rest, a, h => by
      rcases List.mem_cons.mp h with rfl | htail
      · exact min_le_left _ _
      · exact le_trans (min_le_right x _) (listInfTop_le_of_mem htail)

theorem le_listInfTop_iff : ∀ {L : List (WithTop ℕ)} {v : WithTop ℕ},
    v ≤ listInfTop L ↔ ∀ a ∈ L, v ≤ a
  | [], _ => ⟨fun _ _ h => (by cases h), fun _ => le_top⟩
  | x :: rest, v => by
      simp only [listInfTop, le_min_iff, le_listInfTop_iff]
      constructor
      · rintro ⟨hx, hrest⟩ a ha
        rcases List.mem_cons.mp ha with rfl | ht
        · exact hx
        · exact hrest a ht
      · intro hall
        exact ⟨hall x List.mem_cons_self, fun a ha => hall a (List.mem_cons_of_mem x ha)⟩

theorem listInfTop_le_coe_iff : ∀ {L : List (WithTop ℕ)} {d : ℕ},
    listInfTop L ≤ (d : WithTop ℕ) ↔ ∃ a ∈ L, a ≤ (d : WithTop ℕ)
  | [], d => by
      simp only [listInfTop, top_le_iff]
      exact ⟨fun h => False.elim (WithTop.coe_ne_top h), fun ⟨_, h, _⟩ => (by cases h)⟩
  | x :: rest, d => by
      simp only [listInfTop, min_le_iff, listInfTop_le_coe_iff]
      constructor
      · rintro (hx | ⟨a, ha, had⟩)
        · exact ⟨x, List.mem_cons_self, hx⟩
        · exact ⟨a, List.mem_cons_of_mem x ha, had⟩
      · rintro ⟨a, ha, had⟩
        rcases List.mem_cons.mp ha with rfl | ht
        · exact Or.inl had
        · exact Or.inr ⟨a, ht, had⟩

theorem exists_mem_eq_listInfTop :
    ∀ {L : List (WithTop ℕ)} (_hne : L ≠ []), ∃ a ∈ L, a = listInfTop L
  | [], hne => False.elim (hne rfl)
  | [a], _ => ⟨a, List.mem_singleton.mpr rfl, by simp [listInfTop]⟩
  | a :: b :: rest, _ => by
      obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_listInfTop (L := b :: rest) (List.cons_ne_nil b rest)
      rcases le_total a (listInfTop (b :: rest)) with hle | hge
      · exact ⟨a, List.mem_cons_self, (min_eq_left hle).symm⟩
      · exact ⟨m, List.mem_cons_of_mem a hm, hmeq.trans (min_eq_right hge).symm⟩

/-! ## Section 2: Winning strategy trees and constructive cycle elimination -/

/-- A guaranteed-terminating, intermediate-protected Repairer winning strategy tree from `x`
    (capturing arbitrary history-dependent strategies). Every adversarial branch must
    terminate in `Goal` while staying in `Prot`. -/
inductive WinTree {X : Type u} {Act : Type v} (G : ProtectedGame X Act) : X → Type (max u v) where
  | goal {x : X} (hprot : G.Prot x) (hgoal : G.Goal x) : WinTree G x
  | step {x : X} (a : Act) (hadm : AdmissibleAction G x a)
      (next : ∀ p ∈ G.outcomes x a, WinTree G p.1) : WinTree G x

/-- Worst-case number of steps (height) of a winning strategy tree. -/
def WinTree.depth {X : Type u} {Act : Type v} {G : ProtectedGame X Act} :
    ∀ {x : X}, WinTree G x → ℕ
  | _, .goal _ _ => 0
  | x, .step a _ next => 1 + listMaxNat ((G.outcomes x a).attach.map fun ⟨p, hp⟩ => (next p hp).depth)

/-- Worst-case total cost across all adversarial branches of a winning strategy tree. -/
def WinTree.worstCost {X : Type u} {Act : Type v} {G : ProtectedGame X Act} :
    ∀ {x : X}, WinTree G x → ℕ
  | _, .goal _ _ => 0
  | x, .step a _ next =>
      listMaxNat ((G.outcomes x a).attach.map fun ⟨p, hp⟩ => p.2 + (next p hp).worstCost)

/-- Total node count of a winning strategy tree (strictly decreases on every proper subtree,
    enabling cycle elimination even on zero-cost cycles). -/
def WinTree.nodes {X : Type u} {Act : Type v} {G : ProtectedGame X Act} :
    ∀ {x : X}, WinTree G x → ℕ
  | _, .goal _ _ => 1
  | x, .step a _ next =>
      1 + listSumNat ((G.outcomes x a).attach.map fun ⟨p, hp⟩ => (next p hp).nodes)

theorem WinTree.nodes_pos {X : Type u} {Act : Type v} {G : ProtectedGame X Act}
    {x : X} (T : WinTree G x) : 0 < T.nodes := by
  cases T <;> simp [WinTree.nodes]

theorem WinTree.root_prot {X : Type u} {Act : Type v} {G : ProtectedGame X Act}
    {x : X} (T : WinTree G x) : G.Prot x := by
  cases T with
  | goal hp _ => exact hp
  | step _ hadm _ => exact hadm.1

private theorem child_nodes_lt {X : Type u} {Act : Type v} {G : ProtectedGame X Act}
    {x : X} (a : Act) (hadm : AdmissibleAction G x a)
    (next : ∀ p ∈ G.outcomes x a, WinTree G p.1)
    {p : X × ℕ} (hp : p ∈ G.outcomes x a) :
    (next p hp).nodes < (WinTree.step a hadm next).nodes := by
  have hmem : (next p hp).nodes ∈
      (G.outcomes x a).attach.map (fun q => (next q.1 q.2).nodes) :=
    List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ ⟨p, hp⟩, rfl⟩
  have hle := le_listSumNat_of_mem hmem
  simp only [WinTree.nodes]
  omega

private theorem child_cost_le {X : Type u} {Act : Type v} {G : ProtectedGame X Act}
    {x : X} (a : Act) (hadm : AdmissibleAction G x a)
    (next : ∀ p ∈ G.outcomes x a, WinTree G p.1)
    {p : X × ℕ} (hp : p ∈ G.outcomes x a) :
    p.2 + (next p hp).worstCost ≤ (WinTree.step a hadm next).worstCost := by
  have hmem : p.2 + (next p hp).worstCost ∈
      (G.outcomes x a).attach.map (fun q => q.1.2 + (next q.1 q.2).worstCost) :=
    List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ ⟨p, hp⟩, rfl⟩
  exact le_listMaxNat_of_mem hmem

private theorem nodup_length_le_of_subset {α : Type u} [DecidableEq α] :
    ∀ (l u : List α), l.Nodup → (∀ a ∈ l, a ∈ u) → l.length ≤ u.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, u, hnd, hsub => by
      have hx_mem : x ∈ u := hsub x List.mem_cons_self
      have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hsub' : ∀ a ∈ xs, a ∈ u.erase x := fun a ha =>
        (List.mem_erase_of_ne (fun h : a = x => hx_not (by rw [← h]; exact ha))).mpr (hsub a (List.mem_cons_of_mem x ha))
      have hih := nodup_length_le_of_subset xs (u.erase x) hxs_nd hsub'
      have h1 := List.length_erase_of_mem hx_mem
      have h2 := List.length_pos_of_mem hx_mem
      simp only [List.length_cons]
      omega

private theorem list_ball_or_exists {α : Type*} {P : Prop} {Q : α → Prop} :
    ∀ (L : List α), (∀ a ∈ L, P ∨ Q a) → P ∨ (∀ a ∈ L, Q a)
  | [], _ => Or.inr fun _ h => by cases h
  | a :: as, h =>
      match h a List.mem_cons_self with
      | Or.inl hp => Or.inl hp
      | Or.inr hqa =>
          match list_ball_or_exists as (fun b hb => h b (List.mem_cons_of_mem a hb)) with
          | Or.inl hp => Or.inl hp
          | Or.inr hqas => Or.inr fun b hb => by
              rcases List.mem_cons.mp hb with rfl | ht
              · exact hqa
              · exact hqas b ht

private theorem exists_dep_fun_on_list {α : Type*} [DecidableEq α]
    {β : α → Type*} {R : ∀ a, β a → Prop} :
    ∀ (L : List α), (∀ a ∈ L, ∃ b : β a, R a b) →
      ∃ f : ∀ a ∈ L, β a, ∀ a (ha : a ∈ L), R a (f a ha)
  | [], _ => ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | a :: as, h => by
      obtain ⟨ba, hba⟩ := h a List.mem_cons_self
      obtain ⟨fas, hfas⟩ := exists_dep_fun_on_list as (fun x hx => h x (List.mem_cons_of_mem a hx))
      refine ⟨fun x hx => if hxa : x = a then hxa ▸ ba else
        fas x (by rcases List.mem_cons.mp hx with rfl | ht; exact absurd rfl hxa; exact ht), ?_⟩
      intro x hx
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceDIte]; exact hba
      · simp only [hxa, ↓reduceDIte]; exact hfas x _

/-- Constructive game-tree cycle elimination (zero classical choice, immune to zero-cost cycles):
    every winning strategy tree `T` can be pruned into a winning strategy tree `T'` of
    depth `< states.length` and `worstCost ≤ T.worstCost`. -/
private theorem pruneWinTree_aux {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states) (G : ProtectedGame X Act) :
    ∀ (n : ℕ) {x : X} (T : WinTree G x), T.nodes ≤ n →
      ∀ (seen : List X), seen.Nodup → x ∉ seen →
        (∃ v ∈ seen, ∃ sub : WinTree G v, sub.worstCost ≤ T.worstCost ∧ sub.nodes < T.nodes) ∨
        (∃ T' : WinTree G x, T'.depth + seen.length < states.length ∧ T'.worstCost ≤ T.worstCost)
  | 0, _, T, hle, _, _, _ => False.elim (by have := T.nodes_pos; omega)
  | n + 1, x, T, hle, seen, hnd, hxnot => by
      cases T with
      | goal hprot hgoal =>
        right
        refine ⟨.goal hprot hgoal, ?_, le_rfl⟩
        have hnd' : (x :: seen).Nodup := List.nodup_cons.mpr ⟨hxnot, hnd⟩
        have hlen := nodup_length_le_of_subset (x :: seen) states hnd' (fun a _ => hstates a)
        simp only [WinTree.depth, List.length_cons] at hlen ⊢
        omega
      | step a hadm next =>
        have hnd' : (x :: seen).Nodup := List.nodup_cons.mpr ⟨hxnot, hnd⟩
        have hchild : ∀ p ∈ G.outcomes x a,
            (∃ v ∈ seen, ∃ sub : WinTree G v,
              sub.worstCost ≤ (WinTree.step a hadm next).worstCost ∧
              sub.nodes < (WinTree.step a hadm next).nodes) ∨
            (∃ sub : WinTree G x,
              sub.worstCost ≤ (WinTree.step a hadm next).worstCost ∧
              sub.nodes < (WinTree.step a hadm next).nodes) ∨
            (∃ Tp : WinTree G p.1,
              Tp.depth + (x :: seen).length < states.length ∧
              ∀ hp : p ∈ G.outcomes x a, Tp.worstCost ≤ (next p hp).worstCost) := by
          intro p hp
          have hcnodes := child_nodes_lt a hadm next hp
          have hccost := child_cost_le a hadm next hp
          by_cases hpx : p.1 = x
          · right; left
            have hcost : (next p hp).worstCost ≤ (WinTree.step a hadm next).worstCost := by omega
            generalize (WinTree.step a hadm next).worstCost = C at hcost ⊢
            generalize (WinTree.step a hadm next).nodes = N at hcnodes ⊢
            generalize next p hp = T₀ at hcost hcnodes
            revert T₀
            rw [hpx]
            exact fun T₀ h1 h2 => ⟨T₀, h1, h2⟩
          · by_cases hpseen : p.1 ∈ seen
            · left
              exact ⟨p.1, hpseen, next p hp, by omega, hcnodes⟩
            · have hpnot : p.1 ∉ x :: seen := fun h => by
                rcases List.mem_cons.mp h with rfl | ht
                · exact hpx rfl
                · exact hpseen ht
              rcases pruneWinTree_aux states hstates G n (next p hp) (by omega)
                  (x :: seen) hnd' hpnot with ⟨v, hv, sub, hscost, hsnodes⟩ | ⟨Tp, hTp_d, hTp_c⟩
              · rcases List.mem_cons.mp hv with rfl | hvseen
                · right; left
                  exact ⟨sub, by omega, by omega⟩
                · left
                  exact ⟨v, hvseen, sub, by omega, by omega⟩
              · right; right
                exact ⟨Tp, hTp_d, fun _ => hTp_c⟩
        rcases list_ball_or_exists (G.outcomes x a)
            (P := (∃ v ∈ seen, ∃ sub : WinTree G v,
                    sub.worstCost ≤ (WinTree.step a hadm next).worstCost ∧
                    sub.nodes < (WinTree.step a hadm next).nodes) ∨
                  (∃ sub : WinTree G x,
                    sub.worstCost ≤ (WinTree.step a hadm next).worstCost ∧
                    sub.nodes < (WinTree.step a hadm next).nodes))
            (Q := fun p => ∃ (hp : p ∈ G.outcomes x a) (Tp : WinTree G p.1),
                    Tp.depth + (x :: seen).length < states.length ∧
                    Tp.worstCost ≤ (next p hp).worstCost)
            (fun p hp => by
              rcases hchild p hp with h1 | h2 | ⟨Tp, hd, hc⟩
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h2)
              · exact Or.inr ⟨hp, Tp, hd, hc hp⟩) with (hseen | ⟨sub, hsc, hsn⟩) | hall
        · exact Or.inl hseen
        · rcases pruneWinTree_aux states hstates G n sub (by omega) seen hnd hxnot with
            ⟨v, hv, sub', hc', hn'⟩ | ⟨T', hd', hc'⟩
          · exact Or.inl ⟨v, hv, sub', Nat.le_trans hc' hsc, Nat.lt_trans hn' hsn⟩
          · exact Or.inr ⟨T', hd', Nat.le_trans hc' hsc⟩
        · have hall' : ∀ p ∈ G.outcomes x a, ∃ Tp : WinTree G p.1,
              Tp.depth + (x :: seen).length < states.length ∧
              ∀ hp : p ∈ G.outcomes x a, Tp.worstCost ≤ (next p hp).worstCost := by
            intro p hp
            rcases hall p hp with ⟨_, Tp, hd, hc⟩
            exact ⟨Tp, hd, fun _ => hc⟩
          obtain ⟨next', hnext'⟩ := exists_dep_fun_on_list (G.outcomes x a) hall'
          right
          refine ⟨.step a hadm next', ?_, ?_⟩
          · simp only [WinTree.depth]
            have hbound : listMaxNat ((G.outcomes x a).attach.map fun ⟨p, hp⟩ => (next' p hp).depth)
                + (seen.length + 1) < states.length := by
              have hle_m : listMaxNat ((G.outcomes x a).attach.map fun ⟨p, hp⟩ => (next' p hp).depth)
                  ≤ states.length - seen.length - 2 := by
                rw [listMaxNat_le_iff]
                intro d hd
                rcases List.mem_map.mp hd with ⟨⟨p, hp⟩, _, rfl⟩
                have hpd := (hnext' p hp).1
                simp only [List.length_cons] at hpd
                change (next' p hp).depth ≤ _
                omega
              obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil _ hadm.2.2.1
              have hpd₀ := (hnext' p₀ hp₀).1
              simp only [List.length_cons] at hpd₀
              exact lt_of_le_of_lt (Nat.add_le_add_right hle_m _) (by omega)
            have e : ∀ m s : ℕ, 1 + m + s = m + (s + 1) := by intros; omega
            exact lt_of_eq_of_lt (e _ _) hbound
          · refine listMaxNat_le_iff.mpr ?_
            intro c hc
            rcases List.mem_map.mp hc with ⟨⟨p, hp⟩, _, rfl⟩
            have hc1 := (hnext' p hp).2 hp
            have hc2 := child_cost_le a hadm next hp
            change p.2 + (next' p hp).worstCost ≤ _
            omega

theorem exists_shallow_winTree {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states) (G : ProtectedGame X Act)
    {x : X} (T : WinTree G x) :
    ∃ T' : WinTree G x, T'.depth < states.length ∧ T'.worstCost ≤ T.worstCost := by
  rcases pruneWinTree_aux states hstates G T.nodes T le_rfl [] List.nodup_nil (by simp) with
    ⟨_, hv, _⟩ | ⟨T', hd, hc⟩
  · cases hv
  · exact ⟨T', by simpa using hd, hc⟩

/-! ## Section 3: Exact bounded-horizon value iteration and Bellman fixed point -/

/-- Worst-case value of taking action `a` at `x` given continuation values `prev`
    (`⊤` if `a` is not protected-admissible at `x`). -/
def actionVal {X : Type u} {Act : Type v}
    (G : ProtectedGame X Act) [DecidablePred G.Prot]
    (prev : X → WithTop ℕ) (x : X) (a : Act) : WithTop ℕ :=
  if G.Prot x ∧ G.outcomes x a ≠ [] ∧ ∀ p ∈ G.outcomes x a, G.Prot p.1 then
    listSupTop ((G.outcomes x a).map fun p => prev p.1 + (p.2 : WithTop ℕ))
  else ⊤

/-- Exact `k`-step minimax protected reachability cost from `x` (100% computable). -/
def valAtMost {X : Type u} {Act : Type v}
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal] :
    ℕ → X → WithTop ℕ
  | 0, x => if G.Prot x ∧ G.Goal x then (0 : ℕ) else ⊤
  | k + 1, x =>
      min (valAtMost G k x)
        (listInfTop (G.menu.map fun a => actionVal G (valAtMost G k) x a))

/-- Stabilized exact minimax reachability cost (taking `⊤` when target is unreachable). -/
def minimaxVal {X : Type u} {Act : Type v}
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    (states : List X) (x : X) : WithTop ℕ :=
  valAtMost G states.length x

theorem valAtMost_anti_k {X : Type u} {Act : Type v}
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (x : X) :
    valAtMost G k₂ x ≤ valAtMost G k₁ x := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (min_le_left _ _) ih

/-- Exact constructive correspondence: `valAtMost G k x ≤ B` iff there exists a winning
    strategy tree from `x` of depth `≤ k` and worst-case cost `≤ B`. -/
theorem valAtMost_le_coe_iff {X : Type u} {Act : Type v} [DecidableEq X]
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal] :
    ∀ (k : ℕ) (x : X) (B : ℕ),
      valAtMost G k x ≤ (B : WithTop ℕ) ↔
        ∃ T : WinTree G x, T.depth ≤ k ∧ T.worstCost ≤ B
  | 0, x, B => by
      dsimp only [valAtMost]
      by_cases h : G.Prot x ∧ G.Goal x
      · rw [if_pos h]
        exact ⟨fun _ => ⟨WinTree.goal h.1 h.2, le_rfl, Nat.zero_le B⟩, fun _ => Nat.cast_le.mpr (Nat.zero_le B)⟩
      · simp only [h, ↓reduceIte, top_le_iff]
        refine ⟨fun htop => False.elim (WithTop.coe_ne_top htop), ?_⟩
        rintro ⟨T, hd, _⟩
        cases T with
        | goal hp hg => exact absurd ⟨hp, hg⟩ h
        | step _ _ _ => simp [WinTree.depth] at hd
  | k + 1, x, B => by
      dsimp only [valAtMost]
      rw [min_le_iff, listInfTop_le_coe_iff, valAtMost_le_coe_iff G k x B]
      constructor
      · rintro (⟨T, hd, hc⟩ | ⟨v, hv, hvB⟩)
        · exact ⟨T, Nat.le_succ_of_le hd, hc⟩
        · rcases List.mem_map.mp hv with ⟨a, ha_menu, rfl⟩
          dsimp only [actionVal] at hvB
          by_cases hadm_cond : G.Prot x ∧ G.outcomes x a ≠ [] ∧ ∀ p ∈ G.outcomes x a, G.Prot p.1
          · rw [if_pos hadm_cond] at hvB
            have hne_map : (G.outcomes x a).map (fun p => valAtMost G k p.1 + (p.2 : WithTop ℕ)) ≠ [] := by
              intro hnil
              exact hadm_cond.2.1 (List.map_eq_nil_iff.mp hnil)
            rw [listSupTop_le_iff_of_ne_nil hne_map] at hvB
            have hbranch : ∀ p ∈ G.outcomes x a,
                ∃ Tp : WinTree G p.1, Tp.depth ≤ k ∧ p.2 + Tp.worstCost ≤ B := by
              intro p hp
              have hp_le := hvB _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
              cases hvp : valAtMost G k p.1 with
              | top =>
                rw [hvp] at hp_le
                change (⊤ : WithTop ℕ) + (p.2 : WithTop ℕ) ≤ (B : WithTop ℕ) at hp_le
                rw [top_add, top_le_iff] at hp_le
                exact False.elim (WithTop.coe_ne_top hp_le)
              | coe dp =>
                rw [hvp] at hp_le
                have hnat : dp + p.2 ≤ B := by
                  have h : ((dp + p.2 : ℕ) : WithTop ℕ) ≤ (B : WithTop ℕ) := by
                    rw [Nat.cast_add]; exact hp_le
                  exact Nat.cast_le.mp h
                obtain ⟨Tp, hd, hc⟩ := (valAtMost_le_coe_iff G k p.1 dp).mp (le_of_eq hvp)
                exact ⟨Tp, hd, by omega⟩
            obtain ⟨next, hnext⟩ := exists_dep_fun_on_list (G.outcomes x a) hbranch
            have hadm : AdmissibleAction G x a := ⟨hadm_cond.1, ha_menu, hadm_cond.2.1, hadm_cond.2.2⟩
            refine ⟨.step a hadm next, ?_, ?_⟩
            · simp only [WinTree.depth]
              have hm : listMaxNat ((G.outcomes x a).attach.map fun ⟨p, hp⟩ => (next p hp).depth) ≤ k := by
                rw [listMaxNat_le_iff]
                intro d hd
                rcases List.mem_map.mp hd with ⟨⟨p, hp⟩, _, rfl⟩
                exact (hnext p hp).1
              exact (Nat.add_comm 1 _).trans_le (Nat.succ_le_succ hm)
            · simp only [WinTree.worstCost]
              rw [listMaxNat_le_iff]
              intro c hc
              rcases List.mem_map.mp hc with ⟨⟨p, hp⟩, _, rfl⟩
              exact (hnext p hp).2
          · simp only [hadm_cond, ↓reduceIte, top_le_iff] at hvB
            exact False.elim (WithTop.coe_ne_top hvB)
      · rintro ⟨T, hd, hc⟩
        by_cases hlek : T.depth ≤ k
        · exact Or.inl ⟨T, hlek, hc⟩
        · cases T with
          | goal hp hg => simp [WinTree.depth] at hlek
          | step a hadm next =>
            right
            refine ⟨actionVal G (valAtMost G k) x a, List.mem_map.mpr ⟨a, hadm.2.1, rfl⟩, ?_⟩
            have hadm_cond : G.Prot x ∧ G.outcomes x a ≠ [] ∧ ∀ p ∈ G.outcomes x a, G.Prot p.1 :=
              ⟨hadm.1, hadm.2.2.1, hadm.2.2.2⟩
            dsimp only [actionVal]
            rw [if_pos hadm_cond]
            have hne_map : (G.outcomes x a).map (fun p => valAtMost G k p.1 + (p.2 : WithTop ℕ)) ≠ [] := by
              intro hnil; exact hadm.2.2.1 (List.map_eq_nil_iff.mp hnil)
            rw [listSupTop_le_iff_of_ne_nil hne_map]
            intro v hv
            rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
            have hpd : (next p hp).depth ≤ k := by
              have hmem : (next p hp).depth ∈
                  (G.outcomes x a).attach.map (fun q => (next q.1 q.2).depth) :=
                List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ ⟨p, hp⟩, rfl⟩
              have hle_max := le_listMaxNat_of_mem hmem
              simp only [WinTree.depth] at hd
              omega
            have hpc : p.2 + (next p hp).worstCost ≤ B :=
              Nat.le_trans (child_cost_le a hadm next hp) hc
            have hvp := (valAtMost_le_coe_iff G k p.1 (next p hp).worstCost).mpr ⟨next p hp, hpd, le_rfl⟩
            calc valAtMost G k p.1 + (p.2 : WithTop ℕ)
                ≤ ((next p hp).worstCost : WithTop ℕ) + (p.2 : WithTop ℕ) := add_le_add_left hvp _
              _ = (((next p hp).worstCost + p.2 : ℕ) : WithTop ℕ) := (WithTop.coe_add _ _).symm
              _ ≤ (B : WithTop ℕ) := Nat.cast_le.mpr (by omega)

/-- Exact characterization of `minimaxVal` over ALL winning strategy trees of arbitrary depth. -/
theorem minimaxVal_le_coe_iff {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    (x : X) (B : ℕ) :
    minimaxVal G states x ≤ (B : WithTop ℕ) ↔ ∃ T : WinTree G x, T.worstCost ≤ B := by
  unfold minimaxVal
  rw [valAtMost_le_coe_iff]
  constructor
  · rintro ⟨T, _, hc⟩; exact ⟨T, hc⟩
  · rintro ⟨T, hc⟩
    obtain ⟨T', hd', hc'⟩ := exists_shallow_winTree states hstates G T
    exact ⟨T', Nat.le_of_lt hd', Nat.le_trans hc' hc⟩

theorem minimaxVal_le_winTree {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    {x : X} (T : WinTree G x) :
    minimaxVal G states x ≤ (T.worstCost : WithTop ℕ) :=
  (minimaxVal_le_coe_iff states hstates G x T.worstCost).mpr ⟨T, le_rfl⟩

theorem valAtMost_stabilizes {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal] (x : X) :
    valAtMost G (states.length + 1) x = minimaxVal G states x := by
  apply le_antisymm (valAtMost_anti_k G (Nat.le_succ _) x)
  cases h : valAtMost G (states.length + 1) x with
  | top => exact le_top
  | coe d =>
    obtain ⟨T, _, hc⟩ := (valAtMost_le_coe_iff G (states.length + 1) x d).mp (le_of_eq h)
    exact (minimaxVal_le_coe_iff states hstates G x d).mpr ⟨T, hc⟩

theorem minimaxVal_of_goal {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    {x : X} (hp : G.Prot x) (hg : G.Goal x) :
    minimaxVal G states x = (0 : ℕ) := by
  have hle : minimaxVal G states x ≤ ((0 : ℕ) : WithTop ℕ) :=
    minimaxVal_le_winTree states hstates G (.goal hp hg)
  exact le_antisymm hle (zero_le)

theorem minimaxVal_of_not_prot {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    {x : X} (hnp : ¬ G.Prot x) :
    minimaxVal G states x = ⊤ := by
  cases h : minimaxVal G states x with
  | top => rfl
  | coe d =>
    obtain ⟨T, _⟩ := (minimaxVal_le_coe_iff states hstates G x d).mp (le_of_eq h)
    exact False.elim (hnp T.root_prot)

/-- Exact Bellman inequality for `minimaxVal` on every admissible action `a` at `x`. -/
theorem minimaxVal_le_actionVal {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    (x : X) {a : Act} (ha : a ∈ G.menu) :
    minimaxVal G states x ≤ actionVal G (minimaxVal G states) x a := by
  rw [← valAtMost_stabilizes states hstates G x]
  dsimp only [valAtMost]
  exact le_trans (min_le_right _ _)
    (listInfTop_le_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩))

/-! ## Section 4: Lower-bound certificates and minimax duality -/

/-- `WithTop ℕ`-valued lower-bound certificate (handles finite bounds and `⊤` unreachability). -/
def LowerCertTop {X : Type u} {Act : Type v} (G : ProtectedGame X Act)
    (φ : X → WithTop ℕ) : Prop :=
  (∀ x, G.Prot x → G.Goal x → φ x = (0 : ℕ)) ∧
  (∀ x a, AdmissibleAction G x a → ¬ G.Goal x →
    ∃ p ∈ G.outcomes x a, φ x ≤ φ p.1 + (p.2 : WithTop ℕ))

/-- `ℕ`-valued finite lower-bound certificate (certifies finite budget lower bounds `B < φ x₀`). -/
def LowerCertNat {X : Type u} {Act : Type v} (G : ProtectedGame X Act)
    (φ : X → ℕ) : Prop :=
  (∀ x, G.Prot x → G.Goal x → φ x = 0) ∧
  (∀ x a, AdmissibleAction G x a → ¬ G.Goal x →
    ∃ p ∈ G.outcomes x a, φ x ≤ φ p.1 + p.2)

/-- Soundness of `LowerCertTop` against EVERY winning strategy tree `T` (including
    arbitrarily deep history-dependent strategies and zero-cost cycles, 100% constructive!). -/
theorem lowerCertTop_le_winTree {X : Type u} {Act : Type v} {G : ProtectedGame X Act}
    {φ : X → WithTop ℕ} (hφ : LowerCertTop G φ) :
    ∀ {x : X} (T : WinTree G x), φ x ≤ (T.worstCost : WithTop ℕ)
  | x, .goal hp hg => by
      rw [hφ.1 x hp hg]
      rfl
  | x, .step a hadm next => by
      by_cases hgx : G.Goal x
      · rw [hφ.1 x hadm.1 hgx]; exact zero_le
      · obtain ⟨p, hp, hle⟩ := hφ.2 x a hadm hgx
        have ih := lowerCertTop_le_winTree hφ (next p hp)
        have hch := child_cost_le a hadm next hp
        calc φ x ≤ φ p.1 + (p.2 : WithTop ℕ) := hle
          _ ≤ ((next p hp).worstCost : WithTop ℕ) + (p.2 : WithTop ℕ) := add_le_add_left ih _
          _ = (((next p hp).worstCost + p.2 : ℕ) : WithTop ℕ) := (WithTop.coe_add _ _).symm
          _ ≤ ((WinTree.step a hadm next).worstCost : WithTop ℕ) :=
                Nat.cast_le.mpr (by omega)

/-- Soundness of `LowerCertNat` against every winning strategy tree `T` (constructive!). -/
theorem lowerCertNat_le_winTree {X : Type u} {Act : Type v} {G : ProtectedGame X Act}
    {φ : X → ℕ} (hφ : LowerCertNat G φ) :
    ∀ {x : X} (T : WinTree G x), φ x ≤ T.worstCost
  | x, .goal hp hg => by rw [hφ.1 x hp hg]; exact Nat.zero_le _
  | x, .step a hadm next => by
      by_cases hgx : G.Goal x
      · rw [hφ.1 x hadm.1 hgx]; exact Nat.zero_le _
      · obtain ⟨p, hp, hle⟩ := hφ.2 x a hadm hgx
        have ih := lowerCertNat_le_winTree hφ (next p hp)
        have hch := child_cost_le a hadm next hp
        omega

/-- `minimaxVal` itself is a valid `LowerCertTop` certificate (100% constructive!). -/
theorem minimaxVal_isLowerCertTop {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal] :
    LowerCertTop G (minimaxVal G states) := by
  refine ⟨fun x hp hg => minimaxVal_of_goal states hstates G hp hg, fun x a hadm _ => ?_⟩
  have hle := minimaxVal_le_actionVal states hstates G x hadm.2.1
  have hadm_cond : G.Prot x ∧ G.outcomes x a ≠ [] ∧ ∀ p ∈ G.outcomes x a, G.Prot p.1 :=
    ⟨hadm.1, hadm.2.2.1, hadm.2.2.2⟩
  dsimp only [actionVal] at hle
  rw [if_pos hadm_cond] at hle
  have hne_map : (G.outcomes x a).map (fun p => minimaxVal G states p.1 + (p.2 : WithTop ℕ)) ≠ [] := by
    intro hnil; exact hadm.2.2.1 (List.map_eq_nil_iff.mp hnil)
  obtain ⟨v, hv, hveq⟩ := exists_mem_eq_listSupTop hne_map
  rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
  exact ⟨p, hp, by rwa [← hveq] at hle⟩

/-- Capped finite `ℕ`-valued lower-bound certificate `cappedVal G states M`:
    handles unreachable states and zero-cost cycles uniformly. -/
def cappedVal {X : Type u} {Act : Type v}
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    (states : List X) (M : ℕ) (x : X) : ℕ :=
  match minimaxVal G states x with
  | none => M
  | some d => min d M

theorem cappedVal_isLowerCertNat {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal] (M : ℕ) :
    LowerCertNat G (cappedVal G states M) := by
  have htop := minimaxVal_isLowerCertTop states hstates G
  refine ⟨fun x hp hg => by
      unfold cappedVal
      rw [htop.1 x hp hg]
      simp,
    fun x a hadm hng => ?_⟩
  obtain ⟨p, hp, hle⟩ := htop.2 x a hadm hng
  refine ⟨p, hp, ?_⟩
  unfold cappedVal
  cases hvy : minimaxVal G states p.1 with
  | top =>
    cases hvx : minimaxVal G states x with
    | top => exact Nat.le_add_right _ _
    | coe dx => exact le_trans (Nat.min_le_right dx M) (Nat.le_add_right _ _)
  | coe dy =>
    cases hvx : minimaxVal G states x with
    | top =>
      rw [hvx, hvy] at hle
      change (⊤ : WithTop ℕ) ≤ (dy : WithTop ℕ) + (p.2 : WithTop ℕ) at hle
      rw [← Nat.cast_add, top_le_iff] at hle
      exact False.elim (WithTop.coe_ne_top hle)
    | coe dx =>
      rw [hvx, hvy] at hle
      have h : ((dx : ℕ) : WithTop ℕ) ≤ ((dy + p.2 : ℕ) : WithTop ℕ) := by
        rw [Nat.cast_add]; exact hle
      have hnat : dx ≤ dy + p.2 := Nat.cast_le.mp h
      change min dx M ≤ min dy M + p.2
      omega

/-- Exact budget-obstruction duality (constructive):
    no winning strategy tree from `x₀` has worst-case cost `≤ B` iff there exists an
    `ℕ`-valued lower-bound certificate `φ` with `B < φ x₀` (uniformly covering reachable
    and unreachable targets, zero-cost cycles, and `B = 0`). -/
theorem budget_obstruction_iff_lowerCertNat {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    (x₀ : X) (B : ℕ) :
    (∀ T : WinTree G x₀, B < T.worstCost) ↔
      ∃ φ : X → ℕ, LowerCertNat G φ ∧ B < φ x₀ := by
  constructor
  · intro hobstr
    refine ⟨cappedVal G states (B + 1), cappedVal_isLowerCertNat states hstates G (B + 1), ?_⟩
    unfold cappedVal
    cases h : minimaxVal G states x₀ with
    | top => exact Nat.lt_succ_self B
    | coe d =>
      obtain ⟨T, hT⟩ := (minimaxVal_le_coe_iff states hstates G x₀ d).mp (le_of_eq h)
      have hBd : B < d := lt_of_lt_of_le (hobstr T) hT
      change B < min d (B + 1)
      omega
  · rintro ⟨φ, hφ, hgt⟩ T
    exact lt_of_lt_of_le hgt (lowerCertNat_le_winTree hφ T)

/-- Unreachable target characterization: `minimaxVal = ⊤` iff no winning strategy tree exists
    iff `ℕ`-valued lower-bound certificates are unbounded above at `x₀`. -/
theorem unreachable_iff_unbounded_lowerCert {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal] (x₀ : X) :
    (minimaxVal G states x₀ = ⊤ ↔ ¬ Nonempty (WinTree G x₀)) ∧
    (minimaxVal G states x₀ = ⊤ ↔ ∀ B : ℕ, ∃ φ : X → ℕ, LowerCertNat G φ ∧ B < φ x₀) := by
  have h1 : minimaxVal G states x₀ = ⊤ ↔ ¬ Nonempty (WinTree G x₀) := by
    constructor
    · rintro htop ⟨T⟩
      have hle := minimaxVal_le_winTree states hstates G T
      rw [htop, top_le_iff] at hle
      exact WithTop.coe_ne_top (by first | exact hle | exact (hle).symm)
    · intro hno
      cases h : minimaxVal G states x₀ with
      | top => rfl
      | coe d =>
        obtain ⟨T, _⟩ := (minimaxVal_le_coe_iff states hstates G x₀ d).mp (le_of_eq h)
        exact False.elim (hno ⟨T⟩)
  have h2 : minimaxVal G states x₀ = ⊤ ↔ ∀ B : ℕ, ∃ φ : X → ℕ, LowerCertNat G φ ∧ B < φ x₀ := by
    rw [h1]
    constructor
    · intro hno B
      exact (budget_obstruction_iff_lowerCertNat states hstates G x₀ B).mp
        (fun T => False.elim (hno ⟨T⟩))
    · rintro hunb ⟨T⟩
      obtain ⟨φ, hφ, hgt⟩ := hunb T.worstCost
      have hle := lowerCertNat_le_winTree hφ T
      omega
  exact ⟨h1, h2⟩

/-! ## Section 5: Optimal positional Repairer strategy (immune to zero-cost cycles) & Adversarial counter-strategy -/

/-- Minimal winning horizon `optRank ≤ states.length` at which `valAtMost` attains `minimaxVal`. -/
def findFirstAttaining {X : Type u} {Act : Type v}
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    (target : WithTop ℕ) (x : X) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let prev := findFirstAttaining G target x k
      if valAtMost G prev x = target then prev else k + 1

private theorem findFirstAttaining_le {X : Type u} {Act : Type v}
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    (target : WithTop ℕ) (x : X) :
    ∀ k : ℕ, findFirstAttaining G target x k ≤ k
  | 0 => le_rfl
  | k + 1 => by
      dsimp only [findFirstAttaining]
      split_ifs
      · exact Nat.le_succ_of_le (findFirstAttaining_le G target x k)
      · exact le_rfl

private theorem findFirstAttaining_spec {X : Type u} {Act : Type v}
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    (target : WithTop ℕ) (x : X) :
    ∀ k : ℕ, valAtMost G k x = target →
      valAtMost G (findFirstAttaining G target x k) x = target ∧
      ∀ j < findFirstAttaining G target x k, valAtMost G j x ≠ target
  | 0, h0 => ⟨h0, fun _ hlt => False.elim (Nat.not_lt_zero _ hlt)⟩
  | k + 1, hk1 => by
      dsimp only [findFirstAttaining]
      by_cases hp : valAtMost G (findFirstAttaining G target x k) x = target
      · rw [if_pos hp]
        have hle_k : valAtMost G k x ≤ target :=
          le_trans (valAtMost_anti_k G (findFirstAttaining_le G target x k) x) (le_of_eq hp)
        have hge_k : target ≤ valAtMost G k x :=
          hk1 ▸ valAtMost_anti_k G (Nat.le_succ k) x
        exact findFirstAttaining_spec G target x k (le_antisymm hle_k hge_k)
      · rw [if_neg hp]
        refine ⟨hk1, fun j hj heqj => ?_⟩
        have hjk : j ≤ k := Nat.lt_succ_iff.mp hj
        have hkeq : valAtMost G k x = target :=
          le_antisymm (le_trans (valAtMost_anti_k G hjk x) (le_of_eq heqj))
            (hk1 ▸ valAtMost_anti_k G (Nat.le_succ k) x)
        exact hp (findFirstAttaining_spec G target x k hkeq).1

def optRank {X : Type u} {Act : Type v}
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    (states : List X) (x : X) : ℕ :=
  findFirstAttaining G (minimaxVal G states x) x states.length

theorem optRank_attains {X : Type u} {Act : Type v}
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    (states : List X) (x : X) :
    valAtMost G (optRank G states x) x = minimaxVal G states x ∧
    ∀ j < optRank G states x, valAtMost G j x ≠ minimaxVal G states x :=
  findFirstAttaining_spec G (minimaxVal G states x) x states.length rfl

/-- Computable positional optimal Repairer strategy `optPosStrategy`:
    at any winning non-goal state `x`, picks an admissible action achieving `minimaxVal`
    at horizon `optRank - 1`, guaranteeing strict lexicographic descent of `(val, optRank)`. -/
def optPosStrategy {X : Type u} {Act : Type v}
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    (states : List X) (x : X) : Option Act :=
  if G.Prot x ∧ ¬ G.Goal x then
    match minimaxVal G states x with
    | none => none
    | some d =>
        match optRank G states x with
        | 0 => none
        | k + 1 =>
            G.menu.find? fun a =>
              decide (actionVal G (valAtMost G k) x a = (d : WithTop ℕ))
  else none

/-- Strict lexicographic progress of `optPosStrategy` on EVERY adversarial branch:
    proves impossibility of zero-cost cycles and guarantees optimal cost `≤ d`. -/
theorem optPosStrategy_spec {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    {x : X} {d : ℕ}
    (hprot : G.Prot x) (hng : ¬ G.Goal x) (hval : minimaxVal G states x = (d : WithTop ℕ)) :
    ∃ a : Act,
      optPosStrategy G states x = some a ∧
      AdmissibleAction G x a ∧
      ∀ p ∈ G.outcomes x a,
        ∃ dy : ℕ,
          minimaxVal G states p.1 = (dy : WithTop ℕ) ∧
          dy + p.2 ≤ d ∧
          Prod.Lex (· < ·) (· < ·) (dy, optRank G states p.1) (d, optRank G states x) := by
  have hrank := optRank_attains G states x
  have hrank_pos : 0 < optRank G states x := by
    by_contra h0
    have hr0 : optRank G states x = 0 := by omega
    have hv0 := hrank.1
    rw [hr0, hval] at hv0
    dsimp only [valAtMost] at hv0
    have hng' : ¬ (G.Prot x ∧ G.Goal x) := fun h => hng h.2
    simp only [hng', ↓reduceIte] at hv0
    exact WithTop.coe_ne_top (by first | exact hv0 | exact (hv0).symm)
  obtain ⟨k, hk⟩ : ∃ k, optRank G states x = k + 1 := ⟨optRank G states x - 1, by omega⟩
  have hk_att : valAtMost G (k + 1) x = (d : WithTop ℕ) := by rw [← hk, hrank.1, hval]
  have hk_ne : valAtMost G k x ≠ (d : WithTop ℕ) := by
    rw [← hval]; exact hrank.2 k (by omega)
  have hk_gt : (d : WithTop ℕ) < valAtMost G k x := by
    have hle : (d : WithTop ℕ) ≤ valAtMost G k x :=
      hval ▸ valAtMost_anti_k G (by
        have := findFirstAttaining_le G (minimaxVal G states x) x states.length
        unfold optRank at hk; omega) x
    exact lt_of_le_of_ne hle hk_ne.symm
  have hinf_eq : listInfTop (G.menu.map fun a => actionVal G (valAtMost G k) x a) = (d : WithTop ℕ) := by
    dsimp only [valAtMost] at hk_att
    rcases le_total (valAtMost G k x) (listInfTop (G.menu.map fun a => actionVal G (valAtMost G k) x a))
      with h1 | h2
    · rw [min_eq_left h1] at hk_att
      exact False.elim (hk_ne hk_att)
    · rwa [min_eq_right h2] at hk_att
  have hmenu_ne : G.menu ≠ [] := by
    intro hnil
    rw [hnil, List.map_nil, listInfTop] at hinf_eq
    exact WithTop.coe_ne_top (by first | exact hinf_eq | exact (hinf_eq).symm)
  obtain ⟨v, hv_mem, hveq⟩ := exists_mem_eq_listInfTop 
    (fun h => hmenu_ne (List.map_eq_nil_iff.mp h))
  rcases List.mem_map.mp hv_mem with ⟨a₀, ha₀_menu, rfl⟩
  have ha₀_eq : actionVal G (valAtMost G k) x a₀ = (d : WithTop ℕ) := hveq.trans hinf_eq
  cases hfind : G.menu.find? (fun a => decide (actionVal G (valAtMost G k) x a = (d : WithTop ℕ))) with
  | none =>
    exact False.elim (List.find?_eq_none.mp hfind a₀ ha₀_menu (decide_eq_true ha₀_eq))
  | some a =>
    have ha_menu : a ∈ G.menu := List.mem_of_find?_eq_some hfind
    have ha_eq : actionVal G (valAtMost G k) x a = (d : WithTop ℕ) :=
      of_decide_eq_true (List.find?_some
        (p := fun a => decide (actionVal G (valAtMost G k) x a = (d : WithTop ℕ))) hfind)
    have hopt : optPosStrategy G states x = some a := by
      unfold optPosStrategy
      rw [if_pos ⟨hprot, hng⟩, hval, hk]
      exact hfind
    have hadm_cond : G.Prot x ∧ G.outcomes x a ≠ [] ∧ ∀ p ∈ G.outcomes x a, G.Prot p.1 := by
      by_contra hnot
      dsimp only [actionVal] at ha_eq
      simp only [hnot, ↓reduceIte] at ha_eq
      exact WithTop.coe_ne_top (by first | exact ha_eq | exact (ha_eq).symm)
    have hadm : AdmissibleAction G x a := ⟨hadm_cond.1, ha_menu, hadm_cond.2.1, hadm_cond.2.2⟩
    refine ⟨a, hopt, hadm, fun p hp => ?_⟩
    dsimp only [actionVal] at ha_eq
    rw [if_pos hadm_cond] at ha_eq
    have hne_map : (G.outcomes x a).map (fun q => valAtMost G k q.1 + (q.2 : WithTop ℕ)) ≠ [] := by
      intro hnil; exact hadm_cond.2.1 (List.map_eq_nil_iff.mp hnil)
    have hp_le : valAtMost G k p.1 + (p.2 : WithTop ℕ) ≤ (d : WithTop ℕ) :=
      (listSupTop_le_iff_of_ne_nil hne_map).mp (le_of_eq ha_eq) _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    cases hvkp : valAtMost G k p.1 with
    | top =>
      rw [hvkp] at hp_le
      change (⊤ : WithTop ℕ) + (p.2 : WithTop ℕ) ≤ (d : WithTop ℕ) at hp_le
      rw [top_add, top_le_iff] at hp_le
      exact False.elim (WithTop.coe_ne_top hp_le)
    | coe dkp =>
      have h : ((dkp + p.2 : ℕ) : WithTop ℕ) ≤ (d : WithTop ℕ) := by
        rw [Nat.cast_add]; rw [hvkp] at hp_le; exact hp_le
      have hdkp_le : dkp + p.2 ≤ d := Nat.cast_le.mp h
      have hk_len : k ≤ states.length := by
        have := findFirstAttaining_le G (minimaxVal G states x) x states.length
        unfold optRank at hk; omega
      have hmin_le : minimaxVal G states p.1 ≤ (dkp : WithTop ℕ) :=
        le_trans (valAtMost_anti_k G hk_len p.1) (le_of_eq hvkp)
      cases hvmp : minimaxVal G states p.1 with
      | top =>
        rw [hvmp, top_le_iff] at hmin_le
        exact False.elim (WithTop.coe_ne_top hmin_le)
      | coe dy =>
        rw [hvmp] at hmin_le
        have hdy_le_dkp : dy ≤ dkp := WithTop.coe_le_coe.mp hmin_le
        refine ⟨dy, rfl, by omega, ?_⟩
        by_cases hdy_lt : dy < d
        · exact Prod.Lex.left _ _ hdy_lt
        · have hdy_eq : dy = d := by omega
          have hdkp_eq : dkp = dy := by omega
          have hval_k_eq : valAtMost G k p.1 = minimaxVal G states p.1 := by
            rw [hvkp, hvmp, hdkp_eq]
          have hrank_p_le : optRank G states p.1 ≤ k := by
            by_contra hgt
            have hk_lt : k < optRank G states p.1 := by omega
            exact (optRank_attains G states p.1).2 k hk_lt hval_k_eq
          rw [hdy_eq, hk]
          exact Prod.Lex.right _ (by omega)

/-- A positional strategy `σ : X → Option Act` guarantees protected reachability to `Goal`
    with worst-case cost `≤ B` from `x` (inductive characterization over ALL adversarial plays,
    forbidding infinite zero-cost loops). -/
inductive PosStrategyWins {X : Type u} {Act : Type v} (G : ProtectedGame X Act)
    (σ : X → Option Act) : ℕ → X → Prop where
  | goal {B : ℕ} {x : X} (hprot : G.Prot x) (hgoal : G.Goal x) : PosStrategyWins G σ B x
  | step {B : ℕ} {x : X} {a : Act} (hσ : σ x = some a) (hadm : AdmissibleAction G x a)
      (hcost : ∀ p ∈ G.outcomes x a, p.2 ≤ B)
      (hnext : ∀ p ∈ G.outcomes x a, PosStrategyWins G σ (B - p.2) p.1) :
      PosStrategyWins G σ B x

/-- The `step` rule with its two branch conditions stated together. -/
theorem PosStrategyWins.step' {X : Type u} {Act : Type v} {G : ProtectedGame X Act}
    {σ : X → Option Act} {B : ℕ} {x : X} {a : Act} (hσ : σ x = some a)
    (hadm : AdmissibleAction G x a)
    (h : ∀ p ∈ G.outcomes x a, p.2 ≤ B ∧ PosStrategyWins G σ (B - p.2) p.1) :
    PosStrategyWins G σ B x :=
  .step hσ hadm (fun p hp => (h p hp).1) (fun p hp => (h p hp).2)

theorem posStrategyWins_to_winTree_exists {X : Type u} {Act : Type v} [DecidableEq X]
    {G : ProtectedGame X Act} {σ : X → Option Act} {B : ℕ} {x : X}
    (h : PosStrategyWins G σ B x) :
    ∃ T : WinTree G x, T.worstCost ≤ B := by
  induction h with
  | goal hp hg => exact ⟨.goal hp hg, Nat.zero_le _⟩
  | @step B x a _ hadm hcost _ ih =>
    have hch : ∀ p ∈ G.outcomes x a, ∃ Tp : WinTree G p.1, p.2 + Tp.worstCost ≤ B := by
      intro p hp
      obtain ⟨Tp, hTp⟩ := ih p hp
      have hpB := hcost p hp
      exact ⟨Tp, by omega⟩
    obtain ⟨next, hnext⟩ := exists_dep_fun_on_list _ hch
    refine ⟨.step _ hadm next, ?_⟩
    simp only [WinTree.worstCost]
    rw [listMaxNat_le_iff]
    intro c hc
    rcases List.mem_map.mp hc with ⟨⟨p, hp⟩, _, rfl⟩
    exact hnext p hp

/-- Positional Optimality Theorem (immune to zero-cost cycles, 100% constructive):
    whenever `minimaxVal G states x = d`, the memoryless strategy `optPosStrategy G states`
    wins from `x` with worst-case cost `≤ d` against EVERY adversarial strategy. -/
theorem optPosStrategy_wins_optimal {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal] :
    ∀ {x : X} {d : ℕ}, minimaxVal G states x = (d : WithTop ℕ) →
      PosStrategyWins G (optPosStrategy G states) d x := by
  have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : (ℕ × ℕ) → (ℕ × ℕ) → Prop) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  have hmain : ∀ (pair : ℕ × ℕ) (x : X),
      minimaxVal G states x = (pair.1 : WithTop ℕ) →
      optRank G states x = pair.2 →
      PosStrategyWins G (optPosStrategy G states) pair.1 x := by
    refine fun pair => hwf.induction (C := fun pair => ∀ x : X,
      minimaxVal G states x = (pair.1 : WithTop ℕ) → optRank G states x = pair.2 →
      PosStrategyWins G (optPosStrategy G states) pair.1 x) pair ?_
    intro ⟨d, rk⟩ ih x hval hrk
    have hprot : G.Prot x := by
      by_contra hnp
      rw [minimaxVal_of_not_prot states hstates G hnp] at hval
      exact WithTop.coe_ne_top (by first | exact hval | exact (hval).symm)
    by_cases hgx : G.Goal x
    · exact .goal hprot hgx
    · obtain ⟨a, hσ, hadm, hnext⟩ := optPosStrategy_spec states hstates G hprot hgx hval
      refine PosStrategyWins.step' hσ hadm fun p hp => ?_
      obtain ⟨dy, hvdy, hsum, hlex⟩ := hnext p hp
      have hwin_dy : PosStrategyWins G (optPosStrategy G states) dy p.1 :=
        ih (dy, optRank G states p.1) (by rw [← (show optRank G states x = rk from hrk)]; exact hlex) p.1 hvdy rfl
      have hmono : ∀ {B₁ B₂ : ℕ} {y : X}, B₁ ≤ B₂ →
          PosStrategyWins G (optPosStrategy G states) B₁ y →
          PosStrategyWins G (optPosStrategy G states) B₂ y := by
        intro B₁ B₂ y hB hw
        induction hw generalizing B₂ with
        | goal hp hg => exact .goal hp hg
        | step hs ha hc _ ihw =>
          exact .step hs ha (fun q hq => le_trans (hc q hq) hB) fun q hq => ihw q hq (by omega)
      exact ⟨by omega, hmono (by omega) hwin_dy⟩
  intro x d hval
  exact hmain (d, optRank G states x) x hval rfl

/-- Computable positional optimal Adversarial counter-strategy:
    given state `x` and action `a`, selects an adversarial outcome `(y, c) ∈ outcomes x a`
    maximizing `minimaxVal y + c`. -/
def pickWorstOutcome {X : Type u} (val : X → WithTop ℕ) : List (X × ℕ) → Option (X × ℕ)
  | [] => none
  | p :: rest =>
      match pickWorstOutcome val rest with
      | none => some p
      | some best =>
          if val best.1 + (best.2 : WithTop ℕ) ≤ val p.1 + (p.2 : WithTop ℕ) then some p else some best

private theorem pickWorstOutcome_spec {X : Type u} (val : X → WithTop ℕ) :
    ∀ {L : List (X × ℕ)} (_hne : L ≠ []),
      ∃ p ∈ L, pickWorstOutcome val L = some p ∧
        val p.1 + (p.2 : WithTop ℕ) = listSupTop (L.map fun q => val q.1 + (q.2 : WithTop ℕ))
  | [], hne => False.elim (hne rfl)
  | [p], _ => by
      refine ⟨p, List.mem_singleton.mpr rfl, rfl, ?_⟩
      simp only [List.map_cons, List.map_nil, listSupTop]
      exact (max_eq_left (zero_le)).symm
  | p :: q :: rest, _ => by
      obtain ⟨b, hb_mem, hb_eq, hb_sup⟩ :=
        pickWorstOutcome_spec val (L := q :: rest) (List.cons_ne_nil q rest)
      have hstep : pickWorstOutcome val (p :: q :: rest) =
          if val b.1 + (b.2 : WithTop ℕ) ≤ val p.1 + (p.2 : WithTop ℕ) then some p else some b := by
        rw [pickWorstOutcome, hb_eq]
      have hsup : listSupTop ((p :: q :: rest).map fun q => val q.1 + (q.2 : WithTop ℕ)) =
          max (val p.1 + (p.2 : WithTop ℕ)) (val b.1 + (b.2 : WithTop ℕ)) := by
        rw [hb_sup]; rfl
      rw [hstep, hsup]
      by_cases hle : val b.1 + (b.2 : WithTop ℕ) ≤ val p.1 + (p.2 : WithTop ℕ)
      · simp only [hle, ↓reduceIte]
        exact ⟨p, List.mem_cons_self, rfl, (max_eq_left hle).symm⟩
      · simp only [hle, ↓reduceIte]
        have hlt : val p.1 + (p.2 : WithTop ℕ) ≤ val b.1 + (b.2 : WithTop ℕ) :=
          le_of_lt (lt_of_not_ge hle)
        exact ⟨b, List.mem_cons_of_mem p hb_mem, rfl, (max_eq_right hlt).symm⟩

def optAdvStrategy {X : Type u} {Act : Type v}
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    (states : List X) (x : X) (a : Act) : Option (X × ℕ) :=
  pickWorstOutcome (minimaxVal G states) (G.outcomes x a)

theorem optAdvStrategy_spec {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    {x : X} {a : Act} (hadm : AdmissibleAction G x a) :
    ∃ p ∈ G.outcomes x a,
      optAdvStrategy G states x a = some p ∧
      minimaxVal G states x ≤ minimaxVal G states p.1 + (p.2 : WithTop ℕ) := by
  obtain ⟨p, hp, hpick, hsup⟩ := pickWorstOutcome_spec (minimaxVal G states) hadm.2.2.1
  have hle := minimaxVal_le_actionVal states hstates G x hadm.2.1
  have hcond : G.Prot x ∧ G.outcomes x a ≠ [] ∧ ∀ q ∈ G.outcomes x a, G.Prot q.1 :=
    ⟨hadm.1, hadm.2.2.1, hadm.2.2.2⟩
  dsimp only [actionVal] at hle
  rw [if_pos hcond] at hle
  rw [← hsup] at hle
  exact ⟨p, hp, hpick, hle⟩

/-- A finished play against `optAdvStrategy`: any admissible actions by the Repairer, the
    stated adversary's reply after each, and an end in `Goal`. The index is the total cost. -/
inductive AdvPlay {X : Type u} {Act : Type v} (G : ProtectedGame X Act)
    [DecidablePred G.Prot] [DecidablePred G.Goal] (states : List X) : X → ℕ → Prop
  | done {x : X} (hp : G.Prot x) (hg : G.Goal x) : AdvPlay G states x 0
  | step {x y : X} {a : Act} {c k : ℕ} (hadm : AdmissibleAction G x a)
      (hreply : optAdvStrategy G states x a = some (y, c)) (rest : AdvPlay G states y k) :
      AdvPlay G states x (c + k)

/-- The adversary's side of the value: whatever the Repairer does, a play against
    `optAdvStrategy` that reaches `Goal` costs at least `minimaxVal`. With
    `optPosStrategy_wins_optimal` both sides have a positional strategy for the same number. -/
theorem optAdvStrategy_forces_value {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    {x : X} {k : ℕ} (play : AdvPlay G states x k) :
    minimaxVal G states x ≤ (k : WithTop ℕ) := by
  induction play with
  | done hp hg => exact le_of_eq (minimaxVal_of_goal states hstates G hp hg)
  | @step x y a c k hadm hreply _ ih =>
    obtain ⟨p, _, hpick, hle⟩ := optAdvStrategy_spec states hstates G hadm
    rw [hreply] at hpick
    obtain rfl : (y, c) = p := Option.some.inj hpick
    calc minimaxVal G states x ≤ minimaxVal G states y + (c : WithTop ℕ) := hle
      _ ≤ (k : WithTop ℕ) + (c : WithTop ℕ) := add_le_add_left ih _
      _ = ((c + k : ℕ) : WithTop ℕ) := by rw [Nat.cast_add, add_comm]

/-- Unreachability trapping property of `optAdvStrategy`: from any unreachable state
    (`minimaxVal = ⊤`), every admissible Repairer action is answered by `optAdvStrategy`
    with an outcome that ALSO has `minimaxVal = ⊤` (hence never enters `Goal`). -/
theorem optAdvStrategy_traps_unreachable {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    {x : X} {a : Act} (htop : minimaxVal G states x = ⊤) (hadm : AdmissibleAction G x a) :
    ∃ p ∈ G.outcomes x a,
      optAdvStrategy G states x a = some p ∧ minimaxVal G states p.1 = ⊤ := by
  obtain ⟨p, hp, hpick, hle⟩ := optAdvStrategy_spec states hstates G hadm
  rw [htop, top_le_iff] at hle
  cases hv : minimaxVal G states p.1 with
  | top => exact ⟨p, hp, hpick, hv⟩
  | coe d =>
    rw [hv] at hle
    exact False.elim (WithTop.coe_ne_top (show ((d + p.2 : ℕ) : WithTop ℕ) = ⊤ by
      rw [Nat.cast_add]; exact hle))

/-- Matching Certificates Theorem: a positional Repairer strategy winning within budget `d`
    AND a lower-bound certificate `φ` with `φ x₀ = d` jointly certify exact minimax
    optimality (`minimaxVal = d`, optimal strategy, optimal lower bound). -/
theorem matching_certificates_certify_minimax {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    {x₀ : X} {d : ℕ} (σ : X → Option Act) (φ : X → ℕ)
    (hwin : PosStrategyWins G σ d x₀)
    (hφ : LowerCertNat G φ) (hmatch : φ x₀ = d) :
    minimaxVal G states x₀ = (d : WithTop ℕ) ∧
    (∀ T : WinTree G x₀, d ≤ T.worstCost) ∧
    (∀ ψ : X → ℕ, LowerCertNat G ψ → ψ x₀ ≤ d) := by
  obtain ⟨T₀, hT₀⟩ := posStrategyWins_to_winTree_exists hwin
  have hlower : ∀ T : WinTree G x₀, d ≤ T.worstCost := fun T => hmatch ▸ lowerCertNat_le_winTree hφ T
  have hupper : ∀ ψ : X → ℕ, LowerCertNat G ψ → ψ x₀ ≤ d := fun ψ hψ =>
    le_trans (lowerCertNat_le_winTree hψ T₀) hT₀
  have hval : minimaxVal G states x₀ = (d : WithTop ℕ) := by
    apply le_antisymm
    · exact le_trans (minimaxVal_le_winTree states hstates G T₀) (WithTop.coe_le_coe.mpr hT₀)
    · cases h : minimaxVal G states x₀ with
      | top => exact le_top
      | coe m =>
        obtain ⟨Tm, hTm⟩ := (minimaxVal_le_coe_iff states hstates G x₀ m).mp (le_of_eq h)
        exact WithTop.coe_le_coe.mpr (le_trans (hlower Tm) hTm)
  exact ⟨hval, hlower, hupper⟩

/-- Main Minimax Reachability-Cost Duality Theorem (combining positional Repairer optimality,
    lower-bound certificate supremum, and adversarial counter-strategy):
    for every reachable state `x₀` (`minimaxVal = d`), `d` is simultaneously:
    1. attained by the memoryless optimal strategy `optPosStrategy`,
    2. the minimum worst-case cost over all history-dependent strategy trees,
    3. the greatest value of `φ x₀` over all `ℕ`-valued lower-bound certificates `LowerCertNat`. -/
theorem minimax_reachability_duality {X : Type u} {Act : Type v} [DecidableEq X]
    (states : List X) (hstates : ∀ x, x ∈ states)
    (G : ProtectedGame X Act) [DecidablePred G.Prot] [DecidablePred G.Goal]
    {x₀ : X} {d : ℕ} (hval : minimaxVal G states x₀ = (d : WithTop ℕ)) :
    PosStrategyWins G (optPosStrategy G states) d x₀ ∧
    IsLeast {c : ℕ | ∃ T : WinTree G x₀, T.worstCost = c} d ∧
    IsGreatest {c : ℕ | ∃ φ : X → ℕ, LowerCertNat G φ ∧ φ x₀ = c} d := by
  have hwin := optPosStrategy_wins_optimal states hstates G hval
  have hcap : LowerCertNat G (cappedVal G states d) := cappedVal_isLowerCertNat states hstates G d
  have hcap_x0 : cappedVal G states d x₀ = d := by
    unfold cappedVal; rw [hval]; simp
  obtain ⟨_, hlower, hupper⟩ :=
    matching_certificates_certify_minimax states hstates G (optPosStrategy G states)
      (cappedVal G states d) hwin hcap hcap_x0
  obtain ⟨T_opt, hT_opt⟩ := posStrategyWins_to_winTree_exists hwin
  have hT_eq : T_opt.worstCost = d := le_antisymm hT_opt (hlower T_opt)
  refine ⟨hwin, ⟨⟨T_opt, hT_eq⟩, ?_⟩, ⟨⟨cappedVal G states d, hcap, hcap_x0⟩, ?_⟩⟩
  · rintro c ⟨T, rfl⟩; exact hlower T
  · rintro c ⟨ψ, hψ, rfl⟩; exact hupper ψ hψ

/-! ## Section 6: Explicit countermodels (zero-cost cycles, unreachable targets, adversarial branching, protection) -/

/- Countermodel 1 (Zero-cost cycle alongside zero-cost winning move):
    State `false` has action `false` (zero-cost self-loop `false → false`) and
    action `true` (zero-cost move `false → true = Goal`).
    A naive Bellman-equality strategy choosing the zero-cost self-loop NEVER wins,
    whereas our lexicographic `(val, rank)` strategy `optPosStrategy` picks `true`
    and wins with cost `0`. -/
namespace CountermodelZeroCostCycle

def G : ProtectedGame Bool Bool where
  menu := [false, true]
  Prot := fun _ => True
  Goal := fun x => x = true
  outcomes := fun x a =>
    match x, a with
    | false, false => [(false, 0)]   -- zero-cost self-loop
    | false, true  => [(true, 0)]    -- zero-cost win
    | true,  _     => [(true, 0)]

instance : DecidablePred G.Prot := fun _ => isTrue trivial
instance : DecidablePred G.Goal := fun x => inferInstanceAs (Decidable (x = true))

def naiveLoopStrategy : Bool → Option Bool := fun _ => some false

theorem naive_loop_satisfies_bellman_eq :
    minimaxVal G [false, true] false = (0 : ℕ) ∧
    actionVal G (minimaxVal G [false, true]) false false = (0 : ℕ) := by
  decide

/-- The naive Bellman-equality strategy `naiveLoopStrategy` CANNOT win from `false`
    at ANY budget `B : ℕ` (trapped in the zero-cost cycle forever!). -/
theorem naive_loop_never_wins (B : ℕ) : ¬ PosStrategyWins G naiveLoopStrategy B false := by
  intro h
  have hgen : ∀ (n : ℕ) (x : Bool), PosStrategyWins G naiveLoopStrategy n x → x = false → False := by
    intro n x hw
    induction hw with
    | goal _ hg => intro hx; rw [hx] at hg; exact (by first | cases hg | exact absurd hg (by simp))
    | step hσ _ _ _ ih =>
      intro hx
      subst hx
      have ha : _ = false := Option.some.inj hσ.symm
      subst ha
      exact ih (false, 0) List.mem_cons_self rfl
  exact hgen B false h rfl

/-- `optPosStrategy` avoids the zero-cost cycle and wins with exact cost `0`. -/
theorem optPosStrategy_avoids_cycle_and_wins :
    optPosStrategy G [false, true] false = some true ∧
    PosStrategyWins G (optPosStrategy G [false, true]) 0 false := by
  refine ⟨by decide, ?_⟩
  exact optPosStrategy_wins_optimal [false, true] (fun b => by cases b <;> simp) G
    (show minimaxVal G [false, true] false = (0 : ℕ) by decide)

end CountermodelZeroCostCycle

/- Countermodel 2 (Unreachable target via zero-cost cycle):
    `0 ↔ 1` with cost `0`, `Goal = {2}` unreachable.
    `minimaxVal 0 = ⊤`, no winning strategy exists, `LowerCertNat` values are unbounded
    above, and `optAdvStrategy` traps Repairer inside `{0, 1}`. -/
namespace CountermodelZeroCostUnreachable

def s0 : Fin 3 := ⟨0, by decide⟩
def s1 : Fin 3 := ⟨1, by decide⟩
def s2 : Fin 3 := ⟨2, by decide⟩

def G : ProtectedGame (Fin 3) Unit where
  menu := [()]
  Prot := fun _ => True
  Goal := fun x => x = s2
  outcomes := fun x _ =>
    match x.val with
    | 0 => [(s1, 0)]
    | 1 => [(s0, 0)]
    | _ => [(s2, 0)]

instance : DecidablePred G.Prot := fun _ => isTrue trivial
instance : DecidablePred G.Goal := fun x => inferInstanceAs (Decidable (x = s2))

private theorem fin3_mem (x : Fin 3) : x ∈ [s0, s1, s2] := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact List.mem_cons_self
  | 1, _ => exact List.mem_cons_of_mem _ List.mem_cons_self
  | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | n + 3, hn => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 n) hn)

theorem s0_unreachable_and_unbounded :
    minimaxVal G [s0, s1, s2] s0 = ⊤ ∧
    ¬ Nonempty (WinTree G s0) ∧
    ∀ B : ℕ, ∃ φ : Fin 3 → ℕ, LowerCertNat G φ ∧ B < φ s0 := by
  have htop : minimaxVal G [s0, s1, s2] s0 = ⊤ := by decide
  have hu := unreachable_iff_unbounded_lowerCert [s0, s1, s2] fin3_mem G s0
  exact ⟨htop, hu.1.mp htop, hu.2.mp htop⟩

end CountermodelZeroCostUnreachable

/- Countermodel 3 (Adversarial branching strictly exceeds optimistic shortest path):
    From `s0`:
    - `false` (risky): branches to `s3` (Goal, cost 1) OR `s1` (penalty, cost 10, then `s1 → s3` cost 0; worst = 10);
    - `true` (safe): branches to `s1` (cost 3, then `s1 → s3` cost 1) OR `s2` (cost 2, then `s2 → s3` cost 2; worst = 4).
    Wait: use distinct penalty node `s1` (cost 10 to `s3` at cost 0 -> wait, make `s1 → s3` cost 1,
    `risky` branches to `(s3, 1)` or `(s1, 9)` (worst = 10), `safe` branches to `(s1, 3)` or `(s2, 2)` with `s2 → s3` cost 2 (worst = 4)!).
    Optimistic cost is `1`, while exact minimax value is `4`, certified by matching
    positional strategy `safe` and `LowerCertNat` potential `φ = (4, 1, 2, 0)`. -/
namespace CountermodelAdversarialBranching

def s0 : Fin 4 := ⟨0, by decide⟩
def s1 : Fin 4 := ⟨1, by decide⟩
def s2 : Fin 4 := ⟨2, by decide⟩
def s3 : Fin 4 := ⟨3, by decide⟩

def G : ProtectedGame (Fin 4) Bool where
  menu := [false, true]
  Prot := fun _ => True
  Goal := fun x => x = s3
  outcomes := fun x a =>
    match x.val, a with
    | 0, false => [(s3, 1), (s1, 9)]   -- risky: optimistic 1, adversarial 9 + 1 = 10
    | 0, true  => [(s1, 3), (s2, 2)]   -- safe: max(3 + 1, 2 + 2) = 4
    | 1, _     => [(s3, 1)]
    | 2, _     => [(s3, 2)]
    | _, _     => [(s3, 0)]

instance : DecidablePred G.Prot := fun _ => isTrue trivial
instance : DecidablePred G.Goal := fun x => inferInstanceAs (Decidable (x = s3))

private theorem fin4_mem (x : Fin 4) : x ∈ [s0, s1, s2, s3] := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact List.mem_cons_self
  | 1, _ => exact List.mem_cons_of_mem _ List.mem_cons_self
  | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | 3, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | n + 4, hn => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 n) hn)

def safeStrat : Fin 4 → Option Bool := fun _ => some true

def exactCert : Fin 4 → ℕ := fun x =>
  match x.val with | 0 => 4 | 1 => 1 | 2 => 2 | _ => 0

theorem safeStrat_wins_four : PosStrategyWins G safeStrat 4 s0 := by
  refine PosStrategyWins.step' rfl ⟨trivial, by decide, by decide, fun _ _ => trivial⟩ ?_
  intro p hp
  have hp' : p = (s1, 3) ∨ p = (s2, 2) := by
    rcases List.mem_cons.mp hp with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)
  rcases hp' with rfl | rfl
  · refine ⟨by decide, PosStrategyWins.step' rfl ⟨trivial, by decide, by decide, fun _ _ => trivial⟩ ?_⟩
    intro q hq
    obtain rfl : q = (s3, 1) := List.mem_singleton.mp hq
    exact ⟨by decide, .goal trivial rfl⟩
  · refine ⟨by decide, PosStrategyWins.step' rfl ⟨trivial, by decide, by decide, fun _ _ => trivial⟩ ?_⟩
    intro q hq
    obtain rfl : q = (s3, 2) := List.mem_singleton.mp hq
    exact ⟨by decide, .goal trivial rfl⟩

theorem exactCert_valid : LowerCertNat G exactCert := by
  refine ⟨fun x _ hg => by rw [hg]; rfl, fun x a _ hng => ?_⟩
  have h : ∀ (x : Fin 4) (a : Bool), x ≠ s3 →
      ∃ p ∈ G.outcomes x a, exactCert x ≤ exactCert p.1 + p.2 := by decide
  exact h x a hng

/-- Exact minimax value is `4` (strictly exceeding the optimistic branch cost `1`),
    certified by matching strategy `safeStrat` and lower-bound certificate `exactCert`. -/
theorem exact_minimax_four :
    minimaxVal G [s0, s1, s2, s3] s0 = (4 : ℕ) ∧
    (∀ T : WinTree G s0, 4 ≤ T.worstCost) ∧
    (∀ ψ : Fin 4 → ℕ, LowerCertNat G ψ → ψ s0 ≤ 4) :=
  matching_certificates_certify_minimax [s0, s1, s2, s3] fin4_mem G safeStrat exactCert
    safeStrat_wins_four exactCert_valid rfl

end CountermodelAdversarialBranching

/- Countermodel 4 (Adversarial branching violates protection on one branch):
    Action `false` has a zero-cost winning branch `(s2, 0)` AND a zero-cost unprotected
    branch `(s1, 0)` (`¬ Prot s1`); action `true` goes safely to `(s2, 5)`.
    Because ONE adversarial branch of `false` leaves `Prot`, `false` is inadmissible,
    forcing exact protected minimax cost `5` (and `⊤` if `true` is removed). -/
namespace CountermodelProtectedBranching

def s0 : Fin 3 := ⟨0, by decide⟩
def s1 : Fin 3 := ⟨1, by decide⟩
def s2 : Fin 3 := ⟨2, by decide⟩

def G : ProtectedGame (Fin 3) Bool where
  menu := [false, true]
  Prot := fun x => x ≠ s1
  Goal := fun x => x = s2
  outcomes := fun x a =>
    match x.val, a with
    | 0, false => [(s2, 0), (s1, 0)]
    | 0, true  => [(s2, 5)]
    | _, _     => [(s2, 0)]

instance : DecidablePred G.Prot := fun x => inferInstanceAs (Decidable (x ≠ s1))
instance : DecidablePred G.Goal := fun x => inferInstanceAs (Decidable (x = s2))

theorem shortcut_inadmissible : ¬ AdmissibleAction G s0 false := by
  rintro ⟨_, _, _, hall⟩
  exact hall (s1, 0) (by decide) rfl

theorem protected_minimax_is_five :
    minimaxVal G [s0, s1, s2] s0 = (5 : ℕ) := by
  decide

end CountermodelProtectedBranching

end QuantitativeAdversarialRepair

#print axioms QuantitativeAdversarialRepair.exists_shallow_winTree
#print axioms QuantitativeAdversarialRepair.valAtMost_le_coe_iff
#print axioms QuantitativeAdversarialRepair.minimaxVal_le_coe_iff
#print axioms QuantitativeAdversarialRepair.valAtMost_stabilizes
#print axioms QuantitativeAdversarialRepair.lowerCertTop_le_winTree
#print axioms QuantitativeAdversarialRepair.lowerCertNat_le_winTree
#print axioms QuantitativeAdversarialRepair.minimaxVal_isLowerCertTop
#print axioms QuantitativeAdversarialRepair.cappedVal_isLowerCertNat
#print axioms QuantitativeAdversarialRepair.budget_obstruction_iff_lowerCertNat
#print axioms QuantitativeAdversarialRepair.unreachable_iff_unbounded_lowerCert
#print axioms QuantitativeAdversarialRepair.optPosStrategy_spec
#print axioms QuantitativeAdversarialRepair.optPosStrategy_wins_optimal
#print axioms QuantitativeAdversarialRepair.optAdvStrategy_spec
#print axioms QuantitativeAdversarialRepair.optAdvStrategy_forces_value
#print axioms QuantitativeAdversarialRepair.optAdvStrategy_traps_unreachable
#print axioms QuantitativeAdversarialRepair.matching_certificates_certify_minimax
#print axioms QuantitativeAdversarialRepair.minimax_reachability_duality
#print axioms QuantitativeAdversarialRepair.CountermodelZeroCostCycle.naive_loop_never_wins
#print axioms QuantitativeAdversarialRepair.CountermodelZeroCostCycle.optPosStrategy_avoids_cycle_and_wins
#print axioms QuantitativeAdversarialRepair.CountermodelZeroCostUnreachable.s0_unreachable_and_unbounded
#print axioms QuantitativeAdversarialRepair.CountermodelAdversarialBranching.exact_minimax_four
#print axioms QuantitativeAdversarialRepair.CountermodelProtectedBranching.shortcut_inadmissible
#print axioms QuantitativeAdversarialRepair.CountermodelProtectedBranching.protected_minimax_is_five
