/-!
# Aleph.Discovery.ObservationalAdequacy

AuthorityEffect: None.

Finite deterministic observational adequacy and refinement stabilization.
Matches the `O` and `Factors` definitions of `Aleph.Obstruction` (`0.0.0.0.3.Obstruction.lean`),
specialized to the transition-consistency demand `N = pi ∘ T`.

Terms: carrier `X`, report type `R`, report `pi : X → R`, and transition `T : X → X` are supplied.
No stochastic, quantum, or continuum claims are made here.
-/

namespace Aleph.Discovery.ObservationalAdequacy

/-- Witnessed functional obstruction: equal report and unequal demand. -/
def O {X R Q : Type} (pi : X → R) (need : X → Q) (a b : X) : Prop :=
  pi a = pi b ∧ need a ≠ need b

/-- Factorization: some decoder recovers `need` from `pi` at every element. -/
def Factors {X R Q : Type} (pi : X → R) (need : X → Q) : Prop :=
  ∃ d : R → Q, ∀ x, d (pi x) = need x

/-- Induced transition on reports: `pi ∘ T = Tbar ∘ pi`. -/
def InducedTransition {X R : Type} (pi : X → R) (T : X → X) : Prop :=
  ∃ Tbar : R → R, ∀ x, Tbar (pi x) = pi (T x)

/-- `T`-adequacy (behavioral congruence of `ker(pi)` under `T`). -/
def TAdequate {X R : Type} (pi : X → R) (T : X → X) : Prop :=
  ∀ a b, pi a = pi b → pi (T a) = pi (T b)

theorem induced_iff_factors {X R : Type} (pi : X → R) (T : X → X) :
    InducedTransition pi T ↔ Factors pi (fun x => pi (T x)) :=
  Iff.rfl

theorem obstruction_blocks_induced {X R : Type} (pi : X → R) (T : X → X) {a b : X}
    (h : O pi (fun x => pi (T x)) a b) : ¬ InducedTransition pi T := by
  rintro ⟨Tbar, hT⟩
  apply h.2
  dsimp only
  rw [← hT a, ← hT b, h.1]

theorem induced_implies_adequate {X R : Type} (pi : X → R) (T : X → X)
    (h : InducedTransition pi T) : TAdequate pi T := by
  rcases h with ⟨Tbar, hT⟩
  intro a b hab
  rw [← hT a, ← hT b, hab]

theorem adequate_no_obstruction {X R : Type} (pi : X → R) (T : X → X) :
    TAdequate pi T ↔ ∀ a b, ¬ O pi (fun x => pi (T x)) a b := by
  constructor
  · intro had a b ⟨hab, hne⟩
    exact hne (had a b hab)
  · intro hno a b hab
    exact Classical.byContradiction fun hne => hno a b ⟨hab, hne⟩

/-- Constructive equivalence when `R` has decidable equality (no `Classical` needed). -/
theorem adequate_no_obstruction_decidable {X R : Type} [DecidableEq R]
    (pi : X → R) (T : X → X) :
    TAdequate pi T ↔ ∀ a b, ¬ O pi (fun x => pi (T x)) a b := by
  constructor
  · intro had a b ⟨hab, hne⟩
    exact hne (had a b hab)
  · intro hno a b hab
    by_cases h : pi (T a) = pi (T b)
    · exact h
    · exact False.elim (hno a b ⟨hab, h⟩)

/-- Any two induced transitions agree on the image of `pi`. -/
theorem induced_unique_on_image {X R : Type} (pi : X → R) (T : X → X)
    {Tbar1 Tbar2 : R → R}
    (h1 : ∀ x, Tbar1 (pi x) = pi (T x))
    (h2 : ∀ x, Tbar2 (pi x) = pi (T x)) :
    ∀ x, Tbar1 (pi x) = Tbar2 (pi x) := by
  intro x
  rw [h1 x, h2 x]

/-- `n`-fold iteration of `T`. -/
def iter {X : Type} (T : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => iter T n (T x)

/-- Depth-`n` observational refinement: `pi_n(x) = [pi(x), pi(Tx), ..., pi(T^n x)]`. -/
def piN {X R : Type} (pi : X → R) (T : X → X) : Nat → X → List R
  | 0, x => [pi x]
  | n + 1, x => pi x :: piN pi T n (T x)

theorem piN_succ_iff {X R : Type} (pi : X → R) (T : X → X) (n : Nat) (a b : X) :
    piN pi T (n + 1) a = piN pi T (n + 1) b ↔
      pi a = pi b ∧ piN pi T n (T a) = piN pi T n (T b) := by
  simp [piN]

theorem piN_refines_base {X R : Type} (pi : X → R) (T : X → X) :
    ∀ (n : Nat) (a b : X), piN pi T n a = piN pi T n b → pi a = pi b
  | 0, a, b, h => by
    simpa [piN] using h
  | n + 1, a, b, h => by
    exact ((piN_succ_iff pi T n a b).mp h).1

theorem piN_monotone {X R : Type} (pi : X → R) (T : X → X) :
    ∀ (n : Nat) (a b : X), piN pi T (n + 1) a = piN pi T (n + 1) b →
      piN pi T n a = piN pi T n b
  | 0, a, b, h => by
    have hp := ((piN_succ_iff pi T 0 a b).mp h).1
    simp [piN, hp]
  | n + 1, a, b, h => by
    have ⟨hp, htail⟩ := (piN_succ_iff pi T (n + 1) a b).mp h
    exact (piN_succ_iff pi T n a b).mpr ⟨hp, piN_monotone pi T n (T a) (T b) htail⟩

theorem piN_eq_iff_iter {X R : Type} (pi : X → R) (T : X → X) :
    ∀ (n : Nat) (a b : X), piN pi T n a = piN pi T n b ↔
      ∀ k, k ≤ n → pi (iter T k a) = pi (iter T k b)
  | 0, a, b => by
    constructor
    · intro h k hk
      cases Nat.le_zero.mp hk
      simpa [piN, iter] using h
    · intro h
      have h0 := h 0 (Nat.le_refl 0)
      simpa [piN, iter] using h0
  | n + 1, a, b => by
    constructor
    · intro h k hk
      have ⟨hp, htail⟩ := (piN_succ_iff pi T n a b).mp h
      cases k with
      | zero => exact hp
      | succ k' =>
        have hk' : k' ≤ n := Nat.le_of_succ_le_succ hk
        exact (piN_eq_iff_iter pi T n (T a) (T b)).mp htail k' hk'
    · intro h
      apply (piN_succ_iff pi T n a b).mpr
      constructor
      · exact h 0 (Nat.zero_le _)
      · apply (piN_eq_iff_iter pi T n (T a) (T b)).mpr
        intro k hk
        exact h (k + 1) (Nat.succ_le_succ hk)

/-- Coarsest adequate refinement theorem: any `T`-adequate refinement `rho` of `pi`
refines every depth-`n` observational refinement `piN pi T n`. -/
theorem coarsest_adequate_refinement {X R S : Type}
    (pi : X → R) (T : X → X) (rho : X → S)
    (href : ∀ a b, rho a = rho b → pi a = pi b)
    (hadeq : TAdequate rho T) :
    ∀ (n : Nat) (a b : X), rho a = rho b → piN pi T n a = piN pi T n b
  | 0, a, b, h => by
    simp [piN, href a b h]
  | n + 1, a, b, h => by
    apply (piN_succ_iff pi T n a b).mpr
    exact ⟨href a b h, coarsest_adequate_refinement pi T rho href hadeq n (T a) (T b) (hadeq a b h)⟩

/-- One-step kernel stabilization implies `T`-adequacy of `piN pi T n`. -/
theorem stabilization_implies_adequate {X R : Type} (pi : X → R) (T : X → X) (n : Nat)
    (hstab : ∀ a b, piN pi T n a = piN pi T n b → piN pi T (n + 1) a = piN pi T (n + 1) b) :
    TAdequate (piN pi T n) T := by
  intro a b hab
  exact ((piN_succ_iff pi T n a b).mp (hstab a b hab)).2

/-- Once `ker(piN n) ⊆ ker(piN (n + 1))`, `piN n` stabilizes for all `n + k`. -/
theorem stabilization_all_steps {X R : Type} (pi : X → R) (T : X → X) (n : Nat)
    (hstab : ∀ a b, piN pi T n a = piN pi T n b → piN pi T (n + 1) a = piN pi T (n + 1) b) :
    ∀ (k : Nat) (a b : X), piN pi T n a = piN pi T n b →
      piN pi T (n + k) a = piN pi T (n + k) b
  | 0, a, b, hab => hab
  | k + 1, a, b, hab => by
    have had : TAdequate (piN pi T n) T := stabilization_implies_adequate pi T n hstab
    have ih := stabilization_all_steps pi T n hstab k (T a) (T b) (had a b hab)
    have h0 := piN_refines_base pi T n a b hab
    change piN pi T ((n + k) + 1) a = piN pi T ((n + k) + 1) b
    exact (piN_succ_iff pi T (n + k) a b).mpr ⟨h0, ih⟩

-- Concrete 3-state finite witness where `pi_0` has an `O` obstruction, `pi_1` stabilizes
-- and becomes `T`-adequate with an explicit induced transition `Tbar`.
section ConcreteWitness

private def exPi : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true

private def exT : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩

theorem ex_depth0_obstruction :
    O exPi (fun x => exPi (exT x)) ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  ⟨by decide, by decide⟩

theorem ex_depth0_not_induced :
    ¬ InducedTransition exPi exT :=
  obstruction_blocks_induced exPi exT ex_depth0_obstruction

theorem ex_depth1_stabilizes :
    ∀ a b : Fin 3, piN exPi exT 1 a = piN exPi exT 1 b →
      piN exPi exT 2 a = piN exPi exT 2 b := by
  decide

theorem ex_depth1_adequate : TAdequate (piN exPi exT 1) exT :=
  stabilization_implies_adequate exPi exT 1 ex_depth1_stabilizes

end ConcreteWitness

/-! ### Constructive Finite-Carrier Stabilization Bound (`Fin m`) -/

section FiniteStabilization

/-- Deduplicate a list keeping the last occurrence of each element (constructive). -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => if a ∈ t then dedupList t else a :: dedupList t

theorem mem_dedupList {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, a ∈ dedupList l ↔ a ∈ l
  | [] => Iff.rfl
  | b :: t => by
    by_cases hb : b ∈ t
    · simp only [dedupList, if_pos hb, mem_dedupList, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ hb) id⟩
    · simp [dedupList, hb, mem_dedupList a t]

theorem dedupList_length_le {α : Type} [DecidableEq α] :
    ∀ l : List α, (dedupList l).length ≤ l.length
  | [] => Nat.le_refl 0
  | b :: t => by
    by_cases hb : b ∈ t
    · simp only [dedupList, if_pos hb, List.length_cons]
      exact Nat.le_trans (dedupList_length_le t) (Nat.le_succ _)
    · simp only [dedupList, if_neg hb, List.length_cons]
      exact Nat.succ_le_succ (dedupList_length_le t)

theorem dedupList_nodup {α : Type} [DecidableEq α] :
    ∀ l : List α, (dedupList l).Pairwise (· ≠ ·)
  | [] => .nil
  | b :: t => by
    by_cases hb : b ∈ t
    · simp only [dedupList, if_pos hb]
      exact dedupList_nodup t
    · simp only [dedupList, if_neg hb]
      refine List.pairwise_cons.mpr ⟨?_, dedupList_nodup t⟩
      intro x hx eq
      subst eq
      exact hb ((mem_dedupList b t).mp hx)

private def removeOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | a :: t => if a = x then t else a :: removeOne x t

private theorem nodup_removeOne_mem {α : Type} [DecidableEq α] {x : α} {l : List α}
    (hn : l.Pairwise (· ≠ ·)) (hx : x ∈ l) :
    (removeOne x l).length + 1 = l.length ∧ (removeOne x l).Pairwise (· ≠ ·) ∧
      ∀ y, y ∈ removeOne x l ↔ (y ∈ l ∧ y ≠ x) := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hn
    by_cases hax : a = x
    · subst hax
      simp only [removeOne, List.length_cons]
      refine ⟨rfl, ht, fun y => ?_⟩
      constructor
      · intro hy
        exact ⟨List.mem_cons_of_mem a hy, fun e => ha y hy e.symm⟩
      · rintro ⟨hy, hne⟩
        exact (List.mem_cons.mp hy).resolve_left hne
    · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      obtain ⟨hlen, hnodup, hmem⟩ := ih ht hxt
      simp only [removeOne, if_neg hax, List.length_cons]
      refine ⟨congrArg Nat.succ hlen, List.pairwise_cons.mpr ⟨?_, hnodup⟩, fun y => ?_⟩
      · intro y hy
        exact ha y ((hmem y).mp hy).1
      · simp only [List.mem_cons, hmem]
        constructor
        · rintro (rfl | ⟨hyt, hynx⟩)
          · exact ⟨Or.inl rfl, hax⟩
          · exact ⟨Or.inr hyt, hynx⟩
        · rintro ⟨rfl | hyt, hynx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyt, hynx⟩

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Pairwise (· ≠ ·) → l2.Pairwise (· ≠ ·) →
      (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: t, l2, h1, h2, hsub => by
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp h1
    have ha2 : a ∈ l2 := hsub a List.mem_cons_self
    obtain ⟨hlen, h2', hmem⟩ := nodup_removeOne_mem h2 ha2
    have hsub' : ∀ x, x ∈ t → x ∈ removeOne a l2 := by
      intro x hx
      exact (hmem x).mpr ⟨hsub x (List.mem_cons_of_mem a hx), fun e => hat x hx e.symm⟩
    have ih := nodup_length_le_of_subset t (removeOne a l2) ht h2' hsub'
    rw [← hlen]
    exact Nat.succ_le_succ ih

theorem nodup_length_eq_of_iff {α : Type} [DecidableEq α] (l1 l2 : List α)
    (h1 : l1.Pairwise (· ≠ ·)) (h2 : l2.Pairwise (· ≠ ·))
    (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.length = l2.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset l1 l2 h1 h2 fun x hx => (hiff x).mp hx)
    (nodup_length_le_of_subset l2 l1 h2 h1 fun x hx => (hiff x).mpr hx)

/-- Number of distinct equivalence classes of `f : Fin m → α`. -/
def classCount {m : Nat} {α : Type} [DecidableEq α] (f : Fin m → α) : Nat :=
  (dedupList ((List.finRange m).map f)).length

theorem classCount_le_card {m : Nat} {α : Type} [DecidableEq α] (f : Fin m → α) :
    classCount f ≤ m := by
  unfold classCount
  calc
    (dedupList ((List.finRange m).map f)).length
        ≤ ((List.finRange m).map f).length := dedupList_length_le _
    _ = m := by simp

private theorem dedupList_map_strict_lt {α β : Type} [DecidableEq α] [DecidableEq β]
    (h : β → α) : ∀ (L : List β),
      (∃ u ∈ L, ∃ v ∈ L, u ≠ v ∧ h u = h v) →
      (dedupList (L.map h)).length < L.length
  | [], ⟨_, hu, _⟩ => by cases hu
  | u :: rest, ⟨a, ha, b, hb, hne, heq⟩ => by
    simp only [List.map_cons, List.length_cons]
    by_cases hmem : h u ∈ rest.map h
    · have hle : (dedupList (rest.map h)).length ≤ rest.length := by
        simpa using dedupList_length_le (rest.map h)
      simp only [dedupList, if_pos hmem]
      exact Nat.lt_succ_of_le hle
    · have hrest : ∃ x ∈ rest, ∃ y ∈ rest, x ≠ y ∧ h x = h y := by
        rcases List.mem_cons.mp ha with rfl | har
        · rcases List.mem_cons.mp hb with rfl | hbr
          · exact False.elim (hne rfl)
          · exact False.elim (hmem (List.mem_map.mpr ⟨b, hbr, heq.symm⟩))
        · rcases List.mem_cons.mp hb with rfl | hbr
          · exact False.elim (hmem (List.mem_map.mpr ⟨a, har, heq⟩))
          · exact ⟨a, har, b, hbr, hne, heq⟩
      have ih := dedupList_map_strict_lt h rest hrest
      simp only [dedupList, if_neg hmem, List.length_cons]
      exact Nat.succ_lt_succ ih

private theorem pairwise_map_of_inj {α β : Type} (h : α → β) :
    ∀ L : List α, L.Pairwise (· ≠ ·) →
      (∀ p ∈ L, ∀ q ∈ L, h p = h q → p = q) →
      (L.map h).Pairwise (· ≠ ·)
  | [], _, _ => .nil
  | p :: ps, hnp, hinj => by
    obtain ⟨hp, hps⟩ := List.pairwise_cons.mp hnp
    refine List.pairwise_cons.mpr ⟨?_, pairwise_map_of_inj h ps hps fun a ha b hb =>
      hinj a (List.mem_cons_of_mem p ha) b (List.mem_cons_of_mem p hb)⟩
    intro y hy eq
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    exact hp q hq (hinj p List.mem_cons_self q (List.mem_cons_of_mem p hq) eq)

private theorem dedupList_of_pairwise {α : Type} [DecidableEq α] :
    ∀ L : List α, L.Pairwise (· ≠ ·) → dedupList L = L
  | [], _ => rfl
  | a :: t, h => by
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    have hnot : a ∉ t := fun hm => ha a hm rfl
    simp [dedupList, hnot, dedupList_of_pairwise t ht]

/-- Strict refinement strictly increases the number of equivalence classes. -/
theorem strict_refinement_increases_classes {m : Nat} {α β : Type}
    [DecidableEq α] [DecidableEq β]
    (f : Fin m → α) (g : Fin m → β)
    (href : ∀ x y : Fin m, g x = g y → f x = f y)
    (hstrict : ∃ a b : Fin m, f a = f b ∧ g a ≠ g b) :
    classCount f < classCount g := by
  unfold classCount
  let fg : Fin m → α × β := fun x => (f x, g x)
  let Lfg := dedupList ((List.finRange m).map fg)
  let Lf := dedupList ((List.finRange m).map f)
  let Lg := dedupList ((List.finRange m).map g)
  have hnodup_fg : Lfg.Pairwise (· ≠ ·) := dedupList_nodup _
  have hfg_eq_g : Lfg.length = Lg.length := by
    have hinj : ∀ p ∈ Lfg, ∀ q ∈ Lfg, p.2 = q.2 → p = q := by
      intro p hp q hq heq
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ((mem_dedupList p _).mp hp)
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp ((mem_dedupList q _).mp hq)
      exact Prod.ext (href x y heq) heq
    have hpw : (Lfg.map Prod.snd).Pairwise (· ≠ ·) := pairwise_map_of_inj Prod.snd Lfg hnodup_fg hinj
    have hmem : ∀ z, z ∈ Lfg.map Prod.snd ↔ z ∈ Lg := by
      intro z
      rw [mem_dedupList]
      constructor
      · intro hz
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((mem_dedupList p _).mp hp)
        exact List.mem_map.mpr ⟨x, hx, rfl⟩
      · intro hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        have hp : fg x ∈ Lfg := (mem_dedupList _ _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
        exact List.mem_map.mpr ⟨fg x, hp, rfl⟩
    rw [← List.length_map (f := Prod.snd)]
    exact nodup_length_eq_of_iff (Lfg.map Prod.snd) Lg hpw (dedupList_nodup _) hmem
  have hmem_f : ∀ z, z ∈ dedupList (Lfg.map Prod.fst) ↔ z ∈ Lf := by
    intro z
    rw [mem_dedupList, mem_dedupList]
    constructor
    · intro hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((mem_dedupList p _).mp hp)
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    · intro hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      have hp : fg x ∈ Lfg := (mem_dedupList _ _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
      exact List.mem_map.mpr ⟨fg x, hp, rfl⟩
  have hlen_f : Lf.length = (dedupList (Lfg.map Prod.fst)).length :=
    nodup_length_eq_of_iff Lf (dedupList (Lfg.map Prod.fst))
      (dedupList_nodup _) (dedupList_nodup _) (fun z => (hmem_f z).symm)
  obtain ⟨a, b, hfab, hgab⟩ := hstrict
  have ha_mem : fg a ∈ Lfg :=
    (mem_dedupList _ _).mpr (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)
  have hb_mem : fg b ∈ Lfg :=
    (mem_dedupList _ _).mpr (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
  have hne_fg : fg a ≠ fg b := fun e => hgab (congrArg Prod.snd e)
  have hlt := dedupList_map_strict_lt Prod.fst Lfg ⟨fg a, ha_mem, fg b, hb_mem, hne_fg, hfab⟩
  rw [hlen_f, ← hfg_eq_g]
  exact hlt

private theorem exists_of_not_forall_list {γ : Type} (P : γ → Prop) [DecidablePred P] :
    ∀ L : List γ, (¬ ∀ x ∈ L, P x) → ∃ x ∈ L, ¬ P x
  | [], h => False.elim (h fun _ hx => by cases hx)
  | x :: xs, h => by
    by_cases hx : P x
    · have hxs : ¬ ∀ y ∈ xs, P y := fun hy =>
        h fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hx) (hy z)
      obtain ⟨w, hw, hnw⟩ := exists_of_not_forall_list P xs hxs
      exact ⟨w, List.mem_cons_of_mem x hw, hnw⟩
    · exact ⟨x, List.mem_cons_self, hx⟩

private theorem exists_stabilized_aux {m : Nat} {R : Type} [DecidableEq R]
    (pi : Fin m → R) (T : Fin m → Fin m) :
    ∀ (fuel n : Nat), m - classCount (piN pi T n) ≤ fuel →
      ∃ k, k ≤ n + fuel ∧
        ∀ a b : Fin m, piN pi T k a = piN pi T k b →
          piN pi T (k + 1) a = piN pi T (k + 1) b
  | 0, n, hfuel => by
    have hnot : ∀ a b : Fin m, piN pi T n a = piN pi T n b →
        piN pi T (n + 1) a = piN pi T (n + 1) b := by
      intro a b hab
      by_cases hne : piN pi T (n + 1) a = piN pi T (n + 1) b
      · exact hne
      · have hlt := strict_refinement_increases_classes (piN pi T n) (piN pi T (n + 1))
          (piN_monotone pi T n) ⟨a, b, hab, hne⟩
        have hle := classCount_le_card (piN pi T (n + 1))
        omega
    exact ⟨n, Nat.le_refl n, hnot⟩
  | fuel + 1, n, hfuel => by
    by_cases hstab : ∀ a b : Fin m, piN pi T n a = piN pi T n b →
        piN pi T (n + 1) a = piN pi T (n + 1) b
    · exact ⟨n, Nat.le_add_right n (fuel + 1), hstab⟩
    · have hstrict : ∃ a b : Fin m, piN pi T n a = piN pi T n b ∧
          piN pi T (n + 1) a ≠ piN pi T (n + 1) b := by
        let pairs := (List.finRange m).flatMap fun a => (List.finRange m).map fun b => (a, b)
        have hnot : ¬ ∀ p ∈ pairs,
            piN pi T n p.1 = piN pi T n p.2 → piN pi T (n + 1) p.1 = piN pi T (n + 1) p.2 := by
          intro hall
          apply hstab
          intro a b hab
          have hm : (a, b) ∈ pairs :=
            List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
          exact hall (a, b) hm hab
        obtain ⟨⟨a, b⟩, _, hnab⟩ := exists_of_not_forall_list
          (fun p : Fin m × Fin m => piN pi T n p.1 = piN pi T n p.2 → piN pi T (n + 1) p.1 = piN pi T (n + 1) p.2)
          pairs hnot
        by_cases hab : piN pi T n a = piN pi T n b
        · exact ⟨a, b, hab, fun hne => hnab (fun _ => hne)⟩
        · exact False.elim (hnab (fun h => False.elim (hab h)))
      have hlt := strict_refinement_increases_classes (piN pi T n) (piN pi T (n + 1))
        (piN_monotone pi T n) hstrict
      have hle := classCount_le_card (piN pi T (n + 1))
      have hfuel' : m - classCount (piN pi T (n + 1)) ≤ fuel := by omega
      obtain ⟨k, hk, hok⟩ := exists_stabilized_aux pi T fuel (n + 1) hfuel'
      exact ⟨k, by omega, hok⟩

/-- Constructive finite-carrier stabilization bound: on `Fin m`, `piN` stabilizes
at some depth `k ≤ m - classCount pi` (`c_0 = classCount (piN pi T 0)`). -/
theorem finite_stabilization_bound {m : Nat} {R : Type} [DecidableEq R]
    (pi : Fin m → R) (T : Fin m → Fin m) :
    ∃ k, k ≤ m - classCount (piN pi T 0) ∧
      ∀ a b : Fin m, piN pi T k a = piN pi T k b →
        piN pi T (k + 1) a = piN pi T (k + 1) b := by
  have h := exists_stabilized_aux pi T (m - classCount (piN pi T 0)) 0 (Nat.le_refl _)
  simpa using h

/-- At a stabilized depth `n`, `ker(piN n)` coincides with infinite-horizon future equivalence. -/
theorem stabilized_eq_future_equivalence {X R : Type} (pi : X → R) (T : X → X) (n : Nat)
    (hstab : ∀ a b, piN pi T n a = piN pi T n b → piN pi T (n + 1) a = piN pi T (n + 1) b)
    (a b : X) :
    piN pi T n a = piN pi T n b ↔ ∀ k : Nat, pi (iter T k a) = pi (iter T k b) := by
  constructor
  · intro hab k
    by_cases hk : k ≤ n
    · exact (piN_eq_iff_iter pi T n a b).mp hab k hk
    · have hkgt : n ≤ k := Nat.le_of_not_ge hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkgt
      have hall := stabilization_all_steps pi T n hstab d a b hab
      exact (piN_eq_iff_iter pi T (n + d) a b).mp hall (n + d) (Nat.le_refl _)
  · intro hfut
    exact (piN_eq_iff_iter pi T n a b).mpr (fun k _ => hfut k)

/-- Universal property of stabilized refinement on a finite carrier: it is `T`-adequate,
refines `pi`, and is refined by every `T`-adequate refinement `rho` of `pi`. -/
theorem stabilized_coarsest_adequate {X R S : Type} (pi : X → R) (T : X → X) (n : Nat)
    (hstab : ∀ a b, piN pi T n a = piN pi T n b → piN pi T (n + 1) a = piN pi T (n + 1) b) :
    (∀ a b, piN pi T n a = piN pi T n b → pi a = pi b) ∧
    TAdequate (piN pi T n) T ∧
    (∀ (rho : X → S), (∀ a b, rho a = rho b → pi a = pi b) → TAdequate rho T →
      ∀ a b, rho a = rho b → piN pi T n a = piN pi T n b) :=
  ⟨piN_refines_base pi T n, stabilization_implies_adequate pi T n hstab,
    fun rho href hadeq => coarsest_adequate_refinement pi T rho href hadeq n⟩

private def findMatch {α : Type} (p : α → Bool) : List α → Option α
  | [] => none
  | x :: xs => if p x then some x else findMatch p xs

private theorem findMatch_some {α : Type} {p : α → Bool} :
    ∀ {l : List α} {y : α}, findMatch p l = some y → p y = true
  | [], _, h => by simp [findMatch] at h
  | x :: xs, y, h => by
    by_cases hx : p x = true
    · simp only [findMatch, hx, ↓reduceIte, Option.some.injEq] at h
      subst h; exact hx
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      simp only [findMatch, hxf, Bool.false_eq_true, ↓reduceIte] at h
      exact findMatch_some h

private theorem findMatch_none {α : Type} {p : α → Bool} :
    ∀ {l : List α}, findMatch p l = none → ∀ x ∈ l, p x = false
  | [], _, _, hx => by cases hx
  | a :: xs, h, x, hx => by
    by_cases ha : p a = true
    · simp [findMatch, ha] at h
    · have haf : p a = false := Bool.eq_false_iff.mpr ha
      simp only [findMatch, haf, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact haf
      · exact findMatch_none h x hxs

/-- Explicit induced transition `Tbar` on the image of a `T`-adequate map from `Fin m`. -/
theorem induced_transition_exists_on_image {m : Nat} {R : Type} [DecidableEq R]
    (pi : Fin m → R) (T : Fin m → Fin m) (had : TAdequate pi T) :
    InducedTransition pi T := by
  let Tbar : R → R := fun r =>
    match findMatch (fun x => decide (pi x = r)) (List.finRange m) with
    | some x => pi (T x)
    | none => r
  refine ⟨Tbar, fun x => ?_⟩
  dsimp only [Tbar]
  cases hfind : findMatch (fun y => decide (pi y = pi x)) (List.finRange m) with
  | none =>
    have hnone := findMatch_none hfind x (List.mem_finRange x)
    simp at hnone
  | some y =>
    exact had y x (of_decide_eq_true (findMatch_some (p := fun z => decide (pi z = pi x)) hfind))

/-- Sharpness witness: on `Fin 3` (`m = 3`, `c_0 = 2`, so `m - c_0 = 1`),
depth `0` does not stabilize and `k = 1 = m - c_0` is required. -/
theorem stabilization_bound_sharp :
    classCount (piN exPi exT 0) = 2 ∧
    ¬ (∀ a b : Fin 3, piN exPi exT 0 a = piN exPi exT 0 b →
      piN exPi exT 1 a = piN exPi exT 1 b) ∧
    (∀ a b : Fin 3, piN exPi exT 1 a = piN exPi exT 1 b →
      piN exPi exT 2 a = piN exPi exT 2 b) := by
  refine ⟨by decide, ?_, ex_depth1_stabilizes⟩
  intro h
  have eq1 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have ne1 : piN exPi exT 1 ⟨0, by decide⟩ ≠ piN exPi exT 1 ⟨1, by decide⟩ := by decide
  exact ne1 eq1

end FiniteStabilization

#print axioms induced_iff_factors
#print axioms obstruction_blocks_induced
#print axioms adequate_no_obstruction_decidable
#print axioms induced_unique_on_image
#print axioms piN_monotone
#print axioms coarsest_adequate_refinement
#print axioms stabilization_implies_adequate
#print axioms stabilization_all_steps
#print axioms ex_depth0_not_induced
#print axioms ex_depth1_adequate
#print axioms strict_refinement_increases_classes
#print axioms classCount_le_card
#print axioms finite_stabilization_bound
#print axioms stabilized_eq_future_equivalence
#print axioms stabilized_coarsest_adequate
#print axioms induced_transition_exists_on_image
#print axioms stabilization_bound_sharp

end Aleph.Discovery.ObservationalAdequacy
