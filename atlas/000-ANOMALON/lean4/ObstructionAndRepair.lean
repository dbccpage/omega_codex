/-!
# Obstruction and repair

`A i y`: answer `y` meets criterion `i`.  `W A S` is the set of answers common to `S`.

1. `W` is antitone, so sound bounds `L ⊆ Φ ⊆ U` certify one side each.
2. Inclusion-minimal subfamilies preserving `W` have private excluded answers, hence size at
   most `|Y| - |W|` for finite `Y`; sharp; false for infinite `Y`.
3. An abstraction commuting with the constructors commutes with generated closure, so an
   abstract exclusion certifies concrete inexpressibility.

`Classical.choice` is used in (2).  (1) and (3) do not use it.
-/

namespace Recovered.ObstructionAndRepair

universe u v w

/-! ## Common answers -/

section Common

variable {I : Type u} {Y : Type v} (A : I → Y → Prop)

def W (S : I → Prop) (y : Y) : Prop := ∀ i, S i → A i y

theorem W_antitone {S T : I → Prop} (h : ∀ i, S i → T i) : ∀ y, W A T y → W A S y :=
  fun _ hy i hi => hy i (h i hi)

theorem adequate_of_subfamily {S T : I → Prop} (h : ∀ i, S i → T i) :
    (∃ y, W A T y) → ∃ y, W A S y :=
  fun ⟨y, hy⟩ => ⟨y, W_antitone A h y hy⟩

theorem obstruction_of_superfamily {S T : I → Prop} (h : ∀ i, S i → T i) :
    (¬ ∃ y, W A S y) → ¬ ∃ y, W A T y :=
  fun n a => n (adequate_of_subfamily A h a)

theorem sandwich {L Φ U : I → Prop} (hL : ∀ i, L i → Φ i) (hU : ∀ i, Φ i → U i) :
    (∀ y, W A U y → W A Φ y) ∧ (∀ y, W A Φ y → W A L y) :=
  ⟨W_antitone A hU, W_antitone A hL⟩

/-- An obstruction on the lower bound also shows `Φ` nonempty, if there is any answer. -/
theorem lower_obstruction_inhabits [Nonempty Y] {L Φ : I → Prop} (hL : ∀ i, L i → Φ i)
    (h : ¬ ∃ y, W A L y) : ∃ i, Φ i := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  exact h ⟨y, fun i hi => absurd ⟨i, hL i hi⟩ hn⟩

end Common

/-- A nonempty `W L` together with an empty `W U` decides nothing about `Φ`. -/
theorem bounds_undecided :
    let A : Bool → Bool → Prop := fun i y => y = i
    let L : Bool → Prop := fun _ => False
    let U : Bool → Prop := fun _ => True
    (∃ y, W A L y) ∧ (¬ ∃ y, W A U y) ∧
      (∃ y, W A (fun i => i = false) y) ∧ ¬ ∃ y, W A (fun _ => True) y := by
  have empty : ¬ ∃ y : Bool, ∀ i : Bool, True → y = i := fun ⟨_, h⟩ =>
    Bool.false_ne_true ((h false trivial).symm.trans (h true trivial))
  exact ⟨⟨false, fun _ h => h.elim⟩, empty, ⟨false, fun _ h => h.symm⟩, empty⟩

/-! ## Minimal subfamilies -/

section Minimal

variable {I : Type u} {Y : Type v} (A : I → Y → Prop)

/-- `J` has the same common answers as the whole family. -/
def Preserves (J : I → Prop) : Prop := ∀ y, W A J y → ∀ i, A i y

def Minimal (J : I → Prop) : Prop :=
  Preserves A J ∧ ∀ J' : I → Prop, (∀ i, J' i → J i) → Preserves A J' → ∀ i, J i → J' i

theorem private_witness {J : I → Prop} (h : Minimal A J) {k : I} (hk : J k) :
    ∃ y, ¬ A k y ∧ ∀ j, J j → j ≠ k → A j y := by
  refine Classical.byContradiction fun hn => ?_
  have pres : Preserves A (fun j => J j ∧ j ≠ k) := by
    intro y hy
    have hky : A k y := Classical.byContradiction fun nk =>
      hn ⟨y, nk, fun j hj ne => hy j ⟨hj, ne⟩⟩
    refine h.1 y fun j hj => ?_
    by_cases e : j = k
    · exact e ▸ hky
    · exact hy j ⟨hj, e⟩
  exact (h.2 _ (fun _ hj => hj.1) pres k hk).2 rfl

private theorem nodup_length_le {α : Type w} :
    ∀ (l m : List α), l.Nodup → (∀ a ∈ l, a ∈ m) → l.length ≤ m.length := by
  classical
  intro l
  induction l with
  | nil => intros; exact Nat.zero_le _
  | cons a l ih =>
    intro m hn hs
    have ha : a ∈ m := hs a (List.mem_cons_self ..)
    have hn' := List.nodup_cons.mp hn
    have := ih (m.erase a) hn'.2 fun b hb =>
      (List.mem_erase_of_ne (fun e : b = a => hn'.1 (e ▸ hb))).mpr (hs b (List.mem_cons_of_mem _ hb))
    rw [List.length_erase_of_mem ha] at this
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem nodup_map_on {α : Type u} {β : Type v} (f : α → β) :
    ∀ l : List α, (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.Nodup → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intros; exact List.nodup_nil
  | cons a l ih =>
    intro inj hn
    have hn' := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih (fun x hx z hz =>
      inj x (List.mem_cons_of_mem _ hx) z (List.mem_cons_of_mem _ hz)) hn'.2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
    exact hn'.1 (inj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) e ▸ hb)

/-- `|J| ≤ |Y| - |W|`: distinct members of a minimal `J` and distinct common answers
together number at most any enumeration of `Y`. -/
theorem minimal_card_bound {J : I → Prop} (h : Minimal A J)
    (ys : List Y) (hys : ∀ y, y ∈ ys)
    (l : List I) (hl : l.Nodup) (hlJ : ∀ i ∈ l, J i)
    (ws : List Y) (hws : ws.Nodup) (hwW : ∀ y ∈ ws, ∀ i, A i y) :
    l.length + ws.length ≤ ys.length := by
  classical
  cases ys with
  | nil =>
    have w0 : ws = [] := List.eq_nil_iff_forall_not_mem.mpr fun y _ => nomatch hys y
    have l0 : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi =>
      let ⟨y, _⟩ := private_witness A h (hlJ i hi)
      nomatch hys y
    simp [w0, l0]
  | cons y0 ys =>
    have : Nonempty Y := ⟨y0⟩
    let w : I → Y := fun k =>
      Classical.epsilon fun y => ¬ A k y ∧ ∀ j, J j → j ≠ k → A j y
    have spec : ∀ k ∈ l, ¬ A k (w k) ∧ ∀ j, J j → j ≠ k → A j (w k) := fun k hk =>
      Classical.epsilon_spec (private_witness A h (hlJ k hk))
    have inj : ∀ a ∈ l, ∀ b ∈ l, w a = w b → a = b := by
      intro a ha b hb e
      refine Classical.byContradiction fun ne => ?_
      exact (spec a ha).1 (e ▸ (spec b hb).2 a (hlJ a ha) ne)
    have nd : (l.map w ++ ws).Nodup := by
      refine List.nodup_append.mpr ⟨nodup_map_on w l inj hl, hws, ?_⟩
      intro a ha b hb e
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      exact (spec k hk).1 (e ▸ hwW b hb k)
    have := nodup_length_le (l.map w ++ ws) (y0 :: ys) nd fun y _ => hys y
    simpa using this

/-- For finite `Y` a minimal subfamily exists, listed by at most `|Y|` criteria,
even when `I` is infinite. -/
theorem exists_minimal (ys : List Y) (hys : ∀ y, y ∈ ys) :
    ∃ l : List I, l.length ≤ ys.length ∧ Minimal A (fun i => i ∈ l) := by
  classical
  have small : ∀ zs : List Y, ∃ l : List I, l.length ≤ zs.length ∧
      ∀ y ∈ zs, (∀ i ∈ l, A i y) → ∀ i, A i y := by
    intro zs
    induction zs with
    | nil => exact ⟨[], Nat.le_refl 0, fun _ h => nomatch h⟩
    | cons z zs ih =>
      obtain ⟨l, hlen, hl⟩ := ih
      by_cases hz : ∀ i, A i z
      · refine ⟨l, Nat.le_succ_of_le hlen, fun y hy h => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hz
        · exact hl y hy h
      · obtain ⟨k, hk⟩ := Classical.not_forall.mp hz
        refine ⟨k :: l, Nat.succ_le_succ hlen, fun y hy h => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd (h k (List.mem_cons_self ..)) hk
        · exact hl y hy fun i hi => h i (List.mem_cons_of_mem _ hi)
  have shrink : ∀ n (l : List I), l.length = n → Preserves A (fun i => i ∈ l) →
      ∃ m : List I, m.length ≤ n ∧ Minimal A (fun i => i ∈ m) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l hn hp
      by_cases hmin : Minimal A (fun i => i ∈ l)
      · exact ⟨l, Nat.le_of_eq hn, hmin⟩
      · have : ¬ ∀ J' : I → Prop, (∀ i, J' i → i ∈ l) → Preserves A J' → ∀ i, i ∈ l → J' i :=
          fun h => hmin ⟨hp, h⟩
        obtain ⟨J', this⟩ := Classical.not_forall.mp this
        obtain ⟨sub, this⟩ := Classical.not_forall.mp this
        obtain ⟨pres, this⟩ := Classical.not_forall.mp this
        obtain ⟨k, this⟩ := Classical.not_forall.mp this
        obtain ⟨hk, nk⟩ := Classical.not_imp.mp this
        have mem : ∀ i, i ∈ l.filter (fun i => decide (J' i)) ↔ J' i := fun i => by
          rw [List.mem_filter, decide_eq_true_iff]
          exact ⟨fun h => h.2, fun h => ⟨sub i h, h⟩⟩
        have lt : (l.filter (fun i => decide (J' i))).length < n := by
          rw [← hn]
          exact List.length_filter_lt_length_iff_exists.mpr ⟨k, hk, by simpa using nk⟩
        obtain ⟨m, hm, hM⟩ := ih _ lt _ rfl fun y hy => pres y fun i hi => hy i ((mem i).mpr hi)
        exact ⟨m, Nat.le_trans hm (Nat.le_of_lt lt), hM⟩
  obtain ⟨l, hlen, hl⟩ := small ys
  obtain ⟨m, hm, hM⟩ := shrink _ l rfl fun y hy => hl y (hys y) hy
  exact ⟨m, Nat.le_trans hm hlen, hM⟩

end Minimal

/-- The bound `|Y| - |W|` is attained: over `Fin n`, with `n` criteria each excluding one
answer, `W` is empty and the whole family is minimal. -/
theorem minimal_bound_sharp (n : Nat) :
    let A : Fin n → Fin n → Prop := fun i y => y ≠ i
    Minimal A (fun _ => True) ∧ ¬ ∃ y, W A (fun _ => True) y := by
  refine ⟨⟨fun y h i => h i trivial, ?_⟩, fun ⟨y, h⟩ => h y trivial rfl⟩
  intro J' _ pres k _
  refine Classical.byContradiction fun nk => ?_
  exact pres k (fun j hj (e : k = j) => nk (e ▸ hj)) k rfl

/-- Infinite `Y`: with criteria `{y | k ≤ y}` there is no common answer and no minimal
subfamily that keeps it so. -/
theorem no_minimal_tail :
    let A : Nat → Nat → Prop := fun k y => k ≤ y
    (¬ ∃ y, W A (fun _ => True) y) ∧ ∀ J, ¬ Minimal A J := by
  intro A
  refine ⟨fun ⟨y, h⟩ => Nat.not_succ_le_self y (h (y + 1) trivial), fun J hJ => ?_⟩
  have unb : ∀ n, ∃ k, J k ∧ n < k := by
    intro n
    refine Classical.byContradiction fun hn => ?_
    have inW : W A J n := fun k hk =>
      Nat.le_of_not_lt fun lt => hn ⟨k, hk, lt⟩
    exact Nat.not_succ_le_self n (hJ.1 n inW (n + 1))
  obtain ⟨k, hk, _⟩ := unb 0
  have pres : Preserves A (fun j => J j ∧ j ≠ k) := by
    intro y hy
    obtain ⟨m, hm, lt⟩ := unb (y + k)
    have : m ≤ y := hy m ⟨hm, by omega⟩
    omega
  exact (hJ.2 _ (fun _ h => h.1) pres k hk).2 rfl

/-! ## Constructor-commuting abstraction -/

/-- Closure of the primitives `S` under the constructors `ω`. -/
inductive Gen {Op : Type u} {ar : Op → Nat} {U : Type v}
    (ω : (o : Op) → (Fin (ar o) → U) → U) (S : U → Prop) : U → Prop
  | base {u} : S u → Gen ω S u
  | app (o : Op) (args : Fin (ar o) → U) : (∀ i, Gen ω S (args i)) → Gen ω S (ω o args)

def image {U : Type u} {V : Type v} (α : U → V) (S : U → Prop) (a : V) : Prop :=
  ∃ u, S u ∧ α u = a

private theorem finChoice {β : Type u} : ∀ (n : Nat) (P : Fin n → β → Prop),
    (∀ i, ∃ b, P i b) → ∃ f : Fin n → β, ∀ i, P i (f i)
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, P, h =>
    let ⟨b, hb⟩ := h 0
    let ⟨f, hf⟩ := finChoice n (fun i => P i.succ) (fun i => h i.succ)
    ⟨Fin.cases b f, Fin.cases hb hf⟩

section Abstraction

variable {Op : Type u} {ar : Op → Nat} {U : Type v} {V : Type w}
  (ω : (o : Op) → (Fin (ar o) → U) → U) (ωh : (o : Op) → (Fin (ar o) → V) → V)
  (α : U → V) (S T : U → Prop)

/-- A set closed under every constructor, containing `S` and missing `T`, certifies
that nothing generated meets `T`. -/
theorem gen_sub_invariant (Inv : U → Prop) (hS : ∀ u, S u → Inv u)
    (hcl : ∀ o args, (∀ i, Inv (args i)) → Inv (ω o args)) : ∀ u, Gen ω S u → Inv u := by
  intro u h
  induction h with
  | base h => exact hS _ h
  | app o args _ ih => exact hcl o args ih

variable (comm : ∀ o args, α (ω o args) = ωh o (fun i => α (args i)))
include comm

/-- Abstraction of the closure equals closure of the abstraction. -/
theorem image_gen_iff (a : V) : image α (Gen ω S) a ↔ Gen ωh (image α S) a := by
  constructor
  · rintro ⟨u, h, rfl⟩
    induction h with
    | base h => exact .base ⟨_, h, rfl⟩
    | app o args _ ih => rw [comm]; exact .app o _ ih
  · intro h
    induction h with
    | base h =>
      obtain ⟨u, hu, e⟩ := h
      exact ⟨u, .base hu, e⟩
    | app o args _ ih =>
      obtain ⟨f, hf⟩ := finChoice _ (fun i u => Gen ω S u ∧ α u = args i) ih
      refine ⟨ω o f, .app o f (fun i => (hf i).1), ?_⟩
      rw [comm]
      exact congrArg (ωh o) (funext fun i => (hf i).2)

theorem inexpressible_of_abstract
    (h : ∀ a, Gen ωh (image α S) a → ¬ image α T a) : ∀ u, Gen ω S u → ¬ T u :=
  fun u hu ht => h (α u) ((image_gen_iff ω ωh α S comm _).mp ⟨u, hu, rfl⟩) ⟨u, ht, rfl⟩

/-- When the target is saturated under `α` the abstract test is exact. -/
theorem expressible_iff_abstract (sat : ∀ u v, α u = α v → (T u ↔ T v)) :
    (∃ u, Gen ω S u ∧ T u) ↔ ∃ a, Gen ωh (image α S) a ∧ image α T a := by
  constructor
  · intro ⟨u, hu, ht⟩
    exact ⟨α u, (image_gen_iff ω ωh α S comm _).mp ⟨u, hu, rfl⟩, u, ht, rfl⟩
  · intro ⟨a, ha, v, hv, e⟩
    obtain ⟨u, hu, e'⟩ := (image_gen_iff ω ωh α S comm a).mpr ha
    exact ⟨u, hu, (sat u v (e'.trans e.symm)).mpr hv⟩

end Abstraction

/-- Without saturation the abstract closure can meet a target that is not expressible. -/
theorem abstract_test_incomplete :
    let ω : (o : Empty) → (Fin (o.elim : Nat) → Bool) → Bool := fun o => o.elim
    (¬ ∃ u, Gen ω (fun u => u = false) u ∧ u = true) ∧
      image (fun _ : Bool => ()) (Gen ω (fun u => u = false)) () ∧
      image (fun _ : Bool => ()) (fun u => u = true) () := by
  intro ω
  refine ⟨fun ⟨u, h, e⟩ => ?_, ⟨false, .base rfl, rfl⟩, ⟨true, rfl, rfl⟩⟩
  cases h with
  | base h => exact Bool.false_ne_true (h.symm.trans e)
  | app o => exact o.elim

/-- Without commutation an abstract exclusion certifies nothing. -/
theorem commutation_needed :
    let ω : (_ : Unit) → (Fin 1 → Bool) → Bool := fun _ x => !(x 0)
    let ωh : (_ : Unit) → (Fin 1 → Bool) → Bool := fun _ x => x 0
    (∀ a, Gen ωh (image id (fun u => u = false)) a → ¬ image id (fun u => u = true) a) ∧
      ∃ u, Gen ω (fun u => u = false) u ∧ u = true := by
  intro ω ωh
  constructor
  · have only : ∀ a, Gen ωh (image id (fun u => u = false)) a → a = false := by
      intro a h
      induction h with
      | base h =>
        obtain ⟨u, hu, e⟩ := h
        exact e.symm.trans hu
      | app _ _ _ ih => exact ih 0
    intro a h ⟨v, hv, e⟩
    exact Bool.false_ne_true ((only a h).symm.trans (e.symm.trans hv))
  · exact ⟨_, .app () (fun _ => false) (fun _ => .base rfl), rfl⟩

end Recovered.ObstructionAndRepair

#print axioms Recovered.ObstructionAndRepair.W_antitone
#print axioms Recovered.ObstructionAndRepair.adequate_of_subfamily
#print axioms Recovered.ObstructionAndRepair.obstruction_of_superfamily
#print axioms Recovered.ObstructionAndRepair.sandwich
#print axioms Recovered.ObstructionAndRepair.lower_obstruction_inhabits
#print axioms Recovered.ObstructionAndRepair.bounds_undecided
#print axioms Recovered.ObstructionAndRepair.private_witness
#print axioms Recovered.ObstructionAndRepair.minimal_card_bound
#print axioms Recovered.ObstructionAndRepair.exists_minimal
#print axioms Recovered.ObstructionAndRepair.minimal_bound_sharp
#print axioms Recovered.ObstructionAndRepair.no_minimal_tail
#print axioms Recovered.ObstructionAndRepair.gen_sub_invariant
#print axioms Recovered.ObstructionAndRepair.image_gen_iff
#print axioms Recovered.ObstructionAndRepair.inexpressible_of_abstract
#print axioms Recovered.ObstructionAndRepair.expressible_iff_abstract
#print axioms Recovered.ObstructionAndRepair.abstract_test_incomplete
#print axioms Recovered.ObstructionAndRepair.commutation_needed
#print axioms Recovered.ObstructionAndRepair.nodup_length_le
#print axioms Recovered.ObstructionAndRepair.nodup_map_on
#print axioms Recovered.ObstructionAndRepair.finChoice
