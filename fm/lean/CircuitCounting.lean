/-!
# Shannon's circuit-counting lower bound (C03)

Source: no legacy Lean. This is a new core-only derivation of the counting argument of
C. E. Shannon, "The synthesis of two-terminal switching circuits", Bell System Technical
Journal 28 (1949), placed on the route of the computation integration plan
(`integration_computation/PLAN.md`, step Boole -> Shannon, slice C03). The atlas
(`atlas/090_computation_complexity_pvnp/from_first_mark_to_quantum_computing.md`) mentions
circuits only in its section 5 (reversible embedding, no counting). No file of the legacy
repository TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d is reconstructed here: its `lean4/Qc*`
files concern quantum error correction, not Boolean circuit counting. Notation is
kept compatible with the Boole slice C01 (`BooleFromDifference.lean`): inputs are
`Fin n → Bool`, the gate is NAND.

Layer: structural obstruction (a counting obstruction on a finite comparison class), with
performed witnessing for the decided instances.

Admissions, by name:
* `nand_straight_line_model`: the comparison class is the declared model below. A circuit on
  `n` inputs with `s` gates is a list of `s` gates and a declared output wire. Wires
  `0, ..., n-1` carry the inputs; gate `i` (counted from 0) is a pair `(a, b)` of wires with
  `a, b < n + i` (inputs or earlier gates) and writes wire `n + i` with `!(w a && w b)`. The
  output is a declared wire `o < n + s`. A declared output (instead of "last wire") is what
  makes padding to exactly `s` gates sound (`pad_preserves_eval`). There are no constant
  wires: constants are built from an input (at `n = 1`, gates `(0,0), (0,1)` give `true`), so
  at `n = 0` no circuit is well formed (`no_wf_zero`) and the `n = 0` case of the main
  statement is vacuous; the claims below are meant for `n ≥ 1`. Gates are ordered pairs and
  `a = b` is allowed, so the count is the exact count of this model and over-counts
  NAND-equivalent circuits (by about `2 ^ s`), which only weakens the lower bound.
* `truth_table_order`: an `n`-input function is read as its truth table, the Bool list of its
  values on `bitLists n` (all Bool lists of length `n`, in the order of the enumeration).

Lower bound, stated with its three parts:
* task: compute a given `n`-input Boolean function (every input of length `n`);
* comparison class: NAND straight-line circuits on `n` inputs with at most `s` gates
  (`WF n s' c` with `s' ≤ s`);
* cost measure: gate count (number of NAND gates; inputs and the output choice are free).

Main statement (`shannon_counting`): if `circuitCount n s < 2 ^ 2 ^ n` (the length of the
explicit enumeration `circuits n s`), some truth table of length `2 ^ n` is the table of no
circuit with at most `s` gates; `shannon_counting_fn` gives the same with a function
`(Fin n → Bool) → Bool`; `shannon_counting_bound` uses the explicit bound
`circuitCount n s ≤ (n + s) ^ (2 * s + 1)`. The hypothesis is needed: at `n = 1, s = 3`
(`circuitCount 1 3 = 144 ≥ 4`) every 1-input function has a circuit
(`all_one_input_tables_computed`, `counting_conclusion_fails_1_3`).

Imported, not derived here: the asymptotic form (almost every `n`-input function needs
about `2 ^ n / n` gates; Shannon 1949) and the matching upper bound `(1 + o(1)) 2 ^ n / n`
(Lupanov 1958). No real-number host is used.

Differences from the plan text: the count also chooses the output wire, so the bound is
`(n+s)^(2s+1)` rather than `(n+s)^(2s)`; the pigeonhole step is a local lemma
(`nodup_length_le_of_subset`) because core `List.Nodup.length_le_of_subset` depends on
`Classical.choice`.

Core Lean 4 only; axioms seen: `propext`, `Quot.sound`.
-/

namespace OmegaCodex.Computation.CircuitCounting

/-! ## 1. Choice-free pigeonhole on lists -/

/-- Remove the first occurrence of `a`. -/
def rm {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: rm a xs

theorem length_rm {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, a ∈ l → (rm a l).length + 1 = l.length
  | [], h => nomatch h
  | x :: xs, h => by
    by_cases hx : x = a
    · simp [rm, hx]
    · have : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hx
        | tail _ h => exact h
      simp only [rm, hx, if_false, List.length_cons]
      rw [length_rm a xs this]

theorem mem_rm {α : Type} [DecidableEq α] (a y : α) (hy : y ≠ a) :
    ∀ l : List α, y ∈ l → y ∈ rm a l
  | [], h => nomatch h
  | x :: xs, h => by
    by_cases hx : x = a
    · simp only [rm, hx, if_true]
      cases h with
      | head => exact absurd hx hy
      | tail _ h => exact h
    · simp only [rm, hx, if_false]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h => exact List.Mem.tail _ (mem_rm a y hy xs h)

/-- Pigeonhole: a duplicate-free list inside another list is no longer than it. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.Mem.head _)
    have ht : ∀ x, x ∈ t → x ∈ rm a l₂ := by
      intro x hx
      have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact mem_rm a x hxa l₂ (hsub x (List.Mem.tail _ hx))
    have ih := nodup_length_le_of_subset t (rm a l₂) hnd.2 ht
    have hl := length_rm a l₂ ha
    simp only [List.length_cons]
    omega

/-! ## 2. Truth tables: all Bool lists of a given length -/

/-- All Bool lists of length `k`. -/
def bitLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (bitLists k).map (false :: ·) ++ (bitLists k).map (true :: ·)

theorem length_bitLists : ∀ k, (bitLists k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [bitLists, List.length_append, List.length_map, length_bitLists k]
    rw [Nat.pow_succ]; omega

theorem mem_map_cons_iff (c b : Bool) (l : List Bool) (L : List (List Bool)) :
    b :: l ∈ L.map (c :: ·) ↔ b = c ∧ l ∈ L := by
  rw [List.mem_map]
  constructor
  · rintro ⟨u, hu, he⟩
    injection he with h1 h2
    exact ⟨h1.symm, h2 ▸ hu⟩
  · rintro ⟨rfl, hl⟩
    exact ⟨l, hl, rfl⟩

theorem nil_not_mem_map_cons (c : Bool) (L : List (List Bool)) : [] ∉ L.map (c :: ·) := by
  intro h
  rw [List.mem_map] at h
  rcases h with ⟨_, _, he⟩
  exact nomatch he

theorem mem_bitLists : ∀ (k : Nat) (l : List Bool), l ∈ bitLists k ↔ l.length = k
  | 0, l => by
    cases l with
    | nil => exact ⟨fun _ => rfl, fun _ => List.Mem.head _⟩
    | cons b l =>
      refine ⟨fun h => ?_, fun h => nomatch h⟩
      cases h with
      | tail _ h => exact nomatch h
  | k + 1, l => by
    cases l with
    | nil =>
      refine ⟨fun h => ?_, fun h => nomatch h⟩
      rcases List.mem_append.1 h with h | h <;> exact absurd h (nil_not_mem_map_cons _ _)
    | cons b l =>
      simp only [bitLists, List.length_cons]
      rw [List.mem_append, mem_map_cons_iff, mem_map_cons_iff, mem_bitLists k l]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> rw [h]
      · intro h
        have h' : l.length = k := by omega
        cases b
        · exact Or.inl ⟨rfl, h'⟩
        · exact Or.inr ⟨rfl, h'⟩

theorem nodup_map_cons (b : Bool) (L : List (List Bool)) (h : L.Nodup) :
    (L.map (b :: ·)).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨y, hy, hyx⟩
    injection hyx with _ hyx
    exact h.1 (hyx ▸ hy)

theorem nodup_bitLists : ∀ k, (bitLists k).Nodup
  | 0 => List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩
  | k + 1 => by
    simp only [bitLists]
    rw [List.nodup_append]
    refine ⟨nodup_map_cons false _ (nodup_bitLists k),
      nodup_map_cons true _ (nodup_bitLists k), ?_⟩
    intro x hx y hy hxy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨u, _, rfl⟩
    rcases hy with ⟨v, _, rfl⟩
    injection hxy with h _
    exact Bool.noConfusion h

/-- The `2 ^ 2 ^ n` truth tables of `n`-input functions. -/
def tables (n : Nat) : List (List Bool) := bitLists (2 ^ n)

theorem length_tables (n : Nat) : (tables n).length = 2 ^ 2 ^ n := length_bitLists _

/-! ## 3. NAND straight-line circuits and evaluation -/

/-- A gate list (each gate a pair of wire indices) and a declared output wire. -/
structure Circuit where
  gates : List (Nat × Nat)
  out : Nat
  deriving DecidableEq, Repr

/-- `gatesOK k g`: the first gate of `g` reads wires below `k`, the next below `k + 1`, ... -/
def gatesOK : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | k, (a, b) :: g => a < k ∧ b < k ∧ gatesOK (k + 1) g

/-- Well-formed circuit on `n` inputs with exactly `s` gates. -/
def WF (n s : Nat) (c : Circuit) : Prop :=
  gatesOK n c.gates ∧ c.gates.length = s ∧ c.out < n + s

/-- Run the gates: each gate appends the NAND of two wires already present. -/
def runGates (w : List Bool) : List (Nat × Nat) → List Bool
  | [] => w
  | (a, b) :: g => runGates (w ++ [!(w.getD a false && w.getD b false)]) g

/-- Evaluation on an input list. -/
def evalL (c : Circuit) (x : List Bool) : Bool := (runGates x c.gates).getD c.out false

/-- Evaluation on an input `Fin n → Bool` (as in the Boole slice). -/
def eval {n : Nat} (c : Circuit) (x : Fin n → Bool) : Bool := evalL c (List.ofFn x)

/-- Truth table of a circuit on `n` inputs. -/
def tableOf (n : Nat) (c : Circuit) : List Bool := (bitLists n).map (evalL c)

theorem length_tableOf (n : Nat) (c : Circuit) : (tableOf n c).length = 2 ^ n := by
  simp [tableOf, length_bitLists]

theorem runGates_append (w : List Bool) (g h : List (Nat × Nat)) :
    runGates w (g ++ h) = runGates (runGates w g) h := by
  induction g generalizing w with
  | nil => rfl
  | cons p g ih => obtain ⟨a, b⟩ := p; exact ih _

theorem runGates_prefix (w : List Bool) (g : List (Nat × Nat)) :
    ∃ r, runGates w g = w ++ r := by
  induction g generalizing w with
  | nil => exact ⟨[], by simp [runGates]⟩
  | cons p g ih =>
    obtain ⟨a, b⟩ := p
    obtain ⟨r, hr⟩ := ih (w ++ [!(w.getD a false && w.getD b false)])
    exact ⟨(!(w.getD a false && w.getD b false)) :: r, by
      simp only [runGates]; rw [hr, List.append_assoc]; rfl⟩

theorem length_runGates (w : List Bool) (g : List (Nat × Nat)) :
    (runGates w g).length = w.length + g.length := by
  induction g generalizing w with
  | nil => rfl
  | cons p g ih =>
    obtain ⟨a, b⟩ := p
    simp only [runGates, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem getD_append_left (u r : List Bool) (o : Nat) (h : o < u.length) :
    (u ++ r).getD o false = u.getD o false := by
  induction u generalizing o with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons x u ih =>
    cases o with
    | zero => rfl
    | succ o => simp only [List.cons_append, List.getD_cons_succ]; exact ih o (by simp at h; omega)

/-! ## 4. Padding: at most `s` gates becomes exactly `s` gates -/

/-- Pad with `m` dummy gates reading wire 0; the output wire is kept. -/
def pad (m : Nat) (c : Circuit) : Circuit := ⟨c.gates ++ List.replicate m (0, 0), c.out⟩

theorem gatesOK_append (k : Nat) (g h : List (Nat × Nat)) (hg : gatesOK k g)
    (hh : gatesOK (k + g.length) h) : gatesOK k (g ++ h) := by
  induction g generalizing k with
  | nil => simpa using hh
  | cons p g ih =>
    obtain ⟨a, b⟩ := p
    refine ⟨hg.1, hg.2.1, ih (k + 1) hg.2.2 ?_⟩
    simp only [List.length_cons] at hh
    rw [show k + 1 + g.length = k + (g.length + 1) by omega]; exact hh

theorem gatesOK_replicate (m k : Nat) (hk : 0 < k) : gatesOK k (List.replicate m (0, 0)) := by
  induction m generalizing k with
  | zero => trivial
  | succ m ih => exact ⟨hk, hk, ih (k + 1) (by omega)⟩

theorem pad_WF (n s' m : Nat) (c : Circuit) (h : WF n s' c) : WF n (s' + m) (pad m c) := by
  obtain ⟨hg, hl, ho⟩ := h
  refine ⟨gatesOK_append n _ _ hg (gatesOK_replicate m _ (by omega)), ?_, by simp [pad]; omega⟩
  simp [pad, hl]

theorem pad_preserves_eval (n s' m : Nat) (c : Circuit) (h : WF n s' c) (x : List Bool)
    (hx : x.length = n) : evalL (pad m c) x = evalL c x := by
  obtain ⟨_, hl, ho⟩ := h
  simp only [evalL, pad, runGates_append]
  obtain ⟨r, hr⟩ := runGates_prefix (runGates x c.gates) (List.replicate m (0, 0))
  rw [hr]
  apply getD_append_left
  rw [length_runGates, hx, hl]; exact ho

/-- Every circuit with at most `s` gates has a circuit with exactly `s` gates and the same
truth table. -/
theorem pad_to_exact (n s s' : Nat) (c : Circuit) (hs : s' ≤ s) (h : WF n s' c) :
    WF n s (pad (s - s') c) ∧ tableOf n (pad (s - s') c) = tableOf n c := by
  refine ⟨?_, ?_⟩
  · have := pad_WF n s' (s - s') c h
    rwa [show s' + (s - s') = s by omega] at this
  · apply List.map_congr_left
    intro x hx
    exact pad_preserves_eval n s' (s - s') c h x ((mem_bitLists n x).1 hx)

/-! ## 5. The explicit enumeration and its length -/

/-- All gates reading two wires below `k`. -/
def pairs (k : Nat) : List (Nat × Nat) :=
  (List.range k).flatMap (fun a => (List.range k).map (fun b => (a, b)))

theorem length_flatMap_const {α β : Type} (f : α → List β) (c : Nat) :
    ∀ l : List α, (∀ x, x ∈ l → (f x).length = c) → (l.flatMap f).length = l.length * c
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.flatMap_cons, List.length_append, h x (List.Mem.head _),
      length_flatMap_const f c xs (fun y hy => h y (List.Mem.tail _ hy)), List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem length_pairs (k : Nat) : (pairs k).length = k * k := by
  unfold pairs
  rw [length_flatMap_const _ k _ (fun _ _ => by simp), List.length_range]

theorem mem_pairs (k a b : Nat) : (a, b) ∈ pairs k ↔ a < k ∧ b < k := by
  simp [pairs]

/-- All gate lists of length `s` valid from wire count `k`. -/
def gateLists (k : Nat) : Nat → List (List (Nat × Nat))
  | 0 => [[]]
  | s + 1 => (pairs k).flatMap (fun p => (gateLists (k + 1) s).map (p :: ·))

/-- Number of gate lists: `∏_{i<s} (k+i)^2`. -/
def gateCount (k : Nat) : Nat → Nat
  | 0 => 1
  | s + 1 => k * k * gateCount (k + 1) s

theorem length_gateLists (k s : Nat) : (gateLists k s).length = gateCount k s := by
  induction s generalizing k with
  | zero => rfl
  | succ s ih =>
    simp only [gateLists, gateCount]
    rw [length_flatMap_const _ (gateCount (k + 1) s) _ (fun _ _ => by simp [ih]),
      length_pairs]

theorem mem_gateLists (k s : Nat) (g : List (Nat × Nat)) :
    g ∈ gateLists k s ↔ gatesOK k g ∧ g.length = s := by
  induction s generalizing k g with
  | zero =>
    cases g with
    | nil => exact ⟨fun _ => ⟨trivial, rfl⟩, fun _ => List.Mem.head _⟩
    | cons p g =>
      refine ⟨fun h => ?_, fun h => nomatch h.2⟩
      cases h with
      | tail _ h => exact nomatch h
  | succ s ih =>
    cases g with
    | nil =>
      refine ⟨fun h => ?_, fun h => nomatch h.2⟩
      rw [gateLists, List.mem_flatMap] at h
      rcases h with ⟨_, _, h⟩
      rw [List.mem_map] at h
      rcases h with ⟨_, _, he⟩
      exact nomatch he
    | cons p g =>
      obtain ⟨a, b⟩ := p
      simp only [gateLists, List.mem_flatMap, List.mem_map, gatesOK, List.length_cons]
      constructor
      · rintro ⟨q, hq, g', hg', he⟩
        injection he with h1 h2
        subst h1; subst h2
        rw [mem_pairs] at hq
        rw [ih] at hg'
        exact ⟨⟨hq.1, hq.2, hg'.1⟩, by omega⟩
      · rintro ⟨⟨ha, hb, hg⟩, hl⟩
        exact ⟨(a, b), (mem_pairs k a b).2 ⟨ha, hb⟩, g, (ih _ _).2 ⟨hg, by omega⟩, rfl⟩

/-- All circuits on `n` inputs with exactly `s` gates (gate list and output wire). -/
def circuits (n s : Nat) : List Circuit :=
  (gateLists n s).flatMap (fun g => (List.range (n + s)).map (fun o => ⟨g, o⟩))

/-- Number of circuits: `(∏_{i<s} (n+i)^2) * (n+s)`. -/
def circuitCount (n s : Nat) : Nat := gateCount n s * (n + s)

theorem length_circuits (n s : Nat) : (circuits n s).length = circuitCount n s := by
  unfold circuits circuitCount
  rw [length_flatMap_const _ (n + s) _ (fun _ _ => by simp), length_gateLists]

theorem mem_circuits (n s : Nat) (c : Circuit) : c ∈ circuits n s ↔ WF n s c := by
  obtain ⟨g, o⟩ := c
  simp only [circuits, List.mem_flatMap, List.mem_map, List.mem_range, WF]
  constructor
  · rintro ⟨g', hg', o', ho', he⟩
    injection he with h1 h2
    subst h1; subst h2
    rw [mem_gateLists] at hg'
    exact ⟨hg'.1, hg'.2, ho'⟩
  · rintro ⟨hg, hl, ho⟩
    exact ⟨g, (mem_gateLists n s g).2 ⟨hg, hl⟩, o, ho, rfl⟩

/-- Explicit bound `∏_{i<s} (k+i)^2 ≤ (k+s)^(2s)`. -/
theorem gateCount_le (k s : Nat) : gateCount k s ≤ (k + s) ^ (2 * s) := by
  induction s generalizing k with
  | zero => simp [gateCount]
  | succ s ih =>
    simp only [gateCount]
    have h1 : k * k ≤ (k + (s + 1)) * (k + (s + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : gateCount (k + 1) s ≤ (k + (s + 1)) ^ (2 * s) := by
      have := ih (k + 1); rwa [show k + 1 + s = k + (s + 1) by omega] at this
    calc k * k * gateCount (k + 1) s
        ≤ (k + (s + 1)) * (k + (s + 1)) * (k + (s + 1)) ^ (2 * s) := Nat.mul_le_mul h1 h2
      _ = (k + (s + 1)) ^ (2 * (s + 1)) := by
        rw [show 2 * (s + 1) = 2 * s + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
        ac_rfl

theorem circuitCount_le (n s : Nat) : circuitCount n s ≤ (n + s) ^ (2 * s + 1) := by
  unfold circuitCount
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul_right _ (gateCount_le n s)

/-! ## 6. The counting lower bound -/

/-- Shannon's counting argument. If there are fewer circuits with `s` gates than truth
tables, some truth table of length `2 ^ n` is the table of no circuit with at most `s`
gates. -/
theorem shannon_counting (n s : Nat) (hcount : circuitCount n s < 2 ^ 2 ^ n) :
    ∃ t, t ∈ tables n ∧ ∀ s' c, s' ≤ s → WF n s' c → tableOf n c ≠ t := by
  have key : ∃ t, t ∈ tables n ∧ ∀ c, c ∈ circuits n s → tableOf n c ≠ t := by
    false_or_by_contra
    rename_i hne
    have hsub : ∀ t, t ∈ tables n → t ∈ (circuits n s).map (tableOf n) := by
      intro t ht
      apply Decidable.byContradiction
      intro hnot
      apply hne
      refine ⟨t, ht, fun c hc he => hnot ?_⟩
      exact List.mem_map.2 ⟨c, hc, he⟩
    have hle := nodup_length_le_of_subset _ _ (nodup_bitLists (2 ^ n)) hsub
    rw [length_bitLists, List.length_map, length_circuits] at hle
    omega
  obtain ⟨t, ht, hno⟩ := key
  refine ⟨t, ht, fun s' c hs hwf he => ?_⟩
  obtain ⟨hwf', htab⟩ := pad_to_exact n s s' c hs hwf
  exact hno _ ((mem_circuits n s _).2 hwf') (htab.trans he)

/-- The same with the explicit bound `(n + s) ^ (2 s + 1)`. -/
theorem shannon_counting_bound (n s : Nat) (hbound : (n + s) ^ (2 * s + 1) < 2 ^ 2 ^ n) :
    ∃ t, t ∈ tables n ∧ ∀ s' c, s' ≤ s → WF n s' c → tableOf n c ≠ t :=
  shannon_counting n s (Nat.lt_of_le_of_lt (circuitCount_le n s) hbound)

/-! ## 7. From truth tables to functions `(Fin n → Bool) → Bool` -/

/-- Read value of `x` from the table `t` listed along `l`. -/
def lookupD : List (List Bool) → List Bool → List Bool → Bool
  | [], _, _ => false
  | _ :: _, [], _ => false
  | k :: ks, v :: vs, x => if x = k then v else lookupD ks vs x

theorem map_lookupD : ∀ (l : List (List Bool)) (t : List Bool), l.Nodup →
    t.length = l.length → l.map (lookupD l t) = t
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | k :: ks, v :: vs, hnd, hl => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons]
    simp only [lookupD, if_pos]
    congr 1
    have e := map_lookupD ks vs hnd.2 (by simpa using hl)
    refine Eq.trans (List.map_congr_left ?_) e
    intro x hx
    have : x ≠ k := fun h => hnd.1 (h ▸ hx)
    simp [this]

theorem ofFn_of_length (l : List Bool) (n : Nat) (h : l.length = n) :
    List.ofFn (fun i : Fin n => l[i.val]'(h ▸ i.isLt)) = l := by
  subst h; exact List.ofFn_getElem

/-- Function form: some `f : (Fin n → Bool) → Bool` differs, on some input, from every
circuit with at most `s` gates. -/
theorem shannon_counting_fn (n s : Nat) (hcount : circuitCount n s < 2 ^ 2 ^ n) :
    ∃ f : (Fin n → Bool) → Bool, ∀ s' c, s' ≤ s → WF n s' c →
      ∃ x : Fin n → Bool, eval c x ≠ f x := by
  obtain ⟨t, ht, hno⟩ := shannon_counting n s hcount
  have htl : t.length = (bitLists n).length := by
    rw [length_bitLists]; exact (mem_bitLists _ t).1 ht
  refine ⟨fun x => lookupD (bitLists n) t (List.ofFn x), fun s' c hs hwf => ?_⟩
  by_cases hex : ∃ l, l ∈ bitLists n ∧ evalL c l ≠ lookupD (bitLists n) t l
  · obtain ⟨l, hl, hne⟩ := hex
    have hlen := (mem_bitLists n l).1 hl
    refine ⟨fun i => l[i.val]'(hlen ▸ i.isLt), ?_⟩
    simp only [eval, ofFn_of_length l n hlen]
    exact hne
  · exfalso
    apply hno s' c hs hwf
    rw [← map_lookupD (bitLists n) t (nodup_bitLists n) htl]
    apply List.map_congr_left
    intro l hl
    apply Decidable.byContradiction
    intro hne
    exact hex ⟨l, hl, hne⟩

/-! ## 8. Decided instances and the countermodel without the counting hypothesis -/

/-- `n = 4, s = 2`: 2400 circuits against 65536 tables. -/
theorem count_4_2 : circuitCount 4 2 = 2400 ∧ 2400 < 2 ^ 2 ^ 4 := ⟨rfl, by decide⟩

/-- The explicit bound already suffices at `n = 4, s = 2`: `6 ^ 5 = 7776 < 65536`. -/
theorem bound_4_2 : (4 + 2) ^ (2 * 2 + 1) < 2 ^ 2 ^ 4 := by decide

/-- The bound fails at `n = 4, s = 3`, and so does the exact count (100800 ≥ 65536). -/
theorem count_4_3 : ¬ circuitCount 4 3 < 2 ^ 2 ^ 4 := by decide

/-- `n = 5`: the exact count reaches `s = 5` (2286144000 < 2^32), the bound only `s = 4`. -/
theorem count_5_5 : circuitCount 5 5 = 2286144000 ∧ circuitCount 5 5 < 2 ^ 2 ^ 5 ∧
    (5 + 4) ^ (2 * 4 + 1) < 2 ^ 2 ^ 5 ∧ ¬ (5 + 5) ^ (2 * 5 + 1) < 2 ^ 2 ^ 5 :=
  ⟨rfl, by decide, by decide, by decide⟩

/-- Some 4-input function needs more than 2 NAND gates. -/
theorem four_input_needs_three :
    ∃ t, t ∈ tables 4 ∧ ∀ s' c, s' ≤ 2 → WF 4 s' c → tableOf 4 c ≠ t :=
  shannon_counting 4 2 (by decide)

/-- Some 5-input function needs more than 5 NAND gates. -/
theorem five_input_needs_six :
    ∃ t, t ∈ tables 5 ∧ ∀ s' c, s' ≤ 5 → WF 5 s' c → tableOf 5 c ≠ t :=
  shannon_counting 5 5 (by decide)

/-- Performed witnessing at `n = 2, s = 1` (12 circuits, 16 tables): the table of xor
`[false, true, true, false]` is the table of no circuit with one gate, checked over the
whole enumeration. -/
theorem xor_no_one_gate : ∀ c, c ∈ circuits 2 1 → tableOf 2 c ≠ [false, true, true, false] := by
  decide

/-- Countermodel for the counting hypothesis: at `n = 1, s = 3` there are 144 circuits and
only 4 tables, and every table is computed by some circuit, so the conclusion of
`shannon_counting` fails there. -/
theorem all_one_input_tables_computed :
    ¬ circuitCount 1 3 < 2 ^ 2 ^ 1 ∧ ∀ t, t ∈ tables 1 → ∃ c, c ∈ circuits 1 3 ∧ tableOf 1 c = t := by
  decide

/-- The countermodel negates the conclusion of `shannon_counting` at `n = 1, s = 3`. -/
theorem counting_conclusion_fails_1_3 :
    ¬ ∃ t, t ∈ tables 1 ∧ ∀ s' c, s' ≤ 3 → WF 1 s' c → tableOf 1 c ≠ t := by
  rintro ⟨t, ht, h⟩
  obtain ⟨c, hc, he⟩ := all_one_input_tables_computed.2 t ht
  exact h 3 c (Nat.le_refl _) ((mem_circuits 1 3 c).1 hc) he

/-- No constant wires: at `n = 0` no circuit is well formed. -/
theorem no_wf_zero : ∀ s c, ¬ WF 0 s c := by
  intro s ⟨g, o⟩ ⟨hg, hl, ho⟩
  cases g with
  | nil =>
    simp only [List.length_nil] at hl
    subst hl
    exact absurd ho (Nat.not_lt_zero _)
  | cons p g =>
    obtain ⟨a, b⟩ := p
    exact absurd hg.1 (Nat.not_lt_zero _)

end OmegaCodex.Computation.CircuitCounting
