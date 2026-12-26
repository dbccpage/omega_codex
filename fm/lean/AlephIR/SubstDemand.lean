/-!
# SubstDemand — bounded core fact for the substitution-compression experiment

AuthorityEffect: None. Lean core only. No `sorry`, no added axioms.
Axiom audit (Lean 4.35.0, `#print axioms` on the ten headline
theorems): the three demand-agreement theorems depend on no axioms;
the rest depend only on the standard `propext` and `Quot.sound`.
`Classical.choice` is avoided deliberately: the core lemmas
`List.nodup_range` and `List.Nodup.length_le_of_subset` depend on it,
so both are reproved here (`nodup_range'`,
`ProbeTree.length_le_of_subset'`).

Two things are proved, both relative to fixed side information that is
charged separately (the side information is a hypothesis of every
statement, never part of a code):

1. **Demand agreement.** If a demand `d` on inputs factors through a
   code `enc` (there is a decoder `f` with `f ∘ enc = d`), then any two
   represented inputs that share a code agree on the demand. So a code
   that separates two inputs is *required* whenever their demands
   differ: reconstruction for a demand is impossible from a code that
   identifies inputs the demand separates.

2. **The finite swap family.** Fix `pairs : List (α × α)`, the `m`
   disjoint adjacent row pairs, all `2m` entries distinct. A
   configuration is `none` (no swap) or `some i` (pair `i` swapped),
   `m + 1` configurations in total.
   - Multiset demand: every configuration's row list is a permutation
     of the straight list, so the multiset demand factors through the
     constant code — no variable bits.
   - Exact order: the `m + 1` configurations have pairwise distinct
     row lists, so by (1) any code from which exact order is
     reconstructible takes at least `m + 1` distinct values on the
     family.
   - Single-row identification under the promise: a pair-probe
     decision tree (each probe asks one pair's orientation) that
     identifies the configuration has worst-case depth at least `m`
     (adversary: answer "straight" until forced), and the sequential
     strategy `probeAll` identifies with worst case exactly `m`.
-/

namespace AlephIR.SubstDemand

/-! ## 1. Demand agreement -/

/-- A demand `d` factors through a code `enc` when a decoder exists. -/
def Factors (enc : ι → γ) (d : ι → δ) : Prop :=
  ∃ f : γ → δ, ∀ x, f (enc x) = d x

/-- Reconstruction for a demand requires code-sharing inputs to agree
on the demand. -/
theorem agree_of_factors {enc : ι → γ} {d : ι → δ} (h : Factors enc d)
    {x y : ι} (hxy : enc x = enc y) : d x = d y := by
  obtain ⟨f, hf⟩ := h
  rw [← hf x, ← hf y, hxy]

/-- If the input itself is reconstructible from the code, every demand
factors through the code. -/
theorem factors_of_decode {enc : ι → γ} {dec : γ → ι}
    (hdec : ∀ x, dec (enc x) = x) (d : ι → δ) : Factors enc d :=
  ⟨fun c => d (dec c), fun x => congrArg d (hdec x)⟩

/-- Contrapositive form: a demand that separates two inputs forbids
any factoring code from identifying them. -/
theorem code_ne_of_demand_ne {enc : ι → γ} {d : ι → δ} (h : Factors enc d)
    {x y : ι} (hxy : d x ≠ d y) : enc x ≠ enc y :=
  fun hc => hxy (agree_of_factors h hc)

/-! ## 2. The finite swap family -/

/-- The straight row list: each pair in order, unswapped. -/
def straight : List (α × α) → List α
  | [] => []
  | (a, b) :: rest => a :: b :: straight rest

/-- The row list with pair `i` swapped; pairs after `i` stay straight.
An out-of-range `i` gives the straight list. -/
def swappedAt : List (α × α) → Nat → List α
  | [], _ => []
  | (a, b) :: rest, 0 => b :: a :: straight rest
  | (a, b) :: rest, n + 1 => a :: b :: swappedAt rest n

/-- A configuration: `none`, or `some i` for the swapped pair. -/
def configList (pairs : List (α × α)) : Option Nat → List α
  | none => straight pairs
  | some i => swappedAt pairs i

theorem swappedAt_length (pairs : List (α × α)) (i : Nat) :
    (swappedAt pairs i).length = (straight pairs).length := by
  induction pairs generalizing i with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    cases i with
    | zero => rfl
    | succ n => simp [swappedAt, straight, ih n]

theorem configList_length (pairs : List (α × α)) (c : Option Nat) :
    (configList pairs c).length = (straight pairs).length := by
  cases c with
  | none => rfl
  | some i => exact swappedAt_length pairs i

/-- Decomposition: at an in-range index, both lists split around the
pair, with a common prefix of length `2 * i`. -/
theorem swappedAt_decomp {pairs : List (α × α)} {i : Nat} {a b : α}
    (h : pairs[i]? = some (a, b)) :
    ∃ pre post : List α, pre.length = 2 * i ∧
      straight pairs = pre ++ a :: b :: post ∧
      swappedAt pairs i = pre ++ b :: a :: post := by
  induction pairs generalizing i with
  | nil => simp at h
  | cons p rest ih =>
    obtain ⟨x, y⟩ := p
    cases i with
    | zero =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], straight rest, rfl, rfl, rfl⟩
    | succ n =>
      have h' : rest[n]? = some (a, b) := by
        simpa using h
      obtain ⟨pre, post, hlen, hs, hw⟩ := ih h'
      exact ⟨x :: y :: pre, post, by simp [hlen]; omega,
        by simp [straight, hs], by simp [swappedAt, hw]⟩

/-- Out of range, `swappedAt` is the straight list. -/
theorem swappedAt_eq_straight_of_le : ∀ (pairs : List (α × α)) (i : Nat),
    pairs.length ≤ i → swappedAt pairs i = straight pairs
  | [], _, _ => rfl
  | (_x, _y) :: rest, 0, h => by simp at h
  | (x, y) :: rest, n + 1, h => by
    have h' : rest.length ≤ n := by
      have := h; simp at this ⊢; omega
    simp [swappedAt, straight, swappedAt_eq_straight_of_le rest n h']

/-- Multiset demand: every configuration is a permutation of the
straight list. -/
theorem configList_perm (pairs : List (α × α)) (c : Option Nat) :
    List.Perm (configList pairs c) (straight pairs) := by
  cases c with
  | none => exact List.Perm.refl _
  | some i =>
    by_cases hi : i < pairs.length
    · have hget : pairs[i]? = some ((pairs[i]'hi).1, (pairs[i]'hi).2) := by
        rw [List.getElem?_eq_getElem hi]
      obtain ⟨pre, post, _hlen, hs, hw⟩ :=
        swappedAt_decomp (pairs := pairs) (i := i)
          (a := (pairs[i]'hi).1) (b := (pairs[i]'hi).2) hget
      show List.Perm (swappedAt pairs i) (straight pairs)
      rw [hw, hs]
      exact List.Perm.append_left pre
        (List.Perm.swap (pairs[i]'hi).1 (pairs[i]'hi).2 post)
    · -- out of range: the lists are equal
      have hle : pairs.length ≤ i := Nat.le_of_not_lt hi
      show List.Perm (swappedAt pairs i) (straight pairs)
      rw [swappedAt_eq_straight_of_le pairs i hle]

/-- The multiset demand (the permutation class of the row list, here
represented by the straight list itself as canonical representative
under `List.Perm`) factors through the constant code. -/
theorem multiset_factors_const (pairs : List (α × α)) :
    ∀ c₁ c₂ : Option Nat,
      List.Perm (configList pairs c₁) (configList pairs c₂) :=
  fun c₁ c₂ => (configList_perm pairs c₁).trans (configList_perm pairs c₂).symm


/-! ## 3. Exact order needs `m + 1` codes

From here on `pairs` is fixed together with the hypothesis that each
pair's two entries differ. The generator (the pair list itself) is the
side information: it is a hypothesis, charged separately, and is not
part of any code. -/

section ExactOrder

variable {pairs : List (α × α)}
  (hpair : ∀ i (hi : i < pairs.length), (pairs[i]'hi).1 ≠ (pairs[i]'hi).2)

/-- The element at position `2 * i` of a list split as
`pre ++ x :: y :: post` with `pre.length = 2 * i` is `x`. -/
theorem getElem?_split {pre post : List α} {x y : α} {i : Nat}
    (hlen : pre.length = 2 * i) :
    (pre ++ x :: y :: post)[2 * i]? = some x := by
  rw [List.getElem?_append_right (by omega)]
  simp [hlen]

/-- Position `2 * i` of the straight list is the pair's first entry. -/
theorem straight_get (i : Nat) (hi : i < pairs.length) :
    (straight pairs)[2 * i]? = some (pairs[i]'hi).1 := by
  obtain ⟨pre, post, hlen, hs, _hw⟩ :=
    swappedAt_decomp (pairs := pairs) (i := i)
      (a := (pairs[i]'hi).1) (b := (pairs[i]'hi).2)
      (by rw [List.getElem?_eq_getElem hi])
  rw [hs]
  exact getElem?_split hlen

/-- Position `2 * i` of the `i`-swapped list is the pair's second
entry. -/
theorem swappedAt_get (i : Nat) (hi : i < pairs.length) :
    (swappedAt pairs i)[2 * i]? = some (pairs[i]'hi).2 := by
  obtain ⟨pre, post, hlen, _hs, hw⟩ :=
    swappedAt_decomp (pairs := pairs) (i := i)
      (a := (pairs[i]'hi).1) (b := (pairs[i]'hi).2)
      (by rw [List.getElem?_eq_getElem hi])
  rw [hw]
  exact getElem?_split hlen

/-- Position `2 * i` of the `j`-swapped list, for `i < j`, is still the
pair's first entry: the swap at `j` is later. -/
theorem swappedAt_get_of_lt {i j : Nat} (hij : i < j) (hj : j < pairs.length) :
    (swappedAt pairs j)[2 * i]? = some (pairs[i]'(by omega)).1 := by
  obtain ⟨pre, post, hlen, hs, hw⟩ :=
    swappedAt_decomp (pairs := pairs) (i := j)
      (a := (pairs[j]'hj).1) (b := (pairs[j]'hj).2)
      (by rw [List.getElem?_eq_getElem hj])
  have hlt : 2 * i < pre.length := by rw [hlen]; omega
  have e1 : (swappedAt pairs j)[2 * i]? = pre[2 * i]? := by
    rw [hw, List.getElem?_append_left hlt]
  have e2 : (straight pairs)[2 * i]? = pre[2 * i]? := by
    rw [hs, List.getElem?_append_left hlt]
  rw [e1, ← e2, straight_get i (by omega)]

/-- In-range configurations have pairwise distinct row lists. -/
theorem configList_ne
    (hpair : ∀ i (hi : i < pairs.length), (pairs[i]'hi).1 ≠ (pairs[i]'hi).2)
    {c₁ c₂ : Option Nat}
    (h₁ : ∀ i, c₁ = some i → i < pairs.length)
    (h₂ : ∀ i, c₂ = some i → i < pairs.length)
    (hne : c₁ ≠ c₂) : configList pairs c₁ ≠ configList pairs c₂ := by
  intro hEq
  apply hne
  cases c₁ with
  | none =>
    cases c₂ with
    | none => rfl
    | some j =>
      have hj := h₂ j rfl
      have e1 := straight_get (pairs := pairs) j hj
      have e2 := swappedAt_get (pairs := pairs) j hj
      rw [configList, configList] at hEq
      have : (straight pairs)[2 * j]? = (swappedAt pairs j)[2 * j]? := by rw [hEq]
      rw [e1, e2] at this
      exact absurd (Option.some.inj this) (hpair j hj)
  | some i =>
    have hi := h₁ i rfl
    cases c₂ with
    | none =>
      have e1 := straight_get (pairs := pairs) i hi
      have e2 := swappedAt_get (pairs := pairs) i hi
      rw [configList, configList] at hEq
      have : (straight pairs)[2 * i]? = (swappedAt pairs i)[2 * i]? := by rw [hEq]
      rw [e1, e2] at this
      exact absurd (Option.some.inj this) (hpair i hi)
    | some j =>
      have hj := h₂ j rfl
      rcases Nat.lt_trichotomy i j with h | h | h
      · have e1 := swappedAt_get (pairs := pairs) i hi
        have e2 := swappedAt_get_of_lt (pairs := pairs) h hj
        rw [configList, configList] at hEq
        have : (swappedAt pairs i)[2 * i]? = (swappedAt pairs j)[2 * i]? := by rw [hEq]
        rw [e1, e2] at this
        exact ((hpair i hi) (Option.some.inj this).symm).elim
      · exact congrArg some h
      · have e1 := swappedAt_get (pairs := pairs) j hj
        have e2 := swappedAt_get_of_lt (pairs := pairs) h hi
        rw [configList, configList] at hEq
        have : (swappedAt pairs j)[2 * j]? = (swappedAt pairs i)[2 * j]? := by rw [hEq]
        rw [e1, e2] at this
        exact ((hpair j hj) (Option.some.inj this).symm).elim

/-- The `m + 1` in-range configurations, as a list. -/
def configs (m : Nat) : List (Option Nat) :=
  none :: (List.range m).map some

theorem configs_length (m : Nat) : (configs m).length = m + 1 := by
  simp [configs]

/-- Choice-free `Nodup (List.range m)`: the core lemma
`List.nodup_range` depends on `Classical.choice`, so it is reproved
here from `List.pairwise_append`, which does not. -/
theorem nodup_range' : ∀ m, (List.range m).Nodup := by
  intro m
  induction m with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ]
    show List.Pairwise (· ≠ ·) (List.range n ++ [n])
    rw [List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · exact List.Pairwise.cons (fun b hb => by simp at hb) List.Pairwise.nil
    · intro a ha b hb
      have ha' : a < n := List.mem_range.mp ha
      have hb' : b = n := by simpa using hb
      omega

/-- `Nodup` of a mapped list from injectivity on the list. -/
theorem nodup_map_of_inj_on {l : List β} {f : β → γ}
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (h : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
      have hyx : y = x := hinj y (List.mem_cons_of_mem x hy) x
        List.mem_cons_self hfy
      exact hx (hyx ▸ hy)
    · exact ih (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b
        (List.mem_cons_of_mem x hb)) hxs

theorem configs_nodup (m : Nat) : (configs m).Nodup := by
  rw [configs, List.nodup_cons]
  constructor
  · simp
  · exact nodup_map_of_inj_on
      (fun _ _ _ _ h => Option.some.inj h) (nodup_range' m)

/-- Every member of `configs m` is in range for a pair list of
length `m`. -/
theorem configs_in_range {m : Nat} (hm : pairs.length = m) {c : Option Nat}
    (hc : c ∈ configs m) : ∀ i, c = some i → i < pairs.length := by
  intro i hi
  rw [configs] at hc
  cases List.mem_cons.mp hc with
  | inl h => rw [h] at hi; simp at hi
  | inr h =>
    obtain ⟨k, hk, hkc⟩ := List.mem_map.mp h
    have hik : i = k := (Option.some.inj (hkc.trans hi)).symm
    have hkm : k < m := List.mem_range.mp hk
    omega

/-- Exact order: any code through which the exact row order factors
is injective on the `m + 1` configurations, so its image on the
family has `m + 1` distinct values. At least `m + 1` codes are
necessary; `m + 1` trivially suffice (the configuration itself). -/
theorem exact_order_injective {m : Nat}
    (hpair : ∀ i (hi : i < pairs.length), (pairs[i]'hi).1 ≠ (pairs[i]'hi).2)
    (hm : pairs.length = m)
    {enc : Option Nat → γ} (hF : Factors enc (configList pairs)) :
    ∀ c₁ ∈ configs m, ∀ c₂ ∈ configs m,
      enc c₁ = enc c₂ → c₁ = c₂ := by
  intro c₁ hc₁ c₂ hc₂ hc
  by_cases hne : c₁ = c₂
  · exact hne
  · exact absurd (agree_of_factors hF hc) (configList_ne hpair
      (configs_in_range hm hc₁) (configs_in_range hm hc₂) hne)

theorem exact_order_image_card {m : Nat}
    (hpair : ∀ i (hi : i < pairs.length), (pairs[i]'hi).1 ≠ (pairs[i]'hi).2)
    (hm : pairs.length = m)
    {enc : Option Nat → γ} (hF : Factors enc (configList pairs)) :
    ((configs m).map enc).Nodup ∧ ((configs m).map enc).length = m + 1 := by
  constructor
  · exact nodup_map_of_inj_on
      (fun c₁ hc₁ c₂ hc₂ hc => exact_order_injective hpair hm hF c₁ hc₁ c₂ hc₂ hc)
      (configs_nodup m)
  · simp [configs]

end ExactOrder

/-! ## 4. Single-row identification under the promise

A probe asks one pair's orientation. A strategy is a decision tree:
each internal node probes one pair and branches on the answer
(swapped / straight); each leaf answers a configuration. The promise
is that the true configuration is `none` or `some i` with `i < m`. -/

/-- Pair-probe decision trees over configurations `Option Nat`. -/
inductive ProbeTree where
  | answer (c : Option Nat) : ProbeTree
  | probe (i : Nat) (swapped straight : ProbeTree) : ProbeTree

namespace ProbeTree

/-- Run a tree on a configuration. The probe answer at `i` is
"swapped" exactly when the configuration is `some i`. -/
def eval : ProbeTree → Option Nat → Option Nat
  | answer c, _ => c
  | probe i s t, c => if c = some i then eval s c else eval t c

/-- Worst-case number of probes: the tree depth. -/
def depth : ProbeTree → Nat
  | answer _ => 0
  | probe _ s t => 1 + max (depth s) (depth t)

/-- The pairs probed when every answer is "straight" (the adversary
path for the lower bound). -/
def straightPath : ProbeTree → List Nat
  | answer _ => []
  | probe i _ t => i :: straightPath t

theorem straightPath_length_le_depth : ∀ (t : ProbeTree),
    (straightPath t).length ≤ depth t
  | answer _ => by simp [straightPath, depth]
  | probe _ s t => by
    have ih := straightPath_length_le_depth t
    simp [straightPath, depth]
    omega

/-- If pair `i` is never probed on the all-straight path, the tree
cannot distinguish `some i` from `none`. -/
theorem eval_some_eq_none_of_not_mem {t : ProbeTree} {i : Nat}
    (h : i ∉ straightPath t) : eval t (some i) = eval t none := by
  induction t with
  | answer c => rfl
  | probe j s t ihs iht =>
    have hj : j ≠ i := by
      intro hji
      apply h
      simp [straightPath, hji]
    have hpath : i ∉ straightPath t := by
      intro hm
      apply h
      simp [straightPath, hm]
    have hj' : i ≠ j := Ne.symm hj
    simp [eval, hj', iht hpath]

/-- Choice-free counting: a `Nodup` list contained in another list
is no longer. The core lemma `List.Nodup.length_le_of_subset`
depends on `Classical.choice`; this proof is by induction, splitting
the target list at the head element. -/
theorem length_le_of_subset' : ∀ {l₁ l₂ : List Nat},
    l₁.Nodup → l₁ ⊆ l₂ → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a l₁ ih =>
    intro l₂ hnd hsub
    obtain ⟨hnd_a, hnd₁⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ l₂ := hsub (List.mem_cons_self)
    obtain ⟨s, t, hst⟩ := List.append_of_mem ha
    have hsub₁ : l₁ ⊆ s ++ t := by
      intro x hx
      have hx2 : x ∈ l₂ := hsub (List.mem_cons_of_mem a hx)
      have hxa : x ≠ a := fun h => hnd_a (h ▸ hx)
      rw [hst] at hx2
      rcases List.mem_append.mp hx2 with h | h
      · exact List.mem_append_left t h
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h hxa
        · exact List.mem_append_right s h
    have ih' := ih hnd₁ hsub₁
    have hlen : l₂.length = (s ++ t).length + 1 := by
      rw [hst]
      simp only [List.length_append, List.length_cons]
      omega
    simp only [List.length_cons, hlen]
    omega

/-- A list of naturals shorter than `m` misses some `i < m`. -/
theorem exists_lt_not_mem {l : List Nat} {m : Nat} (h : l.length < m) :
    ∃ i, i < m ∧ i ∉ l := by
  by_cases hall : ∃ i, i < m ∧ i ∉ l
  · exact hall
  · have hsub : List.range m ⊆ l := by
      intro x hx
      have hxm := List.mem_range.mp hx
      by_cases hxc : x ∈ l
      · exact hxc
      · exact absurd ⟨x, hxm, hxc⟩ hall
    have hle := length_le_of_subset' (nodup_range' m) hsub
    simp at hle
    omega

/-- Lower bound: a correct pair-probe tree for `m` pairs has
worst-case depth at least `m`. -/
theorem depth_ge_of_correct {t : ProbeTree} {m : Nat}
    (hcorrect : ∀ c : Option Nat, (∀ i, c = some i → i < m) → eval t c = c) :
    m ≤ depth t := by
  rcases Nat.lt_or_ge (depth t) m with hlt | hge
  · obtain ⟨i, hi, hmem⟩ := exists_lt_not_mem
      (m := m) (l := straightPath t)
      (Nat.lt_of_le_of_lt (straightPath_length_le_depth t) hlt)
    have e1 := hcorrect (some i) (fun j hj => by
      have hji : i = j := Option.some.inj hj
      omega)
    have e2 := hcorrect none (fun j hj => by simp at hj)
    have e3 := eval_some_eq_none_of_not_mem hmem
    rw [e3, e2] at e1
    exact absurd e1 (by simp)
  · exact hge

/-- The sequential strategy: probe pairs `0, 1, …, m - 1` in order;
the first swapped answer names the configuration, and if every pair
is straight the configuration is `none`. -/
def probeList : List Nat → ProbeTree
  | [] => answer none
  | i :: rest => probe i (answer (some i)) (probeList rest)

theorem probeList_depth : ∀ (l : List Nat), depth (probeList l) = l.length
  | [] => rfl
  | i :: rest => by
    simp only [probeList, depth, probeList_depth rest, List.length_cons]
    omega

theorem probeList_eval_some {l : List Nat} {j : Nat} (hj : j ∈ l) :
    eval (probeList l) (some j) = some j := by
  induction l with
  | nil => simp at hj
  | cons i rest ih =>
    by_cases hji : j = i
    · simp [probeList, eval, hji]
    · have hmem : j ∈ rest := by
        cases List.mem_cons.mp hj with
        | inl h => exact absurd h hji
        | inr h => exact h
      simp [probeList, eval, hji, ih hmem]

theorem probeList_eval_none : ∀ (l : List Nat),
    eval (probeList l) none = none
  | [] => rfl
  | i :: rest => by
    simp [probeList, eval, probeList_eval_none rest]

/-- Upper bound: probing every pair in order identifies the
configuration under the promise, with worst case exactly `m`
probes. -/
theorem probeAll_correct {m : Nat} :
    ∀ c : Option Nat, (∀ i, c = some i → i < m) →
      eval (probeList (List.range m)) c = c ∧
      depth (probeList (List.range m)) = m := by
  intro c hc
  constructor
  · cases c with
    | none => exact probeList_eval_none _
    | some j =>
      have hj : j ∈ List.range m := List.mem_range.mpr (hc j rfl)
      exact probeList_eval_some hj
  · rw [probeList_depth, List.length_range]

end ProbeTree

end AlephIR.SubstDemand
