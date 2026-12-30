import Gln.ForMathlib.Combinatorics.SurfaceMap.Contraction
import Gln.ForMathlib.Combinatorics.SurfaceMap.EdgeBound
later_mathlib

open Finset Classical
open Fintype (card)

namespace PlaneNet

variable {E V N : Type} [Fintype V] [Nonempty V] [LinearOrder N] {G k s : ℕ}

theorem sum_eq_sum_card_lt {α : Type} {S : Finset α} {f : α → ℕ} {B : ℕ} (le : ∀ x ∈ S, f x ≤ B) :
    ∑ x ∈ S, f x = ∑ t ∈ range B, #{x ∈ S | t < f x} := by
  simp only [card_filter, sum_comm (s := range B)]
  refine sum_congr rfl fun x hx => ?_
  rw [← card_filter, show {t ∈ range B | t < f x} = range (f x) by grind, card_range]

variable (s) in
def Precedes (x y : N) : Prop := if Even s then x < y else y < x

theorem wellFounded_precedes [Finite N] : WellFounded fun y x : N => Precedes s x y := by
  unfold Precedes
  split_ifs
  · exact wellFounded_gt
  · exact wellFounded_lt

section Rule
variable {Ok nodePredicate : N → Prop} {x n n' : N}

variable (s Ok x n) in
@[mk_iff] structure IsNextName : Prop where
  mem : n = x ∨ Ok n
  own : ¬Precedes s n x
  last (m) : Ok m → ¬Precedes s n m

theorem IsNextName.congr (h : IsNextName s Ok x n) (later : ∀ m, Precedes s x m → (Ok m ↔ nodePredicate m)) :
    IsNextName s nodePredicate x n := by
  grind [isNextName_iff, Precedes]

theorem IsNextName.unique (h : IsNextName s Ok x n) (h' : IsNextName s Ok x n') : n = n' := by
  grind [isNextName_iff, Precedes]

variable (s) in
theorem exists_forall_isNextName [Finite N] (Heavy : N → N → Prop) :
    ∃ next : N → N, ∀ n, IsNextName s (fun m => next m = m ∧ Heavy n m) n (next n) := by
  have wf := wellFounded_precedes (N := N) (s := s)
  let Stays : N → Prop := wf.fix fun n Stays => ∀ m later, Heavy n m → ¬Stays m later
  have stays (n) : Stays n = ∀ m, Precedes s n m → Heavy n m → ¬Stays m := wf.fix_eq _ n
  choose next mem last using fun n => wf.has_min {m | m = n ∨ Stays m ∧ Heavy n m} ⟨n, .inl rfl⟩
  have fixed (n) : next n = n ↔ Stays n := by grind [mem n, last n n, Precedes]
  refine ⟨next, fun n => ?_⟩
  simp only [fixed]
  exact ⟨mem n, last n n (.inl rfl), fun m ok => last n m (.inr ok)⟩

end Rule

section Vertex
variable (M : V → List (Dart E))

noncomputable def innerDarts : Finset (Dart E) := {d ∈ (dartsOf M).toFinset | d.flip ∈ dartsOf M}

variable {M} {v : V} {d : Dart E}

theorem mem_innerDarts :
    d ∈ innerDarts M ↔ d ∈ M (vertexOf M d) ∧ d.flip ∈ M (vertexOf M d.flip) := by
  have occurs (d) : (∃ v, d ∈ M v) ↔ d ∈ M (vertexOf M d) := ⟨epsilon_spec, fun h => ⟨_, h⟩⟩
  simp [innerDarts, Multiset.mem_sum, occurs]

end Vertex

section Stage
open Function
variable (G s) (M : V → List (Dart E)) (a : V → N)

local notation "τ" => vertexOf M

noncomputable def dartCount (R : N → N → Prop) [DecidableRel R] : ℕ :=
  #{d ∈ innerDarts M | R (a (τ d)) (a (τ d.flip))}

local notation "count" => dartCount M a

noncomputable def clusterMass (n : N) : ℕ := 4 * #{v | a v = n} + G * count (· = n ∧ · ≠ n)

local notation "mass" => clusterMass G M a

def IsHeavyNeighbour (m n : N) : Prop := mass m < 48 * G * count (· = m ∧ · = n)

section
variable {G M a}

theorem exists_dart {m n r} (pos : r * count (· = m ∧ · = n) ≠ 0) :
    ∃ d ∈ innerDarts M, a (τ d) = m ∧ a (τ d.flip) = n :=
  filter_nonempty_iff.1 (card_ne_zero.1 (right_ne_zero_of_mul pos))

theorem sum_clusterMass (K : Finset N) :
    ∑ n ∈ K, mass n = 4 * #{v | a v ∈ K} + G * count fun m n => m ∈ K ∧ n ≠ m := by
  simp only [clusterMass, dartCount, sum_add_distrib, ← mul_sum, card_filter, ite_and,
    sum_comm (s := K), sum_ite_eq]

omit [LinearOrder N] in
theorem dartCount_swap (R) [DecidableRel R] : count (swap R) = count R :=
  card_bijective _ (Involutive.bijective Dart.flip_flip) fun d => by
    simp [mem_innerDarts, d.flip_flip, and_comm]

omit [LinearOrder N] in
theorem dartCount_le (deg : ∀ v, (M v).length ≤ 4) (P) [DecidablePred P] :
    count (fun m _ => P m) ≤ #{v | P (a v)} * 4 := by
  refine (card_le_card fun d hd => mem_biUnion.2 ⟨τ d, ?_⟩).trans
    (card_biUnion_le_card_mul _ (M · |>.toFinset) 4 fun v _ => (M v).toFinset_card_le.trans (deg v))
  grind [mem_innerDarts, List.mem_toFinset]

theorem GenusLE.mul_dartCount_le [Fintype N] {γ B r : ℕ} (hγ : GenusLE M γ)
    (once : (dartsOf M).Nodup) (connected : ∀ n, IsConnected fun v : {v // a v = n} => M v)
    {w : N → ℕ} (hB : ∀ n, w n ≤ B) {P : N → Prop} [DecidablePred P]
    (light : ∀ m n, m ≠ n → P m → P n → r * count (· = m ∧ · = n) ≤ w m) :
    r * count (fun m n => m ≠ n ∧ P m ∧ P n) ≤ 10 * ∑ n, w n + 12 * (γ * B) := by
  have : Nonempty N := .map a ‹_›
  obtain ⟨nodup, apart⟩ := nodup_dartsOf.1 once
  choose o contracts using fun n =>
    exists_contractsTo (nodup_dartsOf.2 ⟨fun v => nodup _, by grind⟩) (connected n)
  have mem (n d) : d ∈ o n ↔ (∃ v, a v = n ∧ d ∈ M v) ∧ ¬∃ v, a v = n ∧ d.flip ∈ M v := by
    simp [(contracts n).mem_out]
  have genus : GenusLE o γ := hγ.contract once (.sigmaFiberEquiv a) contracts
  let T : Finset (N × N) := {q | q.1 ≠ q.2 ∧ P q.1 ∧ P q.2}
  let edges (q : N × N) := r * count (· = q.1 ∧ · = q.2)
  have le (q) (hq : q ∈ T) : edges q ≤ w q.1 ∧ edges q ≤ w q.2 := by
    obtain ⟨-, ne, hm, hn⟩ := mem_filter.1 hq
    refine ⟨light _ _ ne hm hn, ?_⟩
    unfold edges
    rw [← dartCount_swap]
    simpa only [dartCount, swap, and_comm] using light _ _ ne.symm hn hm
  have joined (q) (hq : q ∈ T) (pos : edges q ≠ 0) : ∃ d ∈ o q.1, d.flip ∈ o q.2 := by
    obtain ⟨d, inner, near, far⟩ := exists_dart pos
    exact ⟨d, by grind [mem_innerDarts], by grind [mem_innerDarts, Dart.flip_flip]⟩
  have few (t) : #{q ∈ T | t < edges q} ≤ 10 * #{n | t < w n} + 12 * γ :=
    genus.card_le (nodup_dartsOf_of_contractsTo once (.sigmaFiberEquiv a) contracts)
      (loopless := fun n d near far => ((mem n d).1 near).2 ((mem n _).1 far).1)
      (hU := by grind) (near := fun q hq => joined q (mem_filter.1 hq).1 (mem_filter.1 hq).2.ne_bot)
  calc _ = ∑ q ∈ T, edges q := by
        simp only [edges, ← mul_sum, dartCount, card_filter, sum_comm (s := T), ← Prod.mk_inj,
          sum_ite_eq]
        simp [T]
    _ = ∑ t ∈ range B, #{q ∈ T | t < edges q} :=
        sum_eq_sum_card_lt fun q hq => (le q hq).1.trans (hB _)
    _ ≤ ∑ t ∈ range B, (10 * #{n | t < w n} + 12 * γ) := sum_le_sum fun t _ => few t
    _ = _ := by
        simp [sum_add_distrib, ← mul_sum, sum_eq_sum_card_lt fun n _ => hB n, mul_comm B, mul_assoc]

end

variable [Finite N]

noncomputable def nextName : N → N := (exists_forall_isNextName s (IsHeavyNeighbour G M a)).choose

variable {G s M a}

local notation "next" => nextName G s M a

theorem isNextName_nextName (n) :
    IsNextName s (fun m => next m = m ∧ IsHeavyNeighbour G M a n m) n (next n) :=
  (exists_forall_isNextName ..).choose_spec n

theorem next_next_eq_and_isHeavy_next {n} (moves : next n ≠ n) :
    next (next n) = next n ∧ IsHeavyNeighbour G M a n (next n) :=
  (isNextName_nextName n).mem.resolve_left moves

theorem mul_dartCount_le_clusterMass {m n} (later : Precedes s m n) (stay : next m = m)
    (stay' : next n = n) : 48 * G * count (· = m ∧ · = n) ≤ mass m :=
  not_lt.1 fun heavy => (isNextName_nextName m).last n ⟨stay', heavy⟩ (by rwa [stay])

theorem sum_clusterMass_le {K : Finset N} (moves : ∀ n ∈ K, next n ≠ n) :
    ∑ n ∈ K, mass n ≤ 48 * G * count fun m n => m ∈ K ∧ n = next m :=
  calc _ ≤ ∑ n ∈ K, 48 * G * count (· = n ∧ · = next n) :=
        sum_le_sum fun n hn => (next_next_eq_and_isHeavy_next (moves n hn)).2.le
    _ = _ := by
        simp only [dartCount, ← mul_sum, card_filter, ite_and, sum_comm (s := K), sum_ite_eq]

theorem clusterMass_next_le (n : N) : clusterMass G M (next ∘ a) n ≤ 49 * mass n := by
  have := Fintype.ofFinite N
  let K : Finset N := {m | m ≠ n ∧ next m = n}
  have joining := calc ∑ m ∈ K, mass m
    _ ≤ 48 * G * count fun m m' => m ∈ K ∧ m' = next m := sum_clusterMass_le (by grind)
    _ ≤ 48 * G * count (swap (· = n ∧ · ≠ n)) := Nat.mul_le_mul_left _ (card_le_card (by grind))
    _ = 48 * G * count (· = n ∧ · ≠ n) := by rw [dartCount_swap]
  calc clusterMass G M (next ∘ a) n
      ≤ 4 * #{v | a v ∈ insert n K} + G * count fun m m' => m ∈ insert n K ∧ m' ≠ m := by
        unfold clusterMass
        gcongr 4 * ?_ + G * ?_ <;> exact card_le_card (by grind)
    _ = mass n + ∑ m ∈ K, mass m := by rw [← sum_clusterMass, sum_insert (by simp [K])]
    _ ≤ 49 * mass n := by
        grw [joining, clusterMass]
        lia

theorem card_cut_next_le : 48 * (G * count (next · ≠ next ·)) +
    G * count (fun m n => m ≠ n ∧ (next m ≠ m ∨ next n ≠ n)) ≤ 48 * (G * count (· ≠ ·)) := by
  have := Fintype.ofFinite N
  let K : Finset N := {m | next m ≠ m}
  let Moves (m n) := m ∈ K ∧ n ≠ m
  let Joins (m n) := m ∈ K ∧ n = next m
  have cover : count (fun m n => m ≠ n ∧ (next m ≠ m ∨ next n ≠ n)) ≤
      count Moves + count (swap Moves) :=
    (card_le_card (by grind)).trans (card_union_le ..)
  have stays (n) : next n ≠ n → next (next n) = next n := (next_next_eq_and_isHeavy_next · |>.1)
  have merged : count (next · ≠ next ·) + (count Joins + count (swap Joins)) ≤ count (· ≠ ·) := by
    simp only [dartCount, card_filter, ← sum_add_distrib]
    exact sum_le_sum fun p _ => by grind
  have moving : G * count Moves ≤ 48 * G * count Joins :=
    le_of_add_le_right ((sum_clusterMass K).ge.trans (sum_clusterMass_le (by simp [K])))
  rw [dartCount_swap Moves] at cover
  rw [dartCount_swap Joins] at merged
  linear_combination G * cover + 48 * G * merged + 2 * moving

end Stage

section Map
variable [Finite N] {M : V → List (Dart E)} (once : (dartsOf M).Nodup) {name : V → N}
  (named : name.Injective) (deg : ∀ v, (M v).length ≤ 4)

variable (G M name) in
noncomputable def cluster : ℕ → V → N
  | 0 => name
  | s + 1 => nextName G s M (cluster s) ∘ cluster s

local notation "c" => cluster G M name
local notation "τ" => vertexOf M

theorem cluster_eq_of_le {t u v} (le : s ≤ t) (same : c s u = c s v) : c t u = c t v := by
  induction t, le using Nat.le_induction with
  | base => exact same
  | succ t _ ih => exact congrArg (nextName G t M _) ih

variable (G s M name) in
abbrev StaysTwice (n : N) : Prop :=
  nextName G s M (c s) n = n ∧ nextName G (s + 1) M (c (s + 1)) n = n

theorem mul_dartCount_le_add {m n} (ne : m ≠ n) (hm : StaysTwice G s M name m)
    (hn : StaysTwice G s M name n) : 48 * G * dartCount M (c s) (· = m ∧ · = n) ≤
      clusterMass G M (c s) m + clusterMass G M (c (s + 1)) m := by
  obtain first | second : Precedes s m n ∨ Precedes (s + 1) m n := by
    grind [Precedes, Nat.even_add_one]
  · exact le_add_right (mul_dartCount_le_clusterMass first hm.1 hn.1)
  · have more : dartCount M (c s) (· = m ∧ · = n) ≤ dartCount M (c (s + 1)) (· = m ∧ · = n) :=
      card_le_card (monotone_filter_right _ (by simp +contextual [cluster, hm.1, hn.1]))
    grw [more]
    exact le_add_left (mul_dartCount_le_clusterMass second hm.2 hn.2)

include named

theorem factorsThrough_cluster {Q : V → Prop}
    (across : ∀ d ∈ innerDarts M, c s (τ d.flip) = c s (τ d) → Q (τ d) → Q (τ d.flip)) :
    Q.FactorsThrough (c s) := by
  induction s with
  | zero => exact named.factorsThrough Q
  | succ s ih =>
    let next := nextName G s M (c s)
    have old := ih fun d hd same => across d hd (congrArg next same)
    have moved (u) : ∃ u', c s u' = next (c s u) ∧ Q u' = Q u := by
      obtain stays | moves := eq_or_ne (next (c s u)) (c s u)
      · exact ⟨u, stays.symm, rfl⟩
      obtain ⟨stays, heavy⟩ := next_next_eq_and_isHeavy_next moves
      obtain ⟨d, mem, near, far⟩ := exists_dart heavy.ne_zero
      have inner : c (s + 1) (τ d.flip) = c (s + 1) (τ d) := by simp [cluster, near, far, stays]
      have partner : d.flip ∈ innerDarts M := by
        simpa [mem_innerDarts, d.flip_flip, and_comm] using mem
      have back := across _ partner
      rw [d.flip_flip] at back
      exact ⟨τ d.flip, far, (propext ⟨back inner.symm, across d mem inner⟩).trans (old near)⟩
    intro u v (same : next (c s u) = next (c s v))
    obtain ⟨u', hu, eq⟩ := moved u
    obtain ⟨v', hv, eq'⟩ := moved v
    rw [← eq, ← eq', old (hu.trans (same.trans hv.symm))]

theorem isConnected_cluster {U : Type} {ι : U → V} (apart : ι.Injective) {n}
    (range : ∀ v, (∃ u, ι u = v) ↔ c s v = n) : IsConnected (M <| ι ·) := by
  intro Q passes u u' start
  have across : ∀ d ∈ innerDarts M, c s (τ d.flip) = c s (τ d) →
      τ d ∈ ι '' {w | Q w} → τ d.flip ∈ ι '' {w | Q w} := by
    rintro d hd inner ⟨w, holds, eq⟩
    obtain ⟨w', eq'⟩ : ∃ w', ι w' = τ d.flip := by grind
    obtain ⟨near, far⟩ : d ∈ M (ι w) ∧ d.flip ∈ M (ι w') := by rwa [eq, eq', ← mem_innerDarts]
    exact ⟨w', passes w' w _ far (by rwa [d.flip_flip]) holds, eq'⟩
  have same : c s (ι u) = c s (ι u') := by grind
  exact apart.mem_set_image.1 ((factorsThrough_cluster named across same).mpr ⟨u', start, rfl⟩)

include once in
theorem card_cut_add_two_le {γ B : ℕ} (hγ : GenusLE M γ)
    (hB : ∀ t ≤ s + 1, ∀ n, clusterMass G M (c t) n ≤ B) :
    96 * (G * dartCount M (c (s + 2)) (· ≠ ·)) ≤
      95 * (G * dartCount M (c s) (· ≠ ·)) + (4 * card V + γ * B) := by
  have := Fintype.ofFinite N
  let cut (t) := dartCount M (c t) (· ≠ ·)
  let next (t) := nextName G t M (c t)
  let moved (t) := dartCount M (c t) fun m n => m ≠ n ∧ (next t m ≠ m ∨ next t n ≠ n)
  have shrinks (t) : 48 * (G * cut (t + 1)) + G * moved t ≤ 48 * (G * cut t) := card_cut_next_le
  have alternatives (u v) (ne : c s u ≠ c s v) :
      (next s (c s u) ≠ c s u ∨ next s (c s v) ≠ c s v) ∨
      c (s + 1) u ≠ c (s + 1) v ∧
        (next (s + 1) (c (s + 1) u) ≠ c (s + 1) u ∨ next (s + 1) (c (s + 1) v) ≠ c (s + 1) v) ∨
      StaysTwice G s M name (c s u) ∧ StaysTwice G s M name (c s v) := by
    by_cases stay : next s (c s u) = c s u ∧ next s (c s v) = c s v
    · obtain ⟨same_u, same_v⟩ : c (s + 1) u = c s u ∧ c (s + 1) v = c s v := stay
      rw [same_u, same_v]
      tauto
    · exact .inl (not_and_or.1 stay)
  let kept := dartCount M (c s) fun m n =>
    m ≠ n ∧ StaysTwice G s M name m ∧ StaysTwice G s M name n
  have cover : cut s ≤ moved s + moved (s + 1) + kept := by
    simp only [cut, moved, kept, dartCount, card_filter, ← sum_add_distrib]
    exact sum_le_sum fun d _ => by grind only [alternatives (τ d) (τ d.flip)]
  let mass (t) := clusterMass G M (c t)
  have connected (n) : IsConnected fun v : {v // c s v = n} => M v :=
    isConnected_cluster (G := G) (s := s) (n := n) named Subtype.val_injective (by simp)
  have sparse : 48 * G * kept ≤ 10 * ∑ n, (mass s n + mass (s + 1) n) + 12 * (γ * (B + B)) :=
    hγ.mul_dartCount_le once connected (fun n => add_le_add (hB s s.le_succ n) (hB _ le_rfl n))
      fun _ _ => mul_dartCount_le_add
  have total (t) : ∑ n, mass t n = 4 * card V + G * cut t := by
    simp [mass, cut, sum_clusterMass, dartCount, eq_comm]
  have smaller : G * cut (s + 1) ≤ G * cut s := by grind only [shrinks s]
  have masses : ∑ n, (mass s n + mass (s + 1) n) ≤ 8 * card V + 2 * (G * cut s) := by
    rw [sum_add_distrib, total, total]
    linarith [smaller]
  have few : 2 * (G * kept) ≤ 4 * card V + G * cut s + γ * B := by lia
  calc 96 * (G * cut (s + 2))
      ≤ 94 * (G * cut s) + 2 * (G * kept) := by
        linear_combination 2 * shrinks s + 2 * shrinks (s + 1) + 2 * G * cover
    _ ≤ 95 * (G * cut s) + (4 * card V + γ * B) := by linear_combination few

include deg

theorem clusterMass_le (s n) : clusterMass G M (c s) n ≤ 4 * (G + 1) * 49 ^ s := by
  induction s with
  | zero =>
    have single : #{v | name v = n} ≤ 1 := card_le_one.2 (by grind [named.eq_iff])
    have cut : dartCount M name (· = n ∧ · ≠ n) ≤ #{v | name v = n} * 4 :=
      (card_le_card (by grind)).trans (dartCount_le deg (· = n))
    grw [cluster, clusterMass, cut, single]
    lia
  | succ s ih =>
    apply (clusterMass_next_le n).trans
    linear_combination 49 * ih

include once in
theorem card_cut_le {γ g : ℕ} (hγ : GenusLE M γ) (hG : G = 2 ^ g) :
    G * dartCount M (c (192 * g)) (· ≠ ·) ≤ 8 * card V + γ * (4 * (G + 1) * 49 ^ (192 * g)) := by
  let k := 96 * g
  have gain : G * 95 ^ k ≤ 96 ^ k := by
    rw [hG, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) g
  rw [show 192 * g = 2 * k by ring]
  let B := 4 * (G + 1) * 49 ^ (2 * k)
  have masses (t) (ht : t ≤ 2 * k) (n) : clusterMass G M (c t) n ≤ B := by
    grw [clusterMass_le named deg, ht]
  let cut (i) := dartCount M (c (2 * i)) (· ≠ ·)
  let D := 4 * card V
  have start : cut 0 ≤ D := (card_le_card (by grind)).trans <|
    (dartCount_le (a := name) deg fun _ => True).trans_eq (by simp [D, mul_comm])
  have decay (i) (hi : i ≤ k) : 96 ^ i * (G * cut i) ≤ G * 95 ^ i * D + 96 ^ i * (D + γ * B) := by
    induction i with
    | zero => simpa using! le_add_right (Nat.mul_le_mul_left G start)
    | succ i ih =>
      have step : 96 * (G * cut (i + 1)) ≤ 95 * (G * cut i) + (D + γ * B) :=
        card_cut_add_two_le once named hγ fun t ht => masses t (by lia)
      linear_combination 96 ^ i * step + 95 * ih (by omega)
  refine le_of_mul_le_mul_left (a := 96 ^ k) ?_ (by positivity)
  unfold D at decay
  linear_combination decay k le_rfl + 4 * card V * gain

end Map

abbrev ClusterLabel (N : Type) (k : ℕ) := Fin (k + 1) → N

variable (G) in
def MergeCondition (s : Fin k) (z : ℕ) (F : Multiset (ClusterLabel N k)) (x m : N) : Prop :=
  (∃ y ∈ F.filter fun y => y s.succ = y s.castSucc, y s.castSucc = m) ∧
    4 * z + G * (F.filter (· s.castSucc ≠ x)).card < 48 * G * (F.filter (· s.castSucc = m)).card

section
variable {U : Type} {lab : U → ClusterLabel N k} {far : U → Multiset (ClusterLabel N k)}

variable (G lab far) in
@[mk_iff] structure ObeysClusterRules (μ : Multiset U) : Prop where
  closed : ∀ v ∈ μ, ∀ y ∈ far v, ∀ s, y s = lab v s → ∃ u ∈ μ, lab u = y
  isNextName : ∀ v ∈ μ, ∀ s : Fin k,
    let C := μ.filter (lab · s.castSucc = lab v s.castSucc)
    IsNextName s (MergeCondition G s C.card (C.bind far) (lab v s.castSucc)) (lab v s.castSucc)
      (lab v s.succ)

theorem obeysClusterRules_map {U' : Type} {f : U' → U} {μ} :
    ObeysClusterRules G lab far (μ.map f) ↔ ObeysClusterRules G (lab ∘ f) (far ∘ f) μ := by
  simp [obeysClusterRules_iff, Multiset.filter_map, Multiset.bind_map]

end

variable {M : V → List (Dart E)} {name : V → N} {lab : V → ClusterLabel N k} {S : Finset V}

local notation "τ" => vertexOf M

variable (M lab) in
noncomputable def neighbourLabels (v : V) :=
  ((innerDarts M).1.filter (τ · = v)).map (lab <| τ ·.flip)

theorem mergeCondition_iff {s : Fin k} {a : V → N} (names : ∀ v, lab v s.castSucc = a v) {n m m'}
    (whole : ∀ u, a u = n → u ∈ S) (later : ∀ u, a u = m → lab u s.succ = m') :
    let C := S.1.filter (a · = n)
    MergeCondition G s C.card (C.bind (neighbourLabels M lab)) n m ↔ m' = m ∧ IsHeavyNeighbour G M a n m := by
  intro C
  let D := {d ∈ innerDarts M | a (τ d) = n}
  have all : C = (univ.filter (a · = n)).1 :=
    congrArg val (by grind : S.filter (a · = n) = univ.filter (a · = n))
  have sorted : (C.bind fun v => (innerDarts M).1.filter (τ · = v)) = D.1 := by
    simpa only [all, disjiUnion_val, mem_filter_univ] using!
      congrArg val (disjiUnion_filter_eq (innerDarts M) {v | a v = n} τ)
  have labels : C.bind (neighbourLabels M lab) = D.1.map (lab <| τ ·.flip) := by
    rw [← sorted, Multiset.map_bind]
    rfl
  calc MergeCondition G s C.card (C.bind (neighbourLabels M lab)) n m
    _ ↔ (∃ d ∈ D, lab (τ d.flip) s.succ = a (τ d.flip) ∧ a (τ d.flip) = m) ∧ IsHeavyNeighbour G M a n m := by
        rw [labels, all]
        refine and_congr (by simp [names, and_assoc, -Prod.exists]) ?_
        simp only [Multiset.filter_map, Multiset.card_map, ← filter_val, D, filter_filter,
          Function.comp, names]
        rfl
    _ ↔ m' = m ∧ IsHeavyNeighbour G M a n m := by
        refine and_congr_left fun heavy => ?_
        obtain ⟨d, hd, near, far⟩ := exists_dart heavy.ne_zero
        constructor
        · rintro ⟨d', -, stays, far'⟩
          rw [← later _ far', stays, far']
        · exact fun stays => ⟨d, mem_filter.2 ⟨hd, near⟩, by rw [later _ far, stays, far], far⟩

variable [Finite N]

local notation "c" => cluster G M name

variable (G k M name) in
noncomputable def clusterLabel (v : V) : ClusterLabel N k := fun s => c s v

theorem obeysClusterRules_clusterLabel (whole : ∀ v ∈ S, ∀ u, c k u = c k v → u ∈ S) :
    ObeysClusterRules G (clusterLabel G k M name) (neighbourLabels M (clusterLabel G k M name))
      S.1 := by
  let lab := clusterLabel G k M name
  have earlier {v} (hv : v ∈ S) (s u) (same : lab u s = lab v s) : u ∈ S :=
    whole v hv u (cluster_eq_of_le s.is_le same)
  refine ⟨fun v hv => ?closed, fun v hv s => ?joins⟩
  case closed =>
    have witness (u s) (same : lab u s = lab v s) : ∃ u' ∈ S, lab u' = lab u :=
      ⟨u, earlier hv s u same, rfl⟩
    exact Multiset.forall_mem_map_iff.2 fun d _ => witness (τ d.flip)
  case joins =>
    let n := c s v
    let C := S.1.filter (c s · = n)
    let next := nextName G s M (c s)
    show IsNextName s (MergeCondition G s C.card (C.bind (neighbourLabels M lab)) n) n (next n)
    have rule : IsNextName s (fun m => next m = m ∧ IsHeavyNeighbour G M (c s) n m) n (next n) :=
      isNextName_nextName n
    have readable (m) :
        MergeCondition G s C.card (C.bind (neighbourLabels M lab)) n m ↔
          next m = m ∧ IsHeavyNeighbour G M (c s) n m :=
      have later (u) (hu : c s u = m) : lab u s.succ = next m := congrArg next hu
      mergeCondition_iff (names := fun _ => rfl) (whole := earlier hv s.castSucc) later
    exact rule.congr fun m _ => (readable m).symm

variable (named : name.Injective) (first : ∀ v, lab v 0 = name v)
include named first

theorem ObeysClusterRules.mem_of_eq (h : ObeysClusterRules G lab (neighbourLabels M lab) S.1) {s}
    (names : ∀ v, lab v s = c s v) {v} (hv : v ∈ S) (u) (same : lab u s = lab v s) : u ∈ S := by
  rw [names, names] at same
  refine (factorsThrough_cluster (Q := (· ∈ S)) named (fun d hd inner near => ?_) same).mpr hv
  obtain ⟨u, hu, eq⟩ : ∃ u ∈ S, lab u = lab (τ d.flip) :=
    h.closed _ near _ (Multiset.mem_map_of_mem _ (by simpa)) s (by rwa [names, names])
  obtain rfl : u = τ d.flip := named (by rw [← first u, eq, first])
  exact hu

theorem eq_clusterLabel
    (h : ∀ v, ∃ S : Finset V, v ∈ S ∧ ObeysClusterRules G lab (neighbourLabels M lab) S.1) :
    lab = clusterLabel G k M name := by
  suffices ∀ s v, lab v s = c s v from funext₂ fun v s => this s v
  intro s
  induction s using Fin.induction with
  | zero => exact first
  | succ s names =>
    intro v
    induction v using (InvImage.wf (c s) (wellFounded_precedes (s := s))).induction with | _ v later
    obtain ⟨S, hv, obeys⟩ := h v
    have whole := obeys.mem_of_eq named first names hv
    have stated := obeys.isNextName v hv s
    simp only [names] at whole stated
    refine (stated.congr fun m after => ?_).unique (isNextName_nextName _)
    exact mergeCondition_iff names whole fun u eq => eq ▸ later u (eq ▸ after :)

end PlaneNet

