import Aleph.«1.1.0.0.124.ObstructionReadings»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ListingAttainment.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! Exact change counts on duplicate-free listings with the surviving givens in their
original relative order at the end. The prefixes are arbitrary and may have any length.
All paths below use the four operations and M1 guards of DER-95. -/
namespace WitnessedDifference.ListingAttainment

open WitnessedDifference.ObstructionReadings

def initial (two : Bool) : St := if two then givenB else givenA
def cost (two : Bool) (s : St) : Nat := if two then costB s else costA s
def loss (two : Bool) (s : St) : Nat := if two then lostB s else lostA s

/-- Starting with the original listing, drop absent given assertions. When the names
coalesce, remove all given assertions before identifying the two terms. -/
def seed (two joined forward backward : Bool) : St :=
  if joined then oneTerm else
    ⟨[0, 1], (if forward then [(0, 1)] else []) ++
      (if two && backward then [(1, 0)] else []), 0, 1⟩

def surviving (two : Bool) (g : St) : St :=
  seed two (decide (g.b = 0)) (decide ((0, 1) ∈ g.A)) (decide ((1, 0) ∈ g.A))

def Compatible (two : Bool) (g : St) : Prop :=
  (surviving two g).T <:+ g.T ∧ (surviving two g).A <:+ g.A

theorem append_run {s t u : St} {i j : Nat} (h : Reach17 s t i) (r : Reach17 t u j) :
    Reach17 s u (i + j) := by
  induction r with
  | refl => exact h
  | step _ st ok ih => exact Reach17.step ih st ok

theorem extend_terms (s : St) (ts : List Nat) (hd : (ts ++ s.T).Nodup) :
    Reach17 s {s with T := ts ++ s.T} ts.length := by
  induction ts with
  | nil => exact Reach17.refl
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hd
    exact Reach17.step (ih ht) (.addTerm x hx) id

theorem extend_assertions (s : St) (qs : List (Nat × Nat)) (hd : (qs ++ s.A).Nodup)
    (hw : ∀ p ∈ qs, p.1 ∈ s.T ∧ p.2 ∈ s.T ∧ p.1 ≠ p.2) :
    Reach17 s {s with A := qs ++ s.A} qs.length := by
  induction qs with
  | nil => exact Reach17.refl
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.nodup_cons.mp hd
    obtain ⟨hx, hy, hxy⟩ := hw p List.mem_cons_self
    exact Reach17.step (ih ht (fun q hq => hw q (List.mem_cons_of_mem _ hq)))
      (.addAssertion p.1 p.2 hx hy hp) hxy

theorem reach_seed (two joined f r : Bool) :
    ∃ n, Reach17 (initial two) (seed two joined f r) n ∧
      n + (initial two).size = cost two (seed two joined f r) := by
  have bToA : Reach17 givenB givenA 1 :=
    @Reach17.step givenB givenB (givenB.remove (1,0)) 0 .refl (@Step17.remove givenB (1,0) (by decide)) (by simp [Step17.Unobstructed, Step17.ObstructedM1])
  have bToReverse : Reach17 givenB (givenB.remove (0,1)) 1 :=
    @Reach17.step givenB givenB (givenB.remove (0,1)) 0 .refl (@Step17.remove givenB (0,1) (by decide)) (by simp [Step17.Unobstructed, Step17.ObstructedM1])
  cases two <;> cases joined <;> cases f <;> cases r <;>
    first
    | exact ⟨0, .refl, by decide⟩
    | exact ⟨1, reach_cleared, by decide⟩
    | exact ⟨2, reach_oneTerm, by decide⟩
    | exact ⟨1, bToA, by decide⟩
    | exact ⟨1, bToReverse, by decide⟩
    | exact ⟨2, append_run bToA reach_cleared, by decide⟩
    | exact ⟨3, append_run bToA reach_oneTerm, by decide⟩

theorem surviving_names_and_loss (two : Bool) (g : St) (ha : g.a = 0)
    (hb : g.b = 0 ∨ g.b = 1) :
    (surviving two g).a = g.a ∧ (surviving two g).b = g.b ∧
    loss two (surviving two g) = loss two g := by
  rcases hb with hb | hb <;> cases two <;>
    by_cases hf : (0,1) ∈ g.A <;> by_cases hr : (1,0) ∈ g.A <;>
    simp [surviving, seed, oneTerm, loss, lostA, lostB, miss, ha, hb, hf, hr]

/-- The cost bound is attained on the exact listing for either initial state. -/
theorem listing_attainment (two : Bool) (g : St) (hw : g.WF) (hl : LoopFree g)
    (hd : g.Nodup) (ha : g.a = 0) (hb : g.b = 0 ∨ g.b = 1) (hs : Compatible two g) :
    ∃ n, Reach17 (initial two) g n ∧ n + (initial two).size = cost two g := by
  let base := surviving two g
  obtain ⟨ts, hT⟩ := hs.1
  obtain ⟨qs, hA⟩ := hs.2
  change ts ++ base.T = g.T at hT
  change qs ++ base.A = g.A at hA
  obtain ⟨hNameA, hNameB, hLoss⟩ := surviving_names_and_loss two g ha hb
  obtain ⟨j, hj, hjCost⟩ := reach_seed two (decide (g.b = 0))
    (decide ((0,1) ∈ g.A)) (decide ((1,0) ∈ g.A))
  change Reach17 (initial two) base j at hj
  change j + (initial two).size = cost two base at hjCost
  let t : St := {base with T := ts ++ base.T}
  have rt : Reach17 base t ts.length := extend_terms base ts (hT ▸ hd.1)
  have rq := extend_assertions t qs (show (qs ++ base.A).Nodup from hA ▸ hd.2) (by
    intro ⟨x,y⟩ hp
    have hm : (x,y) ∈ g.A := hA ▸ List.mem_append_left _ hp
    obtain ⟨hx, hy⟩ := hw.1 (x,y) hm
    refine ⟨show x ∈ ts ++ base.T from hT ▸ hx, show y ∈ ts ++ base.T from hT ▸ hy, ?_⟩
    intro (he : x = y)
    exact hl y (he ▸ hm))
  have r := append_run (append_run hj rt) rq
  have finalEq : {t with A := qs ++ t.A} = g := by
    change St.mk (ts ++ base.T) (qs ++ base.A) base.a base.b = g
    rw [hT, hA, hNameA, hNameB]
  refine ⟨_, finalEq ▸ r, ?_⟩
  have sizeEq : g.size = base.size + ts.length + qs.length := by
    simp only [St.size, ← hT, ← hA, List.length_append]
    omega
  have formula (s : St) : cost two s = s.size + 2 * loss two s := by cases two <;> rfl
  rw [formula] at hjCost ⊢
  change loss two base = loss two g at hLoss
  omega

/-- For the second initial state, reversing its two assertions preserves cost but would
require a zero-length run. -/
theorem reversed_B_fails :
    let g : St := ⟨[0,1], [(1,0),(0,1)], 0, 1⟩
    ¬ ∃ n, Reach17 givenB g n ∧ n + 4 = costB g := by
  dsimp only
  rintro ⟨n, r, hn⟩
  have price : costB ⟨[0,1], [(1,0),(0,1)], 0, 1⟩ = 4 := by decide
  have : n = 0 := by omega
  subst n
  exact (by decide : (⟨[0,1], [(1,0),(0,1)], 0, 1⟩ : St) ≠ givenB) r.toReachAll.zero_eq

end WitnessedDifference.ListingAttainment
