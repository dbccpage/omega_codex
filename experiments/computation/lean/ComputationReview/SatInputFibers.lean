import Lean

namespace ComputationReview.SatInputFibers

abbrev Block := Option Nat × Option Nat × Option Nat

def readBlock (b : Block) : List Nat :=
  [b.1, b.2.1, b.2.2].filterMap id

/-- Each entry denotes a literal, and none denotes its unique empty slot. -/
def layouts : List Nat → List Block
  | [] => [(none, none, none)]
  | [x] => [(some x, none, none), (none, some x, none), (none, none, some x)]
  | [x, y] => [(some x, some y, none), (some x, none, some y), (none, some x, some y)]
  | [x, y, z] => [(some x, some y, some z)]
  | _ => []

theorem exhaustive (b : Block) : b ∈ layouts (readBlock b) := by
  rcases b with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;> simp [layouts, readBlock, List.filterMap]

theorem sound {b : Block} {xs : List Nat} (h : b ∈ layouts xs) : readBlock b = xs := by
  match xs with
  | [] | [_] | [_, _] | [_, _, _] =>
    simp only [layouts, List.mem_cons, List.not_mem_nil, or_false] at h
    first | subst b; rfl | rcases h with rfl | rfl | rfl <;> rfl
  | _ :: _ :: _ :: _ :: _ => simp [layouts] at h

theorem distinct_layouts (xs : List Nat) : (layouts xs).Nodup := by
  match xs with
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => simp [layouts, List.nodup_cons]

def choices : Nat → Nat
  | 0 | 3 => 1
  | 1 | 2 => 3
  | _ => 0

theorem layout_count (xs : List Nat) : (layouts xs).length = choices xs.length := by
  match xs with
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => rfl

def bodies : List (List Nat) → List (List Block)
  | [] => [[]]
  | xs :: rest => (layouts xs).flatMap fun b => (bodies rest).map (b :: ·)

theorem body_membership (bs : List Block) (cs : List (List Nat)) :
    bs ∈ bodies cs ↔ bs.map readBlock = cs := by
  induction cs generalizing bs with
  | nil => cases bs <;> simp [bodies]
  | cons c cs ih =>
    cases bs with
    | nil => simp [bodies]
    | cons b bs =>
      simp only [bodies, List.mem_flatMap, List.mem_map, List.cons.injEq, List.map_cons]
      constructor
      · rintro ⟨a, ha, tail, ht, rfl, rfl⟩
        exact ⟨sound ha, (ih _).mp ht⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨b, exhaustive b, bs, (ih _).mpr rfl, rfl, rfl⟩

private theorem length_join (as : List Block) (tails : List (List Block)) :
    (as.flatMap fun a => tails.map (a :: ·)).length = as.length * tails.length := by
  induction as with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem body_count (cs : List (List Nat)) :
    (bodies cs).length = (cs.map (fun c => choices c.length)).prod := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [bodies, length_join, layout_count, ih]; rfl

theorem distinct_bodies (cs : List (List Nat)) : (bodies cs).Nodup := by
  induction cs with
  | nil => simp [bodies]
  | cons c cs ih =>
    rw [bodies]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro b _
      exact List.pairwise_map.mpr (ih.imp fun h eq => h (List.cons.inj eq).2)
    · apply (distinct_layouts c).imp
      intro a b h x hx y hy eq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
      exact h (List.cons.inj eq).1

def tailsBelow : Nat → Nat
  | 0 => 0
  | n + 1 => tailsBelow n + 2 ^ n

theorem short_tails (width : Nat) : tailsBelow width + 1 = 2 ^ width := by
  induction width with
  | zero => rfl
  | succ w ih => simp only [tailsBelow, Nat.pow_succ]; omega

end ComputationReview.SatInputFibers
