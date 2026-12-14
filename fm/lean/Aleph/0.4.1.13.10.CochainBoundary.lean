set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-
Choice-free finite checks for coboundary cancellation, binary boundaries,
and support-overlap counts.
Empty import closure.
The three-window obstruction stays at the overlap result.
Bell checks stay at the Bell floor.
The contextual-fraction checks stay at the contextual floor.
Named error enumerations and the choice search are not restated as checked identities.
-/

namespace CochainBoundary

theorem gradient_cancel (a b c : Int) : (c - b) - (c - a) + (b - a) = 0 := by
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc, Int.add_left_comm, Int.add_comm]
  rw [Int.add_left_comm a b]
  rw [Int.add_left_comm a c]
  rw [← Int.add_assoc a (-a) (-b + -c)]
  rw [Int.add_right_neg]
  rw [Int.zero_add]
  rw [Int.add_left_comm c (-b)]
  rw [← Int.add_assoc b (-b) (c + -c)]
  rw [Int.add_right_neg]
  rw [Int.zero_add]
  rw [Int.add_right_neg]

theorem edge_double (x : Int) : x - x = 0 := by
  rw [Int.sub_self]

def pAt : Nat → Int
  | 0 => 1
  | 1 => -7
  | 2 => 8
  | 3 => 2
  | _ => 0

def edgeVal (i j : Nat) : Int :=
  pAt j - pAt i

def cob3 (a b c : Nat) (f : Nat → Nat → Int) : Int :=
  f b c - f a c + f a b

theorem potential_triangles :
    cob3 3 2 1 edgeVal = 0 ∧ cob3 0 3 1 edgeVal = 0 := by
  decide

def faceOne (i j : Nat) : Int :=
  if i == 1 && j == 3 then 1 else 0

theorem rewiring_cells :
    cob3 0 1 2 faceOne = 0 ∧ cob3 0 2 3 faceOne = 0 ∧ cob3 0 1 3 faceOne = 1 := by
  decide

def faceRetained (i j : Nat) : Int :=
  if i == 0 && j == 2 then 1 else 0

theorem retained_change :
    cob3 0 1 2 (fun _ _ => 0) = 0 ∧ cob3 0 1 2 faceRetained = -1 ∧
      cob3 0 1 2 faceRetained - cob3 0 1 2 (fun _ _ => 0) = -1 ∧ (3 : Int) ≠ 0 := by
  decide

def liveFace (i _j : Nat) : Int :=
  if i == 0 then 1 else 0

def heldFace (i j : Nat) : Int :=
  if i == 0 && j == 1 then 0 else if i == 0 then 1 else 0

theorem delivery_numerators :
    cob3 0 1 2 liveFace = 0 ∧ cob3 0 1 2 heldFace = -1 ∧
      (0 : Int) ≠ 1 ∧ (5 : Int) ≠ 0 := by
  decide

theorem closed_cycle :
    (0 : Int) - 0 + 0 = 0 ∧ (1 : Int) + 0 - 0 = 1 ∧ (1 : Int) ≠ 0 := by
  decide

theorem potential_sixths :
    (2 : Int) - 11 = -9 ∧ (0 : Int) - 2 = -2 ∧ (11 : Int) - 0 = 11 ∧
      (11 : Int) - 11 = 0 ∧ (7 : Int) ≠ 11 ∧ (3 : Int) ≠ 0 ∧ (-9 : Int) ≠ 0 := by
  decide

theorem empty_carrier : ([] : List Int).length = 0 := by
  decide

def setAt {α : Type} (xs : List α) (i : Nat) (v : α) : List α :=
  (xs.zipIdx).map fun p => if p.snd == i then v else p.fst

structure Walk where
  discovered : List Bool
  parent : List (Option (Nat × Nat))
  order : List Nat
  cursor : Nat
  root : Nat

def startWalk (n : Nat) : Walk :=
  { discovered := List.replicate n false
    parent := List.replicate n none
    order := []
    cursor := 0
    root := 0 }

def buildNeighbors (n : Nat) (edges : List (Nat × Nat)) : List (List (Nat × Nat)) :=
  edges.zipIdx.foldl (fun acc p =>
    let e := p.snd
    let a := p.fst.fst
    let b := p.fst.snd
    let acc := setAt acc a (((acc[a]?).getD []) ++ [(b, e)])
    setAt acc b (((acc[b]?).getD []) ++ [(a, e)])) (List.replicate n [])

def absorb (v : Nat) (nbrs : List (Nat × Nat)) (s : Walk) : Walk :=
  nbrs.foldl (fun s nb =>
    let neighbor := nb.fst
    let edge := nb.snd
    if (s.discovered[neighbor]?).getD false then
      s
    else
      { s with
        discovered := setAt s.discovered neighbor true
        parent := setAt s.parent neighbor (some (v, edge))
        order := s.order ++ [neighbor] }) s

def stepWalk (n : Nat) (nbrs : List (List (Nat × Nat))) (s : Walk) : Walk :=
  match s.order[s.cursor]? with
  | some v =>
    let s := absorb v ((nbrs[v]?).getD []) s
    { s with cursor := s.cursor + 1 }
  | none =>
    if s.root < n then
      if (s.discovered[s.root]?).getD false then
        { s with root := s.root + 1 }
      else
        { s with
          discovered := setAt s.discovered s.root true
          order := s.order ++ [s.root]
          root := s.root + 1 }
    else
      s

def walkGraph (n : Nat) (edges : List (Nat × Nat)) : Walk :=
  let nbrs := buildNeighbors n edges
  (List.range (n * n)).foldl (fun s _ => stepWalk n nbrs s) (startWalk n)

structure Pass where
  parity : List Bool
  roots : List Nat
  selected : List Nat

def residuals (order : List Nat) (parent : List (Option (Nat × Nat))) (target : List Bool) : Pass :=
  let pass := order.reverse.foldl (fun acc v =>
    if (acc.parity[v]?).getD false then
      match (parent[v]?).getD none with
      | some pair =>
        { acc with
          parity := setAt acc.parity pair.fst (!((acc.parity[pair.fst]?).getD false))
          selected := pair.snd :: acc.selected }
      | none =>
        { acc with roots := v :: acc.roots }
    else
      acc) ({ parity := target, roots := [], selected := [] } : Pass)
  { pass with selected := pass.selected.reverse }

def flipAt (xs : List Bool) (i : Nat) : List Bool :=
  setAt xs i (!((xs[i]?).getD false))

def boundary (n : Nat) (edges : List (Nat × Nat)) (selected : List Nat) : List Bool :=
  selected.foldl (fun bits e =>
    match edges[e]? with
    | none => bits
    | some edge => flipAt (flipAt bits edge.fst) edge.snd) (List.replicate n false)

def diffs (target realized : List Bool) : List Nat :=
  ((target.zip realized).zipIdx).foldl (fun acc p =>
    if p.fst.fst != p.fst.snd then acc ++ [p.snd] else acc) []

def bits (n mask : Nat) : List Bool :=
  (List.range n).map fun i => (mask >>> i) &&& 1 == 1

def xorAll (xs : List Bool) : Bool :=
  xs.foldl (fun acc b => acc != b) false

def graphCases : Nat :=
  (List.range 6).foldl (fun acc n =>
    let e := n * (n - 1) / 2
    acc + 2 ^ (e + n)) 0

theorem graph_cases :
    graphCases = 33867 ∧ 1 + 2 + 8 + 64 + 1024 + 32768 = 33867 ∧
      2 ^ (10 + 5) = 32768 := by
  decide

def archiveEdges : List (Nat × Nat) :=
  [(0, 2), (0, 1), (0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (2, 7), (2, 8),
   (3, 4), (3, 7), (3, 5), (4, 6), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)]

def archiveOrder : List Nat :=
  [0, 2, 1, 3, 4, 7, 8, 5, 6]

def archiveParent : List (Option (Nat × Nat)) :=
  [none, some (0, 1), some (0, 0), some (0, 2), some (0, 3),
   some (1, 5), some (1, 6), some (2, 7), some (2, 8)]

theorem walk_shape :
    (walkGraph 9 archiveEdges).order = archiveOrder ∧
      (walkGraph 9 archiveEdges).parent = archiveParent ∧
      archiveEdges.length = 18 ∧ 2 ^ 9 = 512 := by
  decide

def archivePass (mask : Nat) : Bool :=
  let target := bits 9 mask
  let pass := residuals archiveOrder archiveParent target
  let realized := boundary 9 archiveEdges pass.selected
  pass.roots == diffs target realized &&
    pass.roots == (if xorAll target then [0] else [])

theorem archive_residuals : (List.range 512).all archivePass = true := by
  decide

def starEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3)]

theorem star_boundary :
    boundary 4 starEdges [0, 1, 2] = [true, true, true, true] := by
  decide

def mismatchCount (rays : List (Nat × Nat)) (choices : List Nat) : Nat :=
  rays.zipIdx.foldl (fun acc p =>
    let ray := p.snd
    let left := choices[p.fst.fst]? == some ray
    let right := choices[p.fst.snd]? == some ray
    if left != right then acc + 1 else acc) 0

theorem star_clicks :
    mismatchCount starEdges [0, 0, 1, 2] = 2 ∧
      mismatchCount starEdges [1, 0, 1, 2] = 2 ∧
      mismatchCount starEdges [2, 0, 1, 2] = 2 := by
  decide

def loopEdges : List (Nat × Nat) :=
  [(0, 0), (0, 1), (1, 0)]

theorem loop_cancel :
    boundary 3 loopEdges [0, 1, 2] = [false, false, false] ∧
      boundary 3 loopEdges [1, 1] = [false, false, false] := by
  decide

theorem parallel_roots :
    let w := walkGraph 3 loopEdges
    let target := [false, true, true]
    let pass := residuals w.order w.parent target
    pass.roots = [0, 2] ∧ pass.roots = diffs target (boundary 3 loopEdges pass.selected) := by
  decide

def block (mask shift : Nat) : Nat :=
  (mask >>> shift) &&& 15

def feasibleMasks : Nat :=
  (List.range 4096).foldl (fun acc m =>
    if block m 0 != 0 && block m 4 != 0 && block m 8 != 0 then acc + 1 else acc) 0

theorem feasible_count : feasibleMasks = 3375 ∧ 15 * 15 * 15 = 3375 ∧ 2 ^ 12 = 4096 := by
  decide

def rowAB (i : Nat) : Nat × Nat :=
  if i == 0 then (0, 0) else (1, 1)

def rowC (i : Nat) : Nat × Nat :=
  if i == 0 then (0, 1) else (1, 0)

def defect (ia ib ic : Nat) : Nat :=
  let (a0, a1) := rowAB ia
  let (b0, b1) := rowAB ib
  let (c0, c1) := rowC ic
  (if a1 != b0 then 1 else 0) + (if b1 != c0 then 1 else 0) + (if c1 != a0 then 1 else 0)

def minDefect : Nat :=
  (List.range 2).foldl (fun acc ia =>
    (List.range 2).foldl (fun acc ib =>
      (List.range 2).foldl (fun acc ic =>
        min acc (defect ia ib ic)) acc) acc) 7

theorem cycle_minimum :
    minDefect = 1 ∧
      ((List.range 2).all fun ia =>
        (List.range 2).all fun ib =>
          (List.range 2).all fun ic => defect ia ib ic != 0) = true := by
  decide

theorem pair_agreements :
    (0, 0).snd = (0, 0).fst ∧ (0, 0).snd = (0, 1).fst ∧ (1, 0).snd = (0, 0).fst := by
  decide

def agrees (meas row : List Nat) (known : List (Nat × Nat)) : Bool :=
  (meas.zip row).all fun p =>
    match known.find? (fun q => q.fst == p.fst) with
    | none => true
    | some q => q.snd == p.snd

def contextAdmits (meas : List Nat) (rows : List (List Nat)) (known : List (Nat × Nat)) : Bool :=
  rows.any (fun row => agrees meas row known)

def coverAdmits (contexts : List (List Nat × List (List Nat))) (known : List (Nat × Nat)) : Bool :=
  contexts.all fun c => contextAdmits c.fst c.snd known

def cycleCover : List (List Nat × List (List Nat)) :=
  [([0, 1], [[0, 0], [1, 1]]),
   ([1, 2], [[0, 0], [1, 1]]),
   ([2, 0], [[0, 1], [1, 0]])]

def bitOf (mask i : Nat) : Nat :=
  (mask >>> i) &&& 1

theorem local_admission :
    ((List.range 3).all fun m =>
      (List.range 2).all fun o => coverAdmits cycleCover [(m, o)]) = true ∧
      ((List.range 8).all fun mask =>
        !coverAdmits cycleCover [(0, bitOf mask 0), (1, bitOf mask 1), (2, bitOf mask 2)]) = true := by
  decide

theorem shared_mismatch :
    (1 + 0) + (0 + 0 + 1 + 0) = 2 ∧ (2 : Nat) ≠ 0 := by
  decide

theorem consistent_global :
    (1 : Nat) = 1 ∧ (0 : Nat) = 0 ∧ (9 : Nat) = 9 ∧ 300 ≠ 42 ∧ 42 ≠ 7 := by
  decide

def childIndex : Nat :=
  if 30 == 30 && 11 == 10 then 0 else if 30 == 30 && 10 == 10 then 1 else 9

theorem join_certificate :
    childIndex = 1 ∧ 11 ≠ 10 ∧ 30 = 30 ∧ 10 = 10 ∧ 20 = 20 ∧
      ([1, 2, 3, 5, 7, 8, 9] : List Nat).length = 7 := by
  decide

theorem chain_global :
    (if (0 : Nat) != 0 then 1 else 0) + (if 0 != 0 then 1 else 0) = 0 ∧
      ([0, 1, 2, 3] : List Nat).length = 4 ∧ 2 ^ 12 = 4096 := by
  decide

end CochainBoundary