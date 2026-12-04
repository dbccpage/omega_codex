set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

/-
Choice-free finite checks for checked archives, fibre midpoints, joint stops,
memory tables, distinguishing words, and report ranking.
Empty import closure.
The unshifted width-31 midpoint stays at the decoder-minimax result.
Report-only acceptance stays at the report floor.
The query budget stays at the depth-2 query fixture.
Named error enumerations and the large searches are not restated as checked identities.
-/

namespace ReportFibers

def compatible (rows : List (Nat × Nat)) : Bool :=
  rows.all fun p => rows.all fun q => p.fst != q.fst || p.snd == q.snd

def conflictScan (rows : List (Nat × Nat)) : Bool :=
  let rec go (seen : List (Nat × Nat)) : List (Nat × Nat) → Bool
    | [] => false
    | (k, v) :: rest =>
      if seen.any fun p => p.fst == k && p.snd != v then true
      else go (seen ++ [(k, v)]) rest
  go [] rows

def recallScan (rows : List (Nat × Nat)) (label value : Nat) : Bool :=
  let rec go (found : Bool) : List (Nat × Nat) → Bool
    | [] => found
    | (k, v) :: rest =>
      if k == label then
        if v != value then false else go true rest
      else go found rest
  go false rows

def recallSpec (rows : List (Nat × Nat)) (label value : Nat) : Bool :=
  rows.any (fun p => p.fst == label && p.snd == value) &&
    rows.all (fun p => p.fst != label || p.snd == value)

theorem archive_keep :
    compatible [(0, 1), (1, 2), (0, 1), (2, 3), (0, 1)] = true ∧
      conflictScan [(0, 1), (1, 2), (0, 1), (2, 3), (0, 1)] = false ∧
      ([(0, 1), (1, 2)] ++ [(0, 1), (2, 3), (0, 1)]).length = 5 := by
  decide

theorem archive_conflict :
    conflictScan [(0, 1), (0, 2)] = true ∧
      conflictScan [(0, 1), (0, 2)] = !compatible [(0, 1), (0, 2)] ∧
      compatible [(0, 1)] = true ∧ compatible [(0, 2)] = true ∧
      compatible ([(0, 1)] ++ [(0, 2)]) = false := by
  decide

theorem recall_local :
    let rows := [(0, 1), (1, 1), (1, 2)]
    recallScan rows 0 1 = true ∧ recallScan rows 0 2 = false ∧
      recallScan rows 1 1 = false ∧ recallScan rows 2 1 = false ∧
      recallScan ([] : List (Nat × Nat)) 0 1 = false ∧
      recallScan rows 0 1 = recallSpec rows 0 1 := by
  decide

def rowOf (code index : Nat) : Nat × Nat :=
  let bits := code >>> (2 * index)
  (bits &&& 1, (bits >>> 1) &&& 1)

def rowsOf (length code : Nat) : List (Nat × Nat) :=
  (List.range length).map (rowOf code)

def archiveBand : Bool :=
  (List.range 3).all fun length =>
    (List.range (4 ^ length)).all fun code =>
      let rows := rowsOf length code
      (List.range (length + 1)).all fun split =>
        let joined := rows.take split ++ rows.drop split
        (conflictScan joined == !compatible joined) &&
          (List.range 2).all fun label =>
            (List.range 2).all fun candidate =>
              recallScan joined label candidate == recallSpec joined label candidate

theorem archive_band : archiveBand = true ∧ 1 + 4 + 16 = 21 := by
  decide

def base : Int := Int.neg (Int.ofNat (1 <<< 150))

theorem shifted_midpoint :
    let low := base + 112
    let high := base + 143
    high - low = 31 ∧ low + high = 2 * base + 255 ∧
      ((4 : Int) - 4 = 0) ∧ low < high := by
  decide

def labelBounds (rows : List (Nat × Int)) (label : Nat) : Option (Int × Int) :=
  rows.foldl (fun acc p =>
    if p.fst != label then acc
    else
      match acc with
      | none => some (p.snd, p.snd)
      | some (lo, hi) => some (min lo p.snd, max hi p.snd)) none

def radiusOf (rows : List (Nat × Int)) : Int :=
  [0, 1].foldl (fun acc label =>
    match labelBounds rows label with
    | none => acc
    | some (lo, hi) => max acc (hi - lo)) 0

def twiceOf (rows : List (Nat × Int)) (label : Nat) : Option Int :=
  match labelBounds rows label with
  | none => none
  | some (lo, hi) => some (lo + hi)

theorem small_fiber_width :
    let rows : List (Nat × Int) := [(0, 1), (0, 4), (1, 8)]
    radiusOf rows = 3 ∧ twiceOf rows 0 = some 5 ∧ twiceOf rows 1 = some 16 ∧
      radiusOf ([] : List (Nat × Int)) = 0 ∧ twiceOf ([] : List (Nat × Int)) 0 = none := by
  decide

theorem forged_witness :
    let rows : List (Nat × Int) := [(0, 1), (0, 4), (1, 8)]
    ((rows.getD 0 (0, 0)).fst == (rows.getD 1 (0, 0)).fst) = true ∧
      ((rows.getD 0 (0, 0)).fst == (rows.getD 2 (0, 0)).fst) = false ∧
      (4 : Int) - 1 = 3 ∧ (3 = 4) = False ∧
      ((4 : Int) <= 1) = False := by
  decide

def digitRow (encoded index : Nat) : Nat × Int :=
  let digit := (encoded / (6 ^ index)) % 6
  (digit % 2, Int.ofNat (digit / 2) - 1)

def maxGap (rows : List (Nat × Int)) : Int :=
  rows.foldl (fun acc p =>
    rows.foldl (fun acc2 q =>
      if p.fst == q.fst then max acc2 (q.snd - p.snd) else acc2) acc) 0

def fiberBand : Bool :=
  (List.range 5).all fun count =>
    (List.range (6 ^ count)).all fun encoded =>
      let rows := (List.range count).map (digitRow encoded)
      radiusOf rows == maxGap rows

theorem fiber_band : fiberBand = true ∧ 1 + 6 + 36 + 216 + 1296 = 1555 := by
  decide

structure Obs where
  left : Nat
  right : Nat
  refused : Bool
deriving DecidableEq

inductive Scan where
  | outside (tick : Nat)
  | clear
  | refusal (tick : Nat)
  | repeat (first tick : Nat)
deriving DecidableEq

def carrierHas (xs : List Nat) (x : Nat) : Bool :=
  xs.any fun y => y == x

def inCarrier (left right : List Nat) (o : Obs) : Bool :=
  carrierHas left o.left && carrierHas right o.right

def earlierTick (seen : List (Nat × Nat × Nat)) (o : Obs) : Nat :=
  ((seen.filter (fun p => p.1 == o.left && p.2.1 == o.right)).headD (0, 0, 0)).2.2

def scanGo (left right : List Nat) (seen : List (Nat × Nat × Nat)) (tick : Nat) :
    List Obs → Scan
  | [] => Scan.clear
  | o :: rest =>
    if !inCarrier left right o then Scan.outside tick
    else if o.refused then Scan.refusal tick
    else if seen.any (fun p => p.1 == o.left && p.2.1 == o.right) then
      Scan.repeat (earlierTick seen o) tick
    else scanGo left right (seen ++ [(o.left, o.right, tick)]) (tick + 1) rest

def scan (left right : List Nat) (obs : List Obs) : Scan :=
  scanGo left right [] 0 obs

def prefixOk (left right : List Nat) (obs : List Obs) (tick : Nat) : Bool :=
  let pref := obs.take tick
  pref.length == tick &&
    (pref.zipIdx).all fun p =>
      let e := p.fst
      inCarrier left right e && !e.refused &&
        (pref.take p.snd).all fun q => q.left != e.left || q.right != e.right

def atTick (obs : List Obs) (tick : Nat) : Option Obs :=
  (obs.drop tick).head?

def verify (left right : List Nat) (obs : List Obs) : Scan → Bool
  | Scan.refusal tick =>
    match atTick obs tick with
    | none => false
    | some current =>
      current.refused && inCarrier left right current && prefixOk left right obs tick
  | Scan.repeat first tick =>
    match atTick obs tick, atTick obs first with
    | some current, some earlier =>
      !current.refused && decide (first < tick) &&
        earlier.left == current.left && earlier.right == current.right &&
        inCarrier left right current && prefixOk left right obs tick
    | _, _ => false
  | _ => false

def pairAt (tick width height : Nat) : Obs :=
  { left := tick % width, right := (tick / width) % height, refused := false }

def seqN (n width height : Nat) : List Obs :=
  (List.range n).map (pairAt · width height)

def productOk : Bool :=
  (List.range 6).all fun w0 =>
    (List.range 6).all fun h0 =>
      let width := w0 + 1
      let height := h0 + 1
      let limit := width * height
      let left := List.range width
      let right := List.range height
      let full := seqN (limit + 1) width height
      scan left right (seqN limit width height) == Scan.clear &&
        scan left right full == Scan.repeat 0 limit &&
        verify left right full (Scan.repeat 0 limit)

theorem product_ceiling : productOk = true ∧ 6 * 6 = 36 := by
  decide

def stopA : List Obs :=
  [⟨0, 0, false⟩, ⟨0, 0, false⟩, ⟨0, 0, true⟩]

def stopBad : List Obs :=
  [⟨0, 1, false⟩, ⟨2, 0, true⟩]

def stopTied : List Obs :=
  [⟨0, 1, false⟩, ⟨0, 1, true⟩]

theorem forged_stops :
    let carrier := [0, 1]
    scan carrier carrier stopA = Scan.repeat 0 1 ∧
      verify carrier carrier stopA (Scan.refusal 2) = false ∧
      verify carrier carrier stopA (Scan.repeat 1 1) = false ∧
      verify carrier carrier stopA (Scan.repeat 0 1) = true ∧
      verify carrier carrier stopA (Scan.refusal 100) = false ∧
      scan carrier carrier [] = Scan.clear ∧
      scan carrier carrier stopBad = Scan.outside 1 ∧
      verify carrier carrier stopBad (Scan.refusal 1) = false ∧
      scan [0] carrier stopTied = Scan.refusal 1 ∧
      verify [0] carrier stopTied (Scan.repeat 0 1) = false := by
  decide

def oneStep (enc : List Nat) (dec reports : List Bool) (world mem : List Nat) : Bool :=
  (List.range reports.length).all fun s =>
    let m := enc.getD s 9
    dec.getD m false == reports.getD s false &&
      enc.getD (world.getD s 9) 9 == mem.getD m 9

theorem memory_reverse_ok :
    let reports := [false, false, true, true]
    let enc := [0, 2, 1, 3]
    let dec := [false, true, false, true]
    let ident := [0, 1, 2, 3]
    oneStep enc dec reports ident ident = true ∧
      oneStep enc dec reports enc enc = true := by
  decide

theorem memory_swap_mismatch :
    let enc := [0, 0, 1, 1]
    let world := [0, 2, 1, 3]
    let mem := [0, 1]
    enc.getD (world.getD 1 9) 9 = 1 ∧ mem.getD (enc.getD 1 9) 9 = 0 ∧
      (enc.getD (world.getD 1 9) 9 == mem.getD (enc.getD 1 9) 9) = false := by
  decide

theorem memory_shape :
    ((false == true) = false) ∧ ((1 < 1) = false) ∧
      (([0, 2] : List Nat).length == 1) = false ∧
      (([] : List Nat).length == 0) = true ∧
      (([0] : List Nat).length == 1) = true := by
  decide

def mapAt (i : Nat) : List Nat :=
  [i / 2, i % 2]

def contractOk (report encode decode world memory : List Nat) : Bool :=
  encode.length == report.length && decode.length == 2 && world.length == 2 &&
    memory.length == 2 && encode.all (fun s => s < 2) &&
    (List.range 2).all fun state =>
      decode.getD (encode.getD state 9) 9 == report.getD state 9 &&
        encode.getD (world.getD state 9) 9 == memory.getD (encode.getD state 9) 9

def agreesPrefix (report encode decode world memory : List Nat) : Bool :=
  (List.range 2).all fun initial =>
    let rec step : Nat → Nat → Nat → Bool
      | 0, state, stored =>
        encode.getD state 9 == stored && report.getD state 9 == decode.getD stored 9
      | n + 1, state, stored =>
        encode.getD state 9 == stored && report.getD state 9 == decode.getD stored 9 &&
          step n (world.getD state 9) (memory.getD stored 9)
    step 4 initial (encode.getD initial 9)

def twoStateBand : Bool :=
  (List.range 4).all fun ei =>
    (List.range 4).all fun ri =>
      (List.range 4).all fun di =>
        (List.range 4).all fun wi =>
          (List.range 4).all fun mi =>
            let encode := mapAt ei
            let report := mapAt ri
            let decode := mapAt di
            let world := mapAt wi
            let memory := mapAt mi
            contractOk report encode decode world memory ==
              agreesPrefix report encode decode world memory

theorem two_state_band : twoStateBand = true ∧ 4 ^ 5 = 1024 := by
  decide

def applyWord (updates : List (List Nat)) (start : Nat) : List Nat → Nat
  | [] => start
  | a :: rest => applyWord updates ((updates.getD a []).getD start start) rest

def separated (reports : List Nat) (updates : List (List Nat)) (l r : Nat) (word : List Nat) : Bool :=
  reports.getD (applyWord updates l word) 9 != reports.getD (applyWord updates r word) 9

theorem short_later_action :
    let reports := [0, 0, 0, 1]
    let updates := [[2, 1, 3, 3], [3, 1, 2, 3]]
    separated reports updates 0 1 [] = false ∧
      separated reports updates 0 1 [0] = false ∧
      separated reports updates 0 1 [1] = true := by
  decide

theorem word_order :
    let reports := [0, 0, 0, 1]
    let updates := [[1, 1, 3, 3], [0, 2, 2, 3]]
    separated reports updates 0 1 [] = false ∧
      separated reports updates 0 1 [0] = false ∧
      separated reports updates 0 1 [1] = false ∧
      separated reports updates 0 1 [1, 0] = true := by
  decide

theorem empty_word_and_cycle :
    separated [0, 1] [] 0 1 [] = true ∧
      separated [0, 0] [[1, 0]] 0 1 [] = false ∧
      separated [0, 0] [[1, 0]] 0 1 [0] = false ∧
      separated [0, 0] [[1, 0]] 0 1 [0, 0] = false ∧
      applyWord [[1, 0]] 0 [0, 0] = 0 ∧
      applyWord [[1, 0]] 1 [0, 0] = 1 := by
  decide

def validRow (n : Nat) (row : List Nat) : Bool :=
  row.length == n && row.all (fun s => s < n)

theorem invalid_rows :
    validRow 2 [2, 0] = false ∧ validRow 2 [1, 0] = true ∧
      (2 < ([0, 1] : List Nat).length) = false ∧
      validRow 0 ([] : List Nat) = true ∧
      validRow 3 [0, 2, 0] = true ∧ validRow 3 ([] : List Nat) = false ∧
      validRow 1 [1] = false := by
  decide

def imageSplit (reports row : List Nat) : Bool :=
  (List.range reports.length).any fun right =>
    (List.range right).any fun left =>
      reports.getD left 9 == reports.getD right 9 &&
        reports.getD (row.getD left 9) 9 != reports.getD (row.getD right 9) 9

theorem fiber_collision :
    imageSplit [0, 0, 1] [1, 2, 2] = true ∧
      imageSplit ([] : List Nat) ([] : List Nat) = false ∧
      imageSplit [1, 1] [0, 1] = false ∧
      imageSplit [0, 0, 1] [0, 2, 0] = true := by
  decide

theorem search_numerals :
    8 * 27 * 27 = 5832 ∧ 4 ^ 5 * 32 = 32768 ∧ 2 ^ 9 = 512 ∧ 3 ^ 4 = 81 := by
  decide

def rank6 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 0
  | _ => 0

theorem longest_ranks :
    rank6 0 = 0 ∧ rank6 1 = 0 ∧ rank6 2 = rank6 1 + 1 ∧
      rank6 3 = max (rank6 2 + 1) (rank6 0 + 1) ∧
      rank6 4 = rank6 3 + 1 ∧ rank6 5 = 0 ∧
      rank6 1 < rank6 2 ∧ rank6 2 < rank6 3 ∧
      rank6 0 < rank6 3 ∧ rank6 3 < rank6 4 := by
  decide

def edge3 (a b : Nat) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 0)

theorem pair_and_cycle :
    edge3 0 1 = true ∧ edge3 1 2 = true ∧ edge3 2 0 = true ∧
      edge3 0 2 = false ∧ edge3 2 1 = false ∧ edge3 1 0 = false ∧
      ((0 : Nat) < 1 ∧ 1 < 2) ∧
      (!edge3 0 2 && !edge3 2 1 && !edge3 1 0) = true := by
  decide

theorem trace_collision :
    (([0, 1, 0].getD 0 9) == ([0, 1, 0].getD 2 9)) = true ∧
      (0 < 2) = true ∧
      (([0, 1, 0].getD 0 9) == ([0, 1, 0].getD 1 9)) = false ∧
      (2 < 0) = false ∧
      (([0, 1, 0].drop 100).head? = none) ∧
      ((0 : Nat) < 1) = true ∧ ((1 : Nat) < 1) = false := by
  decide

def windowOf (count hold attempt : Nat) : List Nat :=
  List.replicate (hold + 1) (min (attempt + 1) (count - 1))

def runHold (count hold attempts : Nat) : Option (Nat × Nat × Bool × Bool) :=
  let rec go2 (prior tick attempt fuel : Nat) : Option (Nat × Nat × Bool × Bool) :=
    match fuel with
    | 0 => none
    | n + 1 =>
      if attempt >= attempts then none
      else
        let w := windowOf count hold attempt
        match w with
        | [] => none
        | candidate :: samples =>
          let decision := tick + w.length
          let improves := candidate > prior
          let stable := samples.all fun r => r == candidate
          if !improves || !stable then some (attempt, decision, improves, stable)
          else go2 candidate decision (attempt + 1) n
  go2 0 0 0 (attempts + 1)

def serialOk : Bool :=
  (List.range 8).all fun c0 =>
    let count := c0 + 1
    (List.range 7).all fun hold =>
      runHold count hold (count - 1) == none &&
        runHold count hold count == some (count - 1, count * (hold + 1), false, true)

theorem serial_deadline : serialOk = true ∧ 8 * 7 = 56 := by
  decide

inductive HoldOut where
  | ok
  | refused (attempt decision : Nat) (improves stable : Bool)
  | invalid (attempt : Nat)
  | unknown (tick : Nat)
deriving DecidableEq

def firstUnknown (tick : Nat) (samples : List Nat) : Option Nat :=
  (samples.zipIdx).foldl (fun acc p =>
    match acc with
    | some _ => acc
    | none => if p.fst >= 3 then some (tick + p.snd + 2) else none) none

def evalWindows (hold : Nat) (windows : List (List Nat)) : HoldOut :=
  let rec go (prior tick attempt : Nat) : List (List Nat) → HoldOut
    | [] => HoldOut.ok
    | w :: rest =>
      match w with
      | [] => HoldOut.invalid attempt
      | candidate :: samples =>
        if samples.length > hold then HoldOut.invalid attempt
        else if candidate >= 3 then HoldOut.unknown (tick + 1)
        else
          match firstUnknown tick samples with
          | some t => HoldOut.unknown t
          | none =>
            let decision := tick + w.length
            let improves := candidate > prior
            let stable := samples.all fun r => r == candidate
            if !improves || !stable then HoldOut.refused attempt decision improves stable
            else go candidate decision (attempt + 1) rest
  go 0 0 0 windows

theorem hold_cases :
    evalWindows 2 [[2, 1, 2]] = HoldOut.refused 0 3 true false ∧
      evalWindows 2 [[1], [2, 2]] = HoldOut.ok ∧
      evalWindows 2 [[]] = HoldOut.invalid 0 ∧
      evalWindows 0 [[1, 1]] = HoldOut.invalid 0 ∧
      evalWindows 2 [[2, 3, 2]] = HoldOut.unknown 2 := by
  decide

structure Step where
  report : Nat
  remaining : Nat
  charged : Bool
deriving DecidableEq

def runMixed (priorReport priorBudget free : Nat) (steps : List Step) : Option (Nat × Nat) :=
  let rec go (priorR priorB free i : Nat) : List Step → Option (Nat × Nat)
    | [] => none
    | s :: rest =>
      if s.report >= 8 then some (i + 1, 3)
      else
        let improves := s.report > priorR
        let within := if s.charged then s.remaining < priorB else s.remaining <= priorB && free > 0
        if improves && within then
          go s.report s.remaining (if s.charged then free else free - 1) (i + 1) rest
        else
          let reason :=
            if !improves && within then 0
            else if improves && !within then 1
            else 2
          some (i, reason)
  go priorReport priorBudget free 0 steps

def capSteps (count budget free : Nat) : List Step :=
  let cap := min (count - 1) (budget + free)
  (List.range (cap + 1)).map fun i =>
    { report := min (i + 1) cap
      remaining := budget - min budget (i + 1)
      charged := i < budget }

def mixedBand : Bool :=
  (List.range 6).all fun c0 =>
    let count := c0 + 1
    (List.range 6).all fun budget =>
      (List.range 6).all fun free =>
        let steps := capSteps count budget free
        let cap := min (count - 1) (budget + free)
        runMixed 0 budget free (steps.take cap) == none &&
          match runMixed 0 budget free steps with
          | some pair => pair.fst == cap
          | none => false

theorem mixed_band : mixedBand = true ∧ 6 * 6 * 6 = 216 := by
  decide

theorem mixed_examples :
    let steps : List Step := [⟨1, 1, false⟩, ⟨2, 0, true⟩, ⟨3, 0, false⟩]
    runMixed 0 1 2 steps = none ∧
      runMixed 0 1 1 steps = some (2, 1) ∧
      runMixed 0 0 1 [⟨1, 1, false⟩] = some (0, 1) ∧
      runMixed 0 40 40 [⟨1, 40, false⟩] = none := by
  decide

def boundSteps (count initial : Nat) : List (Nat × Nat) :=
  let bound := min (count - 1) initial
  (List.range (bound + 2)).map fun tick =>
    (min tick bound, initial - min tick bound)

def admissionBound : Bool :=
  (List.range 8).all fun c0 =>
    let count := c0 + 1
    (List.range 9).all fun initial =>
      let snaps := boundSteps count initial
      let bound := min (count - 1) initial
      let pref := (snaps.take (bound + 1)).tail.map fun p =>
        Step.mk p.fst p.snd true
      let full := snaps.tail.map fun p => Step.mk p.fst p.snd true
      let startBudget := (snaps.headD (0, 0)).snd
      runMixed 0 startBudget 0 pref == none &&
        runMixed 0 startBudget 0 full == some (bound, 2)

theorem admission_bound : admissionBound = true ∧ 8 * 9 = 72 := by
  decide

def known2 (r : Nat) : Bool :=
  r < 2

theorem admission_split :
    runMixed 0 0 0 [⟨1, 0, true⟩] = some (0, 1) ∧
      runMixed 0 0 0 [⟨1, 1, true⟩] = some (0, 1) ∧
      runMixed 1 1 0 [⟨0, 0, true⟩] = some (0, 0) ∧
      known2 0 = true ∧ known2 1 = true ∧ known2 2 = false := by
  decide

def groundedRow (x y : Nat) : Bool :=
  x == 1 && y != 1

theorem grounded_order :
    groundedRow 0 0 = false ∧ groundedRow 1 1 = false ∧ groundedRow 2 2 = false ∧
      groundedRow 1 0 = true ∧ groundedRow 1 2 = true ∧
      groundedRow 0 1 = false ∧ groundedRow 2 1 = false ∧
      groundedRow 0 0 == groundedRow 2 2 ∧
      groundedRow 0 1 == groundedRow 2 1 ∧
      ((List.range 3).all fun a =>
        (List.range 3).all fun b =>
          (List.range 3).all fun c =>
            !groundedRow a b || !groundedRow b c || groundedRow a c) = true ∧
      (groundedRow 2 1 == groundedRow 0 1) = true ∧
      groundedRow 0 0 = false := by
  decide

theorem repeat_step :
    (decide (1 > 0) = true) ∧ (decide (0 > 1) = false) ∧
      (([false, true].getD 1 false) = true) ∧
      (([false, false].getD 0 false) = false) ∧
      (decide (([] : List Bool).length = 0) = true) := by
  decide

end ReportFibers
