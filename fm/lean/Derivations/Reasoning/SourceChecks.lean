namespace Reasoning.GradeTwo.SourceChecks

-- OWE-4825. Exponents live in Z/24; both pairs of indices are increasing.
def taoPhases : List (List Nat) :=
  [[0,0,0,0,0,0], [0,0,1,1,2,2], [0,1,0,2,2,1],
   [0,1,2,0,1,2], [0,2,2,1,0,1], [0,2,1,2,1,0]]

def tao (i j : Nat) := 8 * (taoPhases[i]!)[j]!

-- Circulants with first rows (1,1,i) and (1,1,-1). The bottom blocks
-- are B* and -A*. Negation adds 12, conjugation negates the exponent.
def blockExponent (i j : Nat) :=
  let circulant (last row col : Nat) := if (col + 3 - row) % 3 == 2 then last else 0
  let r := i % 3
  let c := j % 3
  if i < 3 then circulant (if j < 3 then 6 else 12) r c
  else if j < 3 then (24 - circulant 12 c r) % 24
  else (36 - circulant 6 c r) % 24

def pairs := (List.range 6).flatMap fun i =>
  ((List.range 6).filter (i < ·)).map (i, ·)

def exponents (matrix : Nat → Nat → Nat) := pairs.flatMap fun (i,j) =>
  pairs.map fun (k,l) => (matrix i k + matrix j l + 48 - matrix i l - matrix j k) % 24

def bins (matrix : Nat → Nat → Nat) (keys : List Nat) :=
  keys.map fun k => (exponents matrix).count k

set_option maxRecDepth 10000 in
theorem tao_spectrum :
    (exponents tao).length = 225 ∧ bins tao [0, 8, 16] = [45, 93, 87] := by decide

set_option maxRecDepth 10000 in
theorem two_circulant_spectrum :
    (exponents blockExponent).length = 225 ∧ bins blockExponent [0, 6, 12, 18] = [30, 60, 75, 60] := by decide

-- OWE-6342. A phase-free Pauli mask packs X below Z. Its generated F2
-- subgroup has cardinality 2^rank; a stabilizer commutes with every generator.
def span (generators : List Nat) := generators.foldl (fun acc g =>
  acc ++ acc.map (· ^^^ g)) [0]

def packed (chars : List Char) : Nat :=
  let bits (a b : Char) := chars.zipIdx.foldl (fun v (c,i) =>
    if c == a || c == b then v ||| (1 <<< i) else v) 0
  bits 'X' 'Y' ||| (bits 'Z' 'Y' <<< chars.length)

def parity (n bits : Nat) := ((List.range n).countP (fun i => bits.testBit i)) % 2
def commutes (n a b : Nat) := parity n ((a &&& (b >>> n)) ^^^ (b &&& (a >>> n))) == 0
def weight (n p : Nat) := (List.range n).countP fun i => (p ||| (p >>> n)).testBit i

def singleSite (n i : Nat) := [1 <<< i, 1 <<< (n+i), (1 <<< i) ||| (1 <<< (n+i))]
def lighter (n distance : Nat) :=
  let one := (List.range n).flatMap (singleSite n)
  if distance == 2 then one else
    one ++ ((List.range n).flatMap fun i => ((List.range n).filter (i < ·)).flatMap fun j =>
      (singleSite n i).flatMap fun a => (singleSite n j).map (a ^^^ ·))

def codeCheck (words : List (List Char)) (n distance : Nat) (logical : List Char) :=
  let gs := words.map packed
  let group := span gs
  let logicalAt := fun p => gs.all (commutes n p) && !group.contains p
  words.all (fun w => w.length == n) && gs.all (fun g => gs.all (commutes n g)) &&
    logicalAt (packed logical) && weight n (packed logical) == distance &&
    !(lighter n distance).any logicalAt

def fiveQubit := [['X','Z','Z','X','I'], ['I','X','Z','Z','X'], ['X','I','X','Z','Z'], ['Z','X','I','X','Z']]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem fiveQubit_certificate :
    codeCheck fiveQubit 5 3 ['X','Y','X','I','I'] = true ∧
    ((span (fiveQubit.map packed)).eraseDups).length = 16 := by decide

def steane := [['I','I','I','X','X','X','X'], ['I','X','X','I','I','X','X'], ['X','I','X','I','X','I','X'], ['I','I','I','Z','Z','Z','Z'], ['I','Z','Z','I','I','Z','Z'], ['Z','I','Z','I','Z','I','Z']]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem steane_certificate :
    codeCheck steane 7 3 ['X','X','X','I','I','I','I'] = true ∧
    ((span (steane.map packed)).eraseDups).length = 64 := by decide

def shor := [['Z','Z','I','I','I','I','I','I','I'], ['I','Z','Z','I','I','I','I','I','I'], ['I','I','I','Z','Z','I','I','I','I'], ['I','I','I','I','Z','Z','I','I','I'], ['I','I','I','I','I','I','Z','Z','I'], ['I','I','I','I','I','I','I','Z','Z'], ['X','X','X','X','X','X','I','I','I'], ['I','I','I','X','X','X','X','X','X']]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem shor_certificate :
    codeCheck shor 9 3 ['X','X','X','I','I','I','I','I','I'] = true ∧
    ((span (shor.map packed)).eraseDups).length = 256 := by decide

def eightQubit := [['X','X','X','X','I','I','I','I'], ['I','I','I','I','X','X','X','X'], ['Z','Z','I','I','Z','Z','I','I'], ['I','I','Z','Z','I','I','Z','Z'], ['Z','I','Z','I','Z','I','Z','I']]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eightQubit_certificate :
    codeCheck eightQubit 8 2 ['Z','Z','I','I','I','I','I','I'] = true ∧
    ((span (eightQubit.map packed)).eraseDups).length = 32 := by decide


theorem shor_weight_two_stabilizer :
    weight 9 (packed ['Z','Z','I','I','I','I','I','I','I']) = 2 ∧ (span (shor.map packed)).contains (packed ['Z','Z','I','I','I','I','I','I','I']) := by decide

-- OWE-6343. Each row is a bitset of neighbours. Taking its outside
-- columns gives the labelled cut block; its image size is exactly 2^rank.
structure CutWitness where
  left : List Nat
  right : List Nat
  subset : List Nat
  ranks : Nat × Nat

def cutImageSize (g subset : List Nat) :=
  let outside := (2^g.length-1) ^^^ (subset.foldl (fun bits i => bits ||| (1 <<< i)) 0)
  ((span (subset.map fun i => g[i]! &&& outside)).eraseDups).length

def cutWitnesses : List CutWitness := [
  ⟨[8, 12, 10, 7], [12, 12, 11, 7], [0, 1], (2,1)⟩, -- c024_base_17_neq
  ⟨[28, 28, 19, 3, 7], [28, 28, 3, 3, 3], [2, 3], (2,1)⟩, -- c024_base_18_neq
  ⟨[14, 25, 17, 19, 14], [10, 25, 16, 19, 14], [0, 4], (1,2)⟩, -- c024_base_19_neq
  ⟨[56, 12, 50, 19, 45, 21], [56, 12, 34, 19, 41, 21], [0, 4], (2,1)⟩, -- c024_base_20_neq
  ⟨[24, 60, 18, 3, 39, 18], [14, 53, 3, 49, 42, 26], [2, 5], (1,2)⟩, -- c024_base_21_neq
  ⟨[110, 97, 65, 17, 104, 83, 55], [40, 100, 74, 53, 40, 91, 38], [0, 4], (2,1)⟩, -- c024_base_22_neq
  ⟨[182, 129, 1, 64, 33, 81, 40, 3], [232, 60, 194, 195, 162, 19, 13, 29], [0, 2], (1,2)⟩, -- c024_base_23_neq
  ⟨[144, 24, 144, 226, 231, 24, 24, 29], [194, 209, 248, 20, 78, 132, 151, 103], [0, 2], (1,2)⟩, -- c024_base_24_neq
  ⟨[406, 33, 17, 144, 13, 322, 416, 73, 97], [290, 413, 90, 310, 174, 345, 292, 18, 107], [1, 2, 4, 7, 8], (4,3)⟩, -- c024_base_25_neq
  ⟨[56, 396, 674, 67, 993, 341, 312, 22, 114, 20], [638, 685, 267, 103, 321, 203, 441, 354, 724, 259], [1, 5, 7, 9], (3,4)⟩, -- c024_base_26_neq
  ⟨[672, 148, 842, 356, 322, 777, 156, 67, 60, 37], [862, 269, 475, 663, 749, 400, 789, 828, 231, 217], [1, 3, 6, 8, 9], (4,5)⟩, -- c024_base_27_neq
  ⟨[388, 1844, 1163, 772, 66, 514, 528, 2565, 523, 2538, 6, 640], [2922, 2705, 2888, 3541, 3978, 3073, 3597, 3866, 3741, 3543, 3064, 2047], [4, 7], (2,1)⟩, -- c024_base_28_neq
  ⟨[1472, 8240, 3048, 4420, 4098, 1094, 8749, 1285, 8333, 2116, 8353, 516, 8216, 5442], [12744, 14504, 3528, 13687, 808, 14234, 12557, 9255, 14461, 9264, 10924, 13574, 2411, 4075], [3, 5, 7, 11, 12, 13], (6,5)⟩, -- c024_base_29_neq
  ⟨[17700, 168, 4209, 14338, 4964, 12695, 8340, 41570, 16433, 4240, 32769, 49160, 572, 232, 35073, 19584], [30988, 55636, 42403, 24433, 60714, 47324, 41642, 12132, 9375, 46280, 62364, 28859, 52779, 20469, 15387, 5750], [2, 3, 8, 11, 12, 13, 14], (7,6)⟩] -- c024_base_30_neq

set_option maxRecDepth 10000 in
theorem fourteen_labelled_separations :
    cutWitnesses.length = 14 ∧ cutWitnesses.all (fun w =>
      cutImageSize w.left w.subset == 2^w.ranks.1 &&
      cutImageSize w.right w.subset == 2^w.ranks.2 && w.ranks.1 != w.ranks.2) := by decide

-- OWE-6352. Counting incidences by triples and again by even ray degrees.
theorem odd_triples_cannot_have_even_degrees (k halfDegrees : Nat) :
    3*(2*k+1) ≠ 2*halfDegrees := by omega

/-- C4: an allowed exchange of the two wholes obstructs every readout
    invariant under that renaming. The caller supplies the exchange. -/
theorem exchanged_wholes {W Y : Type} (rename : W → W) (left right : W)
    (swap : rename left = right) (read : W → Y) (stable : ∀ w, read (rename w) = read w) :
    read left = read right := (stable left).symm.trans (congrArg read swap)

/-- C5: agreement on the caller does not imply equality of policies on
    the declared domain. A single other inscription with different outputs suffices. -/
theorem policies_separate_elsewhere {I Y : Type} (opaqueRead discardRead : I → Y)
    (caller other : I) (agree : opaqueRead caller = discardRead caller)
    (differ : opaqueRead other ≠ discardRead other) :
    opaqueRead caller = discardRead caller ∧ opaqueRead ≠ discardRead :=
  ⟨agree, fun eq => differ (congrFun eq other)⟩

end Reasoning.GradeTwo.SourceChecks
