import Computation.TagColouring

namespace ComputationReview.EdgeReports

open OmegaCodex.Computation.TagColouring

/-- The first vertex is supplied separately. Report the change along each consecutive edge. -/
def report (first : Bool) : List Bool → List Bool
  | [] => []
  | next :: rest => (first ^^ next) :: report next rest

def recover (first : Bool) : List Bool → List Bool
  | [] => []
  | d :: ds => let next := first ^^ d; next :: recover next ds

theorem report_recover (first : Bool) (ds : List Bool) :
    report first (recover first ds) = ds := by
  induction ds generalizing first with
  | nil => rfl
  | cons d ds ih => cases first <;> cases d <;> simp [recover, report, ih]

theorem recover_report (first : Bool) (rest : List Bool) :
    recover first (report first rest) = rest := by
  induction rest generalizing first with
  | nil => rfl
  | cons next rest ih => cases first <;> cases next <;> simp [recover, report, ih]

theorem one_lift_per_root (first : Bool) (ds : List Bool) :
    ∃ rest, report first rest = ds ∧ ∀ other, report first other = ds → other = rest := by
  refine ⟨recover first ds, report_recover _ _, fun other h => ?_⟩
  rw [← h, recover_report]

def parity : List Bool → Bool
  | [] => false
  | d :: ds => d ^^ parity ds

def lastBit (first : Bool) : List Bool → Bool
  | [] => first
  | x :: xs => lastBit x xs

theorem closing_bit (first : Bool) (rest : List Bool) :
    (lastBit first rest ^^ first) = parity (report first rest) := by
  induction rest generalizing first with
  | nil => cases first <;> rfl
  | cons x xs ih =>
    simp only [report, lastBit, parity, ← ih x]
    cases first <;> cases x <;> cases lastBit _ xs <;> rfl

theorem cycle_lift (first close : Bool) (ds : List Bool) :
    (∃ rest, report first rest = ds ∧ (lastBit first rest ^^ first) = close) ↔
      parity ds = close := by
  constructor
  · rintro ⟨rest, h, hc⟩
    rwa [closing_bit, h] at hc
  · intro h
    exact ⟨recover first ds, report_recover _ _, by rwa [closing_bit, report_recover]⟩

abbrev Edges := List (Nat × Nat)

def path4 : Edges := [(0,1), (1,2), (2,3)]

def edgeBits (es : Edges) (tags : List Bool) : List Bool :=
  es.map fun (u,v) => sw tags u ^^ sw tags v

def samples (es : Edges) := (allAssign 4).map (edgeBits es)

def cutHistogram (es : Edges) : List Nat :=
  let sizes := (allAssign 4).map fun tags => cutSize es (sw tags)
  (List.range 4).map sizes.count

theorem cut_histograms :
    cutHistogram path4 = [2,6,6,2] ∧ cutHistogram tri = [4,0,12,0] := by decide

def rawMoments (es : Edges) : Nat × Nat :=
  let sizes := (allAssign 4).map fun tags => cutSize es (sw tags)
  (sizes.sum, (sizes.map fun k => k*k).sum)

theorem equal_moments : rawMoments path4 = (24,48) ∧ rawMoments tri = (24,48) := by decide

def sumBits (f : Bool → Int) : Int := f false + f true

def sumAssignments (f : Bool → Bool → Bool → Bool → Int) : Int :=
  sumBits fun a => sumBits fun b => sumBits fun c => sumBits (f a b c)

def load4 (ab ac ad bc bd cd : Int) (a b c d : Bool) : Int :=
  (if a == b then 0 else ab) + (if a == c then 0 else ac) + (if a == d then 0 else ad) +
    (if b == c then 0 else bc) + (if b == d then 0 else bd) + (if c == d then 0 else cd)

/-- Six arbitrary integer weights. With 16 equally likely tag assignments, centering and
doubling the load eliminates denominators in the variance identity. -/
theorem weighted_moments (ab ac ad bc bd cd : Int) :
    let w := load4 ab ac ad bc bd cd
    let total := ab+ac+ad+bc+bd+cd
    sumAssignments w = 8*total ∧
    sumAssignments (fun a b c d => (2*w a b c d - total)^2) =
      16*(ab^2+ac^2+ad^2+bc^2+bd^2+cd^2) := by
  dsimp [sumAssignments, sumBits, load4]
  constructor <;> grind

def pairCounts (es : Edges) (i j : Fin 3) : List Nat :=
  let projections := (samples es).map fun ds => [ds.getD i.val false, ds.getD j.val false]
  (allAssign 2).map projections.count

theorem every_pair_uniform : ∀ i j : Fin 3, i ≠ j →
    pairCounts path4 i j = [4,4,4,4] ∧ pairCounts tri i j = [4,4,4,4] := by decide

theorem full_edge_tag :
    Tagged 4 1 path4 ∧ ¬ Tagged 4 1 tri := by
  constructor
  · exact (oneBit_decide 4 path4 (by decide)).mp (by decide)
  · intro h
    exact (by decide : twoColB 4 tri ≠ true) ((oneBit_decide 4 tri (by decide)).mpr h)

/-- The two-group instance of G1 and G2 for an undirected unit-capacity edge list.
Loops are omitted in U. A duplicate contributes its own unit of capacity. -/
def binaryGood (n P : Nat) (es : Edges) (tag : Nat → Bool) : Prop :=
  (∀ b : Bool, 2 * ((List.range n).map tag).count b ≤ 2*n) ∧
    8 * cutSize es tag ≤ 2 * (2 * (es.filter fun e => e.1 != e.2).length) + n*P

theorem constant_grouping (n P : Nat) (es : Edges) :
    binaryGood n P es (fun _ => false) := by
  constructor
  · intro b
    have h := List.count_le_length (l := (List.range n).map fun _ => false) (a := b)
    simp only [List.length_map, List.length_range] at h
    omega
  · have h : cutSize es (fun _ => false) = 0 := by
      induction es with
      | nil => rfl
      | cons e es ih => simpa [cutSize, WitnessedDifference.SignedGraphBalance.b2n] using ih
    rw [h]
    exact Nat.zero_le _

/-- The signed contribution of all padded spellings of one payload. -/
def slackSum (guardZero : Bool) (weight : Int) (p : Nat) : Int :=
  ((allAssign p).map fun w => if guardZero && w.contains true then 0 else weight).sum

private theorem zero_weights (ws : List (List Bool)) : (ws.map (fun _ => (0:Int))).sum = 0 := by
  induction ws with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem padding_factor (weight : Int) (p : Nat) :
    slackSum true weight p = weight ∧ slackSum false weight p = (2:Int)^p * weight := by
  induction p with
  | zero => simp [slackSum, allAssign]
  | succ p ih =>
    have a := ih.1
    have b := ih.2
    simp [slackSum] at a b
    constructor
    · simpa [slackSum, allAssign, List.map_append, List.map_map, Function.comp_def, zero_weights] using a
    · simp [slackSum, allAssign, List.map_append, List.map_map, Function.comp_def, Int.pow_succ] at *
      grind

end ComputationReview.EdgeReports
