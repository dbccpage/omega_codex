import MUBFullBridge.CompactCoverCore

/-!
# Gaussian integer cell evidence

Entries represent complex numbers in units of `1 / scale`. All products below keep
their full Gaussian integer numerators until an indicated nearest-grid rounding.
Lookup outside a correctly shaped matrix returns zero. `Payload.boundTo` checks
the shapes used by the fixed-dimension numerical comparisons.
-/
namespace MUBFullBridge.MatrixEvidence
open CompactCover

abbrev Gauss := Int × Int

namespace Gauss

def add (a b : Gauss) : Gauss := (a.1+b.1, a.2+b.2)
def sub (a b : Gauss) : Gauss := (a.1-b.1, a.2-b.2)
def mul (a b : Gauss) : Gauss := (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1)
def conj (a : Gauss) : Gauss := (a.1, -a.2)
def times (n : Nat) (a : Gauss) : Gauss := (n*a.1, n*a.2)
def sq (a : Gauss) : Nat := a.1.natAbs^2 + a.2.natAbs^2

/-- The rounded integer is the floor after adding half the positive denominator. -/
def rounded (a : Gauss) (d : Nat) : Gauss :=
  ((a.1 + (d / 2 : Nat)) / (d : Int), (a.2 + (d / 2 : Nat)) / (d : Int))

def sum (n : Nat) (f : Nat → Gauss) : Gauss :=
  (List.range n).foldl (fun a i => add a (f i)) (0, 0)

end Gauss

/-- Literal input uses two packed natural numbers per row. Temporary products
can instead retain their directly computed entries. Both representations have a
single authoritative source for each Gaussian integer. -/
inductive Entries where
  | explicit (a : Array (Array Gauss))
  | packed (width : Nat) (a : List (Nat × Nat))
  deriving Inhabited

structure Dense where
  rows : Nat
  cols : Nat
  entries : Entries
  deriving Inhabited

namespace Dense

def fromRows (m n : Nat) (a : Array (Array Gauss)) : Dense := ⟨m,n,.explicit a⟩

/-- Recover the signed zigzag integer in a fixed-width little-endian lane. -/
def unpack (bits width col : Nat) : Int :=
  let u := (bits >>> (width*col)) % (2^width)
  if u % 2 == 0 then (u / 2 : Nat) else -((u / 2 + 1 : Nat) : Int)

def get (a : Dense) (i j : Nat) : Gauss :=
  match a.entries with
  | .explicit xs => (xs.toList.getD i #[]).toList.getD j (0,0)
  | .packed w xs =>
    let words := xs.getD i (0,0)
    (unpack words.1 w j, unpack words.2 w j)

def data (a : Dense) : Array (Array Gauss) :=
  match a.entries with
  | .explicit xs => xs
  | .packed _ _ => ((List.range a.rows).map fun i => ((List.range a.cols).map (a.get i)).toArray).toArray

def zigzag (v : Int) : Nat := if 0 ≤ v then 2*v.natAbs else 2*v.natAbs-1

def packWords (a : Dense) : Nat × List (Nat × Nat) :=
  let largest := a.data.foldl (fun s row =>
    row.foldl (fun b (re,im) => max b (max (zigzag re) (zigzag im))) s) 0
  let width := largest.log2+1
  let words := a.data.toList.map fun row =>
    row.toList.foldr (fun (r,i) (x,y) =>
      ((x <<< width) + zigzag r, (y <<< width) + zigzag i)) (0,0)
  (width, words)

def packedCopy (a : Dense) : Dense :=
  let (w,xs) := a.packWords
  ⟨a.rows, a.cols, .packed w xs⟩

def shaped (a : Dense) (m n : Nat) : Bool :=
  a.rows == m && a.cols == n &&
    match a.entries with
    | .explicit xs => xs.size == m && xs.all fun row => row.size == n
    | .packed w xs => w > 0 && xs.length == m && xs.all fun (re,im) =>
      re >>> (n*w) == 0 && im >>> (n*w) == 0

def table (m n : Nat) (f : Nat → Nat → Gauss) : Dense :=
  fromRows m n (((List.range m).map fun i => ((List.range n).map (f i)).toArray).toArray)

theorem get_table {m n : Nat} (f : Nat → Nat → Gauss) {i j : Nat}
    (hi : i < m) (hj : j < n) : (table m n f).get i j = f i j := by
  simp [get, table, fromRows, List.getD_eq_getElem?_getD, List.getElem?_range hi,
    List.getElem?_range hj]

theorem data_get {a : Dense} {i j : Nat} (hi : i < a.rows) (hj : j < a.cols) :
    (a.data.toList.getD i #[]).toList.getD j (0,0) = a.get i j := by
  rcases a with ⟨m,n,storage⟩
  cases storage with
  | explicit xs => rfl
  | packed w xs =>
    change i < m at hi
    change j < n at hj
    simp [data, get, List.getD_eq_getElem?_getD, List.getElem?_range hi, List.getElem?_range hj]

theorem get_eq_of_data_eq {a b : Dense} (h : a.data = b.data) {i j : Nat}
    (hi : i < a.rows) (hj : j < a.cols) (hi' : i < b.rows) (hj' : j < b.cols) :
    a.get i j = b.get i j := by
  rw [← data_get hi hj, ← data_get hi' hj', h]

def product (a b : Dense) : Dense :=
  table a.rows b.cols fun i j => Gauss.sum a.cols fun k => Gauss.mul (a.get i k) (b.get k j)

def frobSq (a : Dense) : Nat :=
  (List.range a.rows).foldl (fun acc i => (List.range a.cols).foldl
    (fun s j => s + Gauss.sq (a.get i j)) acc) 0

/-- Unrounded squared Frobenius numerator of `A†A - I`, at denominator `scale^4`. -/
def gramSq (a : Dense) : Nat :=
  (List.range a.cols).foldl (fun acc i =>
    (List.range a.cols).foldl (fun s j =>
      let dot := Gauss.sum a.rows fun k => Gauss.mul (Gauss.conj (a.get k i)) (a.get k j)
      s + Gauss.sq (if i == j then Gauss.sub dot (scale^2,0) else dot)) acc) 0

end Dense

/-- `k` is the least integer at which `d*k` reaches the square root of `sq`. -/
def sqrtCeilAt (sq d k : Nat) : Bool :=
  decide (0 < d ∧ sq ≤ (d*k)^2 ∧ (k = 0 ∨ (d*(k-1))^2 < sq))

/-- Additional proposed upper numerators at denominator `scale`, and positive
weights for the second right-inverse comparison. The transport decoder does
numeric range checks. The stage checks compare these numbers with the matrices. -/
structure StageBounds where
  deltaA : Nat
  roundA : Nat
  pA : Nat
  rhoAP : Nat
  rhoAW : Nat
  pH : Nat
  rhoHP : Nat
  rhoHV : Nat
  weights : List Nat

structure Payload where
  arc : Nat
  index : Nat
  lo : Nat
  hi : Nat
  selected : List Nat
  w : Dense
  pA : Dense
  v : Dense
  pH : Dense
  l : Dense
  a0 : Dense
  h20 : Dense
  t : Dense
  q : Dense
  bounds : StageBounds

/-- Cell coordinates and dimensions are checked independently of numerical identities. -/
def Payload.boundTo (p : Payload) (arc index : Nat) (r : Row) : Bool :=
  p.arc == arc && p.index == index && p.lo == r.lo && p.hi == r.hi &&
  arc < 8 && p.selected.length == 16 && decide p.selected.Nodup &&
  p.selected.all (· < 20) &&
  p.w.shaped 12 8 && p.pA.shaped 12 4 && p.v.shaped 28 12 && p.pH.shaped 28 16 &&
  p.l.shaped 12 70 && p.a0.shaped 4 12 && p.h20.shaped 20 28 &&
  p.t.shaped 1 12 && p.q.shaped 70 78

/-- Test both Gram defects against their recorded scalar ceilings and the
Frobenius norm of the actual cubic multiplier against its recorded ceiling. -/
def Payload.normChecks (p : Payload) (r : Row) : Bool :=
  sqrtCeilAt p.w.gramSq scale r.gW && sqrtCeilAt p.v.gramSq scale r.gV &&
  sqrtCeilAt p.l.frobSq 1 r.normL

/-- Lexicographic index of a pair `0 ≤ i ≤ j < 12`. -/
def symPairIndex (i j : Nat) : Nat := 12*i - i*(i-1)/2 + (j-i)

/-- Lexicographic index of a pair `0 ≤ i < j < 8`. -/
def wedgeIndex (i j : Nat) : Nat := i*(15-i)/2 + (j-i-1)

def wedgePairs : List (Nat × Nat) := (List.range 8).flatMap fun i =>
  ((List.range 8).filter (fun j => i < j)).map (fun j => (i,j))

def symPairs : List (Nat × Nat) := (List.range 12).flatMap fun i =>
  ((List.range 12).filter (fun j => i ≤ j)).map (fun j => (i,j))

def quadruples : List (Nat × Nat × Nat × Nat) :=
  wedgePairs.flatMap fun (i,j) => (wedgePairs.filter (fun (k,_) => j < k)).map fun (k,l) => (i,j,k,l)

/-- Numerator obtained by contracting `∧²W` with the physical trace and multiplying by `V`. -/
def traceNumerator (w v : Dense) : Nat → Gauss :=
  let tr := wedgePairs.map fun (i,j) => Gauss.sum 6 fun k =>
    Gauss.sub (Gauss.mul (w.get k i) (w.get (k+6) j))
      (Gauss.mul (w.get k j) (w.get (k+6) i))
  fun col => Gauss.sum 28 fun k => Gauss.mul (tr.getD k (0,0)) (v.get k col)

/-- Round the trace coefficients only after the full contraction. -/
def traceRow (w v : Dense) : Array Gauss :=
  let num := traceNumerator w v
  ((List.range 12).map fun col => Gauss.rounded (num col) (scale^2)).toArray

/-- The 48 integer rows used by the four quaternionic measurement bases.
For the nontrivial cube roots the imaginary part is rounded toward zero. -/
def measurement (row col : Nat) : Gauss := Id.run do
  let ray := row / 2
  let k := col % 6
  let zero : Gauss := (0,0)
  let one : Gauss := (scale,0)
  let t := (ray-6) / 6
  let r := k / 2
  let c := (ray-6) % 6 / 2
  let z : Gauss := match (t*r*r+c*r) % 3 with
    | 0 => one
    | 1 => (-((scale/2 : Nat) : Int), Nat.sqrt (3*scale^2) / 2)
    | _ => (-((scale/2 : Nat) : Int), -((Nat.sqrt (3*scale^2)/2 : Nat) : Int))
  let z' := if ray % 2 == 0 then z else (-z.1, -z.2)
  let (a,b) := if ray < 6 then (if k == ray then one else zero, zero)
    else if k % 2 == 0 then (z, zero)
    else if t == 0 then (z',zero)
    else if t == 1 then ((-z'.2,z'.1),zero)
    else (zero,z')
  if row % 2 == 0 then return if col < 6 then Gauss.conj a else b
  return if col < 6 then (-b.1,b.2) else a

/-- Unrounded measurement constraints after contraction with `∧²W`.
Rows are ordered in four blocks of five. -/
def measurementNumerator (w : Dense) : Nat → Nat → Gauss :=
  let c := (Dense.table 48 12 measurement).product w
  let minors := Dense.table 24 28 fun l p =>
    let (i,j) := wedgePairs[p]?.getD (0,0)
    Gauss.sub (Gauss.mul (c.get (2*l) i) (c.get (2*l+1) j))
      (Gauss.mul (c.get (2*l) j) (c.get (2*l+1) i))
  let traces := (List.range 28).map fun p => Gauss.sum 6 fun l => minors.get l p
  fun row p =>
    let basis := row / 5
    let m := minors.get (6*basis + row%5) p
    let z := if basis == 0 then Gauss.times 6 m else m
    Gauss.sub z (traces.getD p (0,0))

def measurementRows (w : Dense) : Dense :=
  let num := measurementNumerator w
  Dense.table 20 28 fun row p => Gauss.rounded (num row p) (scale^3)

/-- Numerator of one ordered coefficient of the Plücker quadratic. -/
def quadCoeff (v : Dense) (a b c d i j : Nat) : Gauss :=
  let f := fun u w x y => Gauss.mul (v.get (wedgeIndex u w) i) (v.get (wedgeIndex x y) j)
  Gauss.add (Gauss.sub (f a b c d) (f a c b d)) (f a d b c)

/-- Exact numerator before rounding for the unweighted monomial indexed by `(i,j)`. -/
def quadNumerator (v : Dense) (a b c d i j : Nat) : Gauss :=
  let x := quadCoeff v a b c d i j
  let y := if i == j then x else Gauss.add x (quadCoeff v a b c d j i)
  Gauss.times 2 y

def roundedQuad (v : Dense) (a b c d i j : Nat) : Gauss :=
  Gauss.rounded (quadNumerator v a b c d i j) scale

def plueckerRows (v : Dense) : Dense :=
  let rows := quadruples.map fun (a,b,c,d) =>
    (symPairs.map fun (i,j) => roundedQuad v a b c d i j).toArray
  Dense.fromRows 70 78 rows.toArray

def Payload.measurementsCheck (p : Payload) : Bool :=
  p.h20.data == (measurementRows p.w).data

def Payload.traceCheck (p : Payload) : Bool := p.t.data == #[traceRow p.w p.v]

def Payload.quadCheck (p : Payload) : Bool :=
  quadruples.zipIdx.all fun ((a,b,c,d),k) =>
    symPairs.zipIdx.all fun ((i,j),m) => p.q.get k m == roundedQuad p.v a b c d i j

/-- Replace the three data-derived arrays by their defining formulas. This
construction omits all derived coefficients from a witness term. -/
def Payload.derive (p : Payload) : Payload :=
  { p with
    h20 := measurementRows p.w
    t := Dense.fromRows 1 12 #[traceRow p.w p.v]
    q := plueckerRows p.v }

theorem Payload.derive_measurements (p : Payload) : p.derive.measurementsCheck = true := by
  simp [Payload.measurementsCheck, Payload.derive]

theorem Payload.derive_trace (p : Payload) : p.derive.traceCheck = true := by
  simp [Payload.traceCheck, Payload.derive, Dense.fromRows, Dense.data]

theorem Payload.derive_quadrics (p : Payload) : p.derive.quadCheck = true := by
  rw [Payload.quadCheck, List.all_eq_true]
  rintro ⟨⟨a,b,c,d⟩,k⟩ hk
  rw [List.all_eq_true]
  rintro ⟨⟨i,j⟩,m⟩ hm
  have hk' := List.mk_mem_zipIdx_iff_getElem?.mp hk
  have hm' := List.mk_mem_zipIdx_iff_getElem?.mp hm
  apply beq_iff_eq.mpr
  simp [Payload.derive, plueckerRows, Dense.get, Dense.fromRows, List.getD_eq_getElem?_getD, hk', hm']

theorem Payload.measurement_entry {p : Payload} (ok : p.measurementsCheck = true)
    {i j : Nat} (hi : i < 20) (hj : j < 28)
    (hrows : i < p.h20.rows) (hcols : j < p.h20.cols) :
    p.h20.get i j = Gauss.rounded (measurementNumerator p.w i j) (scale^3) := by
  have h : p.h20.data = (measurementRows p.w).data := eq_of_beq ok
  exact (Dense.get_eq_of_data_eq h hrows hcols hi hj).trans (Dense.get_table _ hi hj)

theorem Payload.trace_entry {p : Payload} (ok : p.traceCheck = true)
    {j : Nat} (hj : j < 12) (hrows : 0 < p.t.rows) (hcols : j < p.t.cols) :
    p.t.get 0 j = Gauss.rounded (traceNumerator p.w p.v j) (scale^2) := by
  have h : p.t.data = #[traceRow p.w p.v] := eq_of_beq ok
  rw [← Dense.data_get hrows hcols, h]
  simp [traceRow, List.getD_eq_getElem?_getD, List.getElem?_range hj]

theorem Payload.quad_entry {p : Payload} (ok : p.quadCheck = true)
    {k m a b c d i j : Nat} (hk : quadruples[k]? = some (a,b,c,d))
    (hm : symPairs[m]? = some (i,j)) (_hrows : k < p.q.rows) (_hcols : m < p.q.cols) :
    p.q.get k m = roundedQuad p.v a b c d i j := by
  have h := List.all_eq_true.mp ok _ (List.mk_mem_zipIdx_iff_getElem?.mpr hk)
  exact eq_of_beq (List.all_eq_true.mp h _ (List.mk_mem_zipIdx_iff_getElem?.mpr hm))

/-- Coefficient of one sorted cubic monomial of `(Tz)^3 - ∑ Lᵢᵣ zᵢ(Qz²)ᵣ`.
The three subtraction terms select distinct choices of the linear index. -/
def residualCoeff (t lq : Dense) (i j k : Nat) : Gauss :=
  let multiplicity := if i == k then 1 else if i == j || j == k then 3 else 6
  let cube := Gauss.times multiplicity (Gauss.mul (Gauss.mul (t.get 0 i) (t.get 0 j)) (t.get 0 k))
  let c := lq.get i (symPairIndex j k)
  let c := if j == i then c else Gauss.add c (lq.get j (symPairIndex i k))
  let c := if k == j then c else Gauss.add c (lq.get k (symPairIndex i j))
  Gauss.sub cube (Gauss.times scale c)

/-- The squared coefficient residual has scale `scale^6`. Its recorded ceiling
at scale `1/scale` is therefore a square-root comparison with divisor `scale²`. -/
def Payload.residualCheck (p : Payload) (r : Row) : Bool :=
  let lq := p.l.product p.q
  let n2 := symPairs.foldl (fun acc (i,j) =>
    ((List.range 12).filter (j ≤ ·)).foldl
      (fun s k => s + Gauss.sq (residualCoeff p.t lq i j k)) acc) 0
  sqrtCeilAt n2 (scale^2) r.remE

end MUBFullBridge.MatrixEvidence
