/-
  GlobalObstruction.lean

  Addendum to the tensor-geometry experiment (PR #1674):
  "How many observations does a global obstruction need?"

  The finite latent-partition model. `n` aligned occurrences; each
  complete observation (row) supplies one of `q` values at each
  occurrence. Past rows fix a column history per occurrence; equal
  histories form `c` past classes. A latent partition of at most `K`
  blocks, fixed across all rows and refining the past classes, must
  realize the proposed future batch: a row assigns one symbol per block, so
  occurrences in one block have identical columns in every row.

  What is in this file (all Lean 4 core only, no Mathlib, no
  `sorry` / `admit` / `axiom` / `native_decide`):

  * the extension criterion's necessity direction in general
    (`columns_constant_on_blocks`: occurrences in one latent block
    have identical columns, for function-represented batches over
    `Fin n`); the counting step from fiber-constancy to
    `jointCount ≤ K` is proved in the paper and checked at every
    witness scale here;
  * the sharp finite witnesses, `decide`-checked: the four-position
    witness (item: rows 0011 and 0101 fail at `K = 2` while every
    single row is feasible and every pair of occurrences can be
    separated), the exact output count `88` and the uncapped `256`,
    the depth separation at `n = 5, K = 4` (max joint class counts
    `4` at depth 2, `5` at depth 3), and the inclusion-minimal
    failed batch of size `K - c + 1 = 4` (unit rows, deleting any
    one row leaves `K` classes);
  * the residual count at witness scale: Stirling numbers of the
    second kind and falling factorials by elementary recursion, the
    single-class count `S(4,1)(4)_1 + S(4,2)(4)_2 = 88`, the growth
    value `1696` at depth 4, and the bit bound `2^6 < 88 ≤ 2^7`;
  * the partial-row countermodel: agreement-where-observed is not
    transitive, and the archive-variant rows `01*`, `*01`, `1*0`
    pairwise conflict, admit no 2-block assignment, while every
    proper subset does. (The commission's literal rows `01*`, `01`,
    `10` do NOT have this property; see the paper §10.2 and the
    Python checks, which verify both readings.)

  The general counting formula (item 5), the general earliest-depth
  formula (item 3) and the general minimal-batch bound (item 4) are
  proved in the paper (§10.2). Python checks the counting formula on
  a 1,360-case grid, the maximum-depth formula on a separate grid,
  and the minimal-batch bound on the stated unit-row witnesses;
  this file carries the witnesses and the necessity lemma. The
  ledger (A-34–A-40) states exactly which is which.

  This is a finite control for the experiment. No connection to
  tensor rank, slice rank, or any spectral quantity is claimed
  (ledger A-33 fence applies unchanged).
-/

/-! ## Batches as lists of rows; columns and joint class count -/

/-- Transpose of a list of rows, by recursion on a fuel of the
    total number of entries (core Lean has no `List.transpose`).
    Columns come out in row order. -/
def transposeAux : Nat → List (List Nat) → List (List Nat)
  | 0, _ => []
  | _, [] => []
  | _, [] :: _ => []
  | fuel + 1, (x :: xs) :: t =>
      (x :: t.map (fun r => r.headD 0)) ::
        transposeAux fuel (xs :: t.map (fun r => r.tail))

/-- The columns of a batch: column `i` is the list of values at
    position `i` across all rows. -/
def columns (batch : List (List Nat)) : List (List Nat) :=
  transposeAux (batch.foldl (fun a r => a + r.length) 0 + 1) batch

/-- Insert a column into a list of distinct columns if absent
    (core Lean has no `List.dedup` / `List.eraseDup`). -/
def insertNew (x : List Nat) (acc : List (List Nat)) : List (List Nat) :=
  if acc.any (fun y => y == x) then acc else x :: acc

/-- The distinct columns of a list of columns. -/
def dedupCols (l : List (List Nat)) : List (List Nat) :=
  l.foldr insertNew []

/-- The joint class count of a batch: the number of distinct
    columns. Deduplication here counts column classes, not output
    tables; output enumeration retains the aligned column positions. -/
def jointCount (batch : List (List Nat)) : Nat :=
  (dedupCols (columns batch)).length

/-- Ordered pairs from a list (core Lean has no `List.product`). -/
def allPairs (l : List (List Nat)) : List (List Nat × List Nat) :=
  l.flatMap (fun a => l.map (fun b => (a, b)))

/-- All binary rows of length `n`, as lists of `0`/`1`. -/
def binRows : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (binRows n).flatMap (fun r => [r ++ [0], r ++ [1]])

set_option maxRecDepth 8192

/-! ## The four-position witness (n = 4, c = 1, K = 2, q = 2) -/

/-- There are 16 binary rows of length 4. -/
theorem binRows4_length : (binRows 4).length = 16 := rfl

/-- Every single binary row is feasible at `K = 2`: its joint class
    count is at most 2 (a single row has at most two distinct
    columns, one per value). -/
theorem w1_singles_feasible :
    (binRows 4).all (fun r => jointCount [r] ≤ 2) = true := by decide

/-- Every pair of occurrences can be separated by a single feasible
    row: for each of the 6 position pairs there is a binary row,
    feasible at `K = 2`, whose values at the two positions differ.
    (Position pairs are the off-diagonal entries of the explicit
    list.) -/
theorem w1_pairs_separable :
    ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Nat × Nat)).all
      (fun p => (binRows 4).any (fun r =>
        ((r.drop p.1).headD 0 != (r.drop p.2).headD 0) && (jointCount [r] ≤ 2))) = true := by
  decide

/-- The two rows `0011` and `0101` jointly produce four distinct
    columns, so the batch fails at `K = 2`: a strict global
    restriction survives although every pair is separable. -/
theorem w1_pair_fails :
    jointCount [[0, 0, 1, 1], [0, 1, 0, 1]] = 4 := rfl

/-- The number of feasible ordered two-row batches at `K = 2` is
    exactly 88. (Outputs are column tables; transposition is a
    bijection between row batches and column tables, so counting
    feasible row batches counts distinct outputs once each.) -/
theorem w1_feasible_pairs_count :
    ((allPairs (binRows 4)).filter
      (fun p => jointCount [p.1, p.2] ≤ 2)).length = 88 := by decide

/-- Without the latent cap there are `16 * 16 = 256` two-row
    outputs. The capped count (88) and the uncapped count (256) are
    different numbers; the test distinguishes the two models. -/
theorem w1_uncapped_count :
    (allPairs (binRows 4)).length = 256 := rfl

/-! ## Necessity of the extension criterion (general)

If a batch is realized by a latent assignment `g` (each row is a
per-block symbol function composed with `g`), then occurrences in
one latent block have identical columns. Hence the joint class
count is at most the number of latent blocks used. -/

/-- Columns are constant on latent blocks: if every row of `batch`
    factors through the block assignment `g`, then any two
    occurrences in the same block have the same column. -/
theorem columns_constant_on_blocks {n K : Nat} (g : Fin n → Fin K)
    (batch : List (Fin n → Bool))
    (h : ∀ r ∈ batch, ∃ s : Fin K → Bool, ∀ i, r i = s (g i))
    {i j : Fin n} (hij : g i = g j) :
    batch.map (fun r => r i) = batch.map (fun r => r j) := by
  apply List.map_congr_left
  intro r hr
  obtain ⟨s, hs⟩ := h r hr
  show r i = r j
  rw [hs i, hs j, hij]

/-! ## Depth separation at n = 5, c = 1, K = 4, q = 2

The maximum joint class count at depth `r` for a single past class
of size 5 is `min (5, 2^r)`: 4 at depth 2 (feasible), 5 at depth 3
(first obstruction). Note: with `c = 1` past class this separates
depths 2 and 3. (The commission's phrase "separate depths 3 and 4"
does not match this model instance; see paper §10.2.) -/

/-- Depth 2 cannot obstruct: `min (5, 2^2) = 4 ≤ K`. -/
theorem w2_depth2_max : min 5 (2 ^ 2) = 4 := rfl

/-- Depth 3 is the earliest obstruction: `min (5, 2^3) = 5 > K`. -/
theorem w2_depth3_max : min 5 (2 ^ 3) = 5 := rfl

/-- An explicit depth-3 failing batch for `n = 5`: five distinct
    columns (000, 001, 010, 011, 100 read as columns). -/
theorem w2_depth3_witness :
    jointCount [[0, 0, 0, 0, 1], [0, 0, 1, 1, 0], [0, 1, 0, 1, 0]] = 5 := rfl

/-- Every proper sub-batch of the earliest-depth witness is
    feasible: deleting any one row leaves at most 4 columns. -/
theorem w2_depth3_subbatches :
    jointCount [[0, 0, 1, 1, 0], [0, 1, 0, 1, 0]] ≤ 4 ∧
    jointCount [[0, 0, 0, 0, 1], [0, 1, 0, 1, 0]] ≤ 4 ∧
    jointCount [[0, 0, 0, 0, 1], [0, 0, 1, 1, 0]] ≤ 4 :=
  ⟨by decide, by decide, by decide⟩

/-- The largest inclusion-minimal failed batch at `c = 1, K = 4`
    has size `K - c + 1 = 4`: the four unit rows (a single `1` at
    occurrences 1–4, occurrence 0 reserved) yield 5 classes, and
    deleting any one row leaves exactly 4. Earliest failure is at
    depth 3 (a 3-row batch, the witness above); the largest
    inclusion-minimal failed batch has 4 rows. The two quantities
    are different and are not to be conflated. -/
theorem w2_minimal_batch :
    jointCount [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0],
      [0, 0, 0, 0, 1]] = 5 ∧
    jointCount [[0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]] = 4 ∧
    jointCount [[0, 1, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]] = 4 ∧
    jointCount [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]] = 4 ∧
    jointCount [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]] = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## The residual count at witness scale (item 5)

Stirling numbers of the second kind and falling factorials by
elementary recursion on `Nat`. For one past class of size `s`, the
number of future tables at word count `M` under cap `K` is
`Σ_{1 ≤ j ≤ min (s, M), j ≤ K} S(s, j) · (M)_j`: partition the
class's occurrences into `j` nonempty subblocks, then inject them
into the `M` future words. Word labels may repeat across different
past classes; the multi-class formula is the product over classes
summed over `Σ j_i ≤ K` (paper §10.2; checked against brute force
on the 1,360-case grid in `code/obstruction_checks.py`). -/

/-- Stirling numbers of the second kind, `S(n, k)`, by the standard
    recurrence `S(n,k) = k·S(n-1,k) + S(n-1,k-1)`. -/
def stirling2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

/-- The falling factorial `(M)_j = M (M-1) ⋯ (M-j+1)`. -/
def falling : Nat → Nat → Nat
  | _, 0 => 1
  | M, j + 1 => (M - j) * falling M j

/-- Single-class residual count: the sum over attainable subblock
    counts `j` of `S(s, j) · (M)_j`. -/
def count1 (s K M : Nat) : Nat :=
  ((List.range (min s M + 1)).filter (fun j => 1 ≤ j && j ≤ K)).foldl
    (fun acc j => acc + stirling2 s j * falling M j) 0

/-- The four-position witness count: `S(4,1)·(4)_1 + S(4,2)·(4)_2
    = 1·4 + 7·12 = 88`. -/
theorem count1_witness : count1 4 2 4 = 88 := rfl

/-- The same class at depth 1 (`M = 2`): 16 outputs. -/
theorem count1_depth1 : count1 4 2 2 = 16 := rfl

/-- The same class at depth 4 (`M = 16`): `16 + 7·240 = 1696`
    outputs. -/
theorem count1_depth4 : count1 4 2 16 = 1696 := rfl

/-- Fixed-width charge for the witness batch: 7 bits suffice for
    88 outputs and 6 do not (`64 < 88 ≤ 128`). Conditional on the
    shared past, alignment, `K`, `q`, `r` and the enumeration;
    shared data and code are charged separately (paper §10.2). -/
theorem w1_bits : 2 ^ 6 < 88 ∧ 88 ≤ 2 ^ 7 := ⟨by decide, by decide⟩

/-! ## Partial rows: where the complete-table proof breaks

With missing entries, "agree wherever both are observed" is not an
equivalence relation, so the sufficiency step of the extension
criterion — group equal combined histories into blocks — has no
partition to group by. The archive-variant rows `01*`, `*01`, `1*0`
(the commission prints `01*`, `01`, `10`; that literal triple does
not obstruct — see paper §10.2 and the Python checks) pairwise
conflict, admit no 2-block assignment, and every proper subset
admits one. -/

/-- Compatibility of partial rows: agree at every position where
    both are observed (`none` = unobserved). -/
def pcompat (a b : List (Option Nat)) : Bool :=
  (a.zip b).all (fun p => match p.1, p.2 with
    | some x, some y => x == y
    | _, _ => true)

/-- Agreement-where-observed is not transitive: `(1,0)` agrees with
    `(1,*)`, which agrees with `(*,1)`, but `(1,0)` and `(*,1)`
    disagree at the second position. This is the exact step at
    which the complete-table sufficiency proof fails for partial
    rows. -/
theorem pcompat_not_transitive :
    pcompat [some 1, some 0] [some 1, none] = true ∧
    pcompat [some 1, none] [none, some 1] = true ∧
    pcompat [some 1, some 0] [none, some 1] = false :=
  ⟨rfl, rfl, rfl⟩

/-- The three archive-variant partial rows, as lists over
    `Option Nat` (`none` = `*`). -/
def prow1 : List (Option Nat) := [some 0, some 1, none]
def prow2 : List (Option Nat) := [none, some 0, some 1]
def prow3 : List (Option Nat) := [some 1, none, some 0]

/-- The three rows pairwise conflict. -/
theorem prows_pairwise_conflict :
    pcompat prow1 prow2 = false ∧ pcompat prow1 prow3 = false ∧
    pcompat prow2 prow3 = false := ⟨rfl, rfl, rfl⟩

/-- Three partial occurrence histories admit these two-block labels
    exactly when every same-label pair agrees wherever observed.
    Bool labels enumerate all eight assignments, including an unused block. -/
def threeCompatible (u v w : List (Option Nat)) (a b c : Bool) : Bool :=
  ((a != b) || pcompat u v) &&
  ((a != c) || pcompat u w) &&
  ((b != c) || pcompat v w)

/-- No two-block assignment realizes the actual archive words.
    Unlike a pigeonhole-only check, this statement depends on their
    observed values through `pcompat`. Proper subsets are checked by
    exhaustive assignment search in Python W3. -/
theorem prows_no_two_block :
    ∀ a b c : Bool, threeCompatible prow1 prow2 prow3 a b c = false := by
  decide

/-- The commissioning note's literal triple is feasible: the first
    two histories share a block and the third takes the other. -/
theorem literal_prows_two_block :
    threeCompatible prow1 [some 0, some 1, none] [some 1, some 0, none]
      false false true = true := by decide

#print axioms columns_constant_on_blocks
#print axioms w1_singles_feasible
#print axioms w1_pairs_separable
#print axioms w1_pair_fails
#print axioms w1_feasible_pairs_count
#print axioms w2_depth3_witness
#print axioms w2_minimal_batch
#print axioms count1_witness
#print axioms count1_depth4
#print axioms pcompat_not_transitive
#print axioms prows_pairwise_conflict
#print axioms prows_no_two_block
#print axioms literal_prows_two_block
