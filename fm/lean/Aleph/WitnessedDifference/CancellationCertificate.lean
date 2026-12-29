/-!
# Cancellation certificates on integer lists and per-magnitude domination

Core-only reconstruction of the legacy repository `19L57G1` (revision
`217130a61a1c591d42f746f7508ffa27b6f7b03b`), source path
`research/natural_sections/lean/NaturalSections/SignRepair.lean` (`cert_dominates`,
`dominated_certificate`, `certificate_iff_dominated`, `wedge_no_certificate`). The files
`research/natural_sections/sign_repair.py`, `research/fresh_characters/magnitude_census.py` and
`research/fresh_characters/test_fresh_characters.py` were read for the refusal witness and the
census; the census is not carried here (it is a Python check, see below).

Layer: structural obstruction. It states, for a list of integers, when the list can be
rearranged into exact-opposite pairs `x, -x` followed by a residual of a single sign, and gives
two small lists for which no such rearrangement exists although their total is non-negative.
It is not a statement about real-valued weights, a physical reading, or a cost minimum.

Statements derived: a certificate forces per-magnitude domination (`certificate_dominated`);
per-magnitude domination in either orientation yields an explicit certificate
(`dominated_certificate_pos`, `dominated_certificate_neg`, by descent on a fuel bound); hence the
exact characterisation `certificate_iff_dominated` (both directions). Decided fixtures: the wedge
`[-2,-2,-1,2,2,2]` has total +1 and no certificate (`wedge_total`, `wedge_no_certificate`); the
refusal witness `[2,-1,-1]` has total 0 and no certificate (`refusal_total`,
`refusal_no_certificate`); a control `[1,2,-1]` carries an exhibited certificate
(`control_certificate`, `control_has_certificate`).

Admissions (all named): (1) chosen carrier `List Int`; (2) chosen formalisation of
rearrangement: `Rearr l m` says every integer has the same count in `l` and in `m`. It is used
instead of `List.Perm` because core `List.erase`, `List.count` and `List.Perm` lemmas pull
`Classical.choice`; `count` and `del` (delete first occurrence) are defined here by structural
recursion. One direction is related to `List.Perm` (`rearr_of_perm`); the converse is not carried;
(3) `DecidableEq Int` through the `if x = v` in `cnt`; (4) the certificate shape (pairs block then
single-signed residual) is the chosen reading of the legacy shape, with a residual that is
non-negative or non-positive.

Negative fixtures: without the single-sign condition every list has a rearrangement into a pair
block plus a residual (`signless_certificate_trivial`), and the wedge has such a rearrangement yet
no certificate (`single_sign_needed`), so the condition is needed; one orientation does not imply the
other (`pos_not_neg`, `neg_not_pos`), so the disjunction in the characterisation cannot be
replaced by either side; a non-negative total does not buy a certificate (wedge).

No minimum or lower bound is claimed. Differences from the legacy statement: restated on own
count and delete functions instead of `List.count`/`List.Perm`/`List.erase`; the descent for the
non-positive side is obtained from the non-negative side by negating the list
(`cnt_map_neg`), not by a second descent; the legacy `witness_certificate`, `witness_not_separable`
and `fibrewise_odd_cancels` (separability and fibre parts) are not carried. OPEN/OWED, not carried:
the 15625-family census at bound 2 and the 54/150, 29-refusal row census of the legacy
(Python checks), the converse of `rearr_of_perm`.
-/

namespace WitnessedDifference.CancellationCertificate

/-- Count of the integer `v` in a list, by structural recursion. -/
def cnt (v : Int) : List Int → Nat
  | [] => 0
  | x :: xs => (if x = v then 1 else 0) + cnt v xs

/-- Delete the first occurrence of `a`. -/
def del (a : Int) : List Int → List Int
  | [] => []
  | x :: xs => if x = a then xs else x :: del a xs

/-- The block `x, -x` for every listed `x`. -/
def pairBlock : List Int → List Int
  | [] => []
  | x :: xs => x :: (-x) :: pairBlock xs

/-- Chosen rearrangement relation: equal counts at every integer. -/
def Rearr (l m : List Int) : Prop := ∀ v, cnt v l = cnt v m

/-- Every entry non-negative. -/
def NonnegAll (r : List Int) : Prop := ∀ x ∈ r, 0 ≤ x

/-- Every entry non-positive. -/
def NonposAll (r : List Int) : Prop := ∀ x ∈ r, x ≤ 0

/-- A certificate: a rearrangement into a pair block plus a single-signed residual. -/
def Certificate (l : List Int) : Prop :=
  ∃ pairs res : List Int, Rearr l (pairBlock pairs ++ res) ∧ (NonnegAll res ∨ NonposAll res)

/-- At every positive magnitude, at least as many positives as negatives. -/
def DominatedPos (l : List Int) : Prop := ∀ v : Int, 0 < v → cnt (-v) l ≤ cnt v l

/-- At every positive magnitude, at least as many negatives as positives. -/
def DominatedNeg (l : List Int) : Prop := ∀ v : Int, 0 < v → cnt v l ≤ cnt (-v) l

/-- Domination in one orientation. -/
def Dominated (l : List Int) : Prop := DominatedPos l ∨ DominatedNeg l

/-- Sum of the entries. -/
def total (l : List Int) : Int := l.foldr (· + ·) 0

/-! ## Counting helpers -/

theorem cnt_append (v : Int) (l m : List Int) : cnt v (l ++ m) = cnt v l + cnt v m := by
  induction l with
  | nil => simp only [List.nil_append, cnt]; omega
  | cons x xs ih => simp only [List.cons_append, cnt, ih]; omega

theorem cnt_pairBlock_balanced (p : List Int) (v : Int) :
    cnt v (pairBlock p) = cnt (-v) (pairBlock p) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairBlock, cnt]
    split <;> split <;> split <;> split <;> omega

theorem cnt_zero_of_nonneg {r : List Int} (h : NonnegAll r) {w : Int} (hw : w < 0) :
    cnt w r = 0 := by
  induction r with
  | nil => rfl
  | cons y ys ih =>
    have hy : 0 ≤ y := h y (List.Mem.head _)
    have hys : NonnegAll ys := fun x hx => h x (List.Mem.tail _ hx)
    simp only [cnt]
    have := ih hys
    split <;> omega

theorem cnt_zero_of_nonpos {r : List Int} (h : NonposAll r) {w : Int} (hw : 0 < w) :
    cnt w r = 0 := by
  induction r with
  | nil => rfl
  | cons y ys ih =>
    have hy : y ≤ 0 := h y (List.Mem.head _)
    have hys : NonposAll ys := fun x hx => h x (List.Mem.tail _ hx)
    simp only [cnt]
    have := ih hys
    split <;> omega

theorem cnt_del (w a : Int) (l : List Int) :
    cnt w (del a l) = cnt w l - (if w = a then 1 else 0) := by
  induction l with
  | nil => simp only [del, cnt]; split <;> omega
  | cons x xs ih =>
    simp only [del, cnt]
    split
    · split <;> split <;> omega
    · simp only [cnt, ih]
      split <;> split <;> omega

theorem length_del (a : Int) (l : List Int) (h : 1 ≤ cnt a l) :
    (del a l).length + 1 = l.length := by
  induction l with
  | nil => simp only [cnt] at h; omega
  | cons x xs ih =>
    simp only [del]
    split
    · simp only [List.length_cons]
    · simp only [cnt] at h
      have hx : (if x = a then 1 else 0) = 0 := by split <;> omega
      have := ih (by omega)
      simp only [List.length_cons]
      omega

/-- First negative entry, if any. -/
def findNeg : List Int → Option Int
  | [] => none
  | y :: ys => if y < 0 then some y else findNeg ys

theorem findNeg_some {l : List Int} {x : Int} (h : findNeg l = some x) :
    x < 0 ∧ 1 ≤ cnt x l := by
  induction l with
  | nil => simp only [findNeg] at h; cases h
  | cons y ys ih =>
    simp only [findNeg] at h
    split at h
    · cases h
      rename_i hy
      simp only [cnt]
      exact ⟨hy, by simp only [↓reduceIte]; omega⟩
    · have := ih h
      simp only [cnt]
      exact ⟨this.1, by split <;> omega⟩

theorem findNeg_none {l : List Int} (h : findNeg l = none) : NonnegAll l := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [findNeg] at h
    split at h
    · cases h
    · rename_i hy
      intro x hx
      cases hx with
      | head => omega
      | tail _ hx' => exact ih h x hx'

/-! ## A certificate forces domination -/

theorem certificate_dominated {l : List Int} (h : Certificate l) : Dominated l := by
  obtain ⟨pairs, res, hr, hs | hs⟩ := h
  · refine Or.inl (fun v hv => ?_)
    have e1 := hr v
    have e2 := hr (-v)
    have hb := cnt_pairBlock_balanced pairs v
    have hz := cnt_zero_of_nonneg hs (w := -v) (by omega)
    rw [cnt_append] at e1 e2
    omega
  · refine Or.inr (fun v hv => ?_)
    have e1 := hr v
    have e2 := hr (-v)
    have hb := cnt_pairBlock_balanced pairs v
    have hz := cnt_zero_of_nonpos hs (w := v) hv
    rw [cnt_append] at e1 e2
    omega

/-! ## Domination assembles a certificate -/

theorem step_dominated (l : List Int) (x : Int) (hx : x < 0)
    (hdom : DominatedPos l) : DominatedPos (del (-x) (del x l)) := by
  intro u hu
  have hd := hdom (-x) (by omega)
  have hnn : -(-x) = x := by omega
  rw [hnn] at hd
  have h1 := cnt_del (-u) (-x) (del x l)
  have h2 := cnt_del u (-x) (del x l)
  have h3 := cnt_del (-u) x l
  have h4 := cnt_del u x l
  have h5 := hdom u hu
  split at h1 <;> split at h2 <;> split at h3 <;> split at h4 <;> omega

theorem step_rearr (l : List Int) (x : Int) (hx : x < 0) (hcx : 1 ≤ cnt x l)
    (hd : cnt x l ≤ cnt (-x) l) (pairs res : List Int)
    (hr : Rearr (del (-x) (del x l)) (pairBlock pairs ++ res)) :
    Rearr l (pairBlock ((-x) :: pairs) ++ res) := by
  intro w
  have hc1 : 1 ≤ cnt (-x) (del x l) := by
    have := cnt_del (-x) x l
    have h2 : (if -x = x then 1 else 0) = 0 := by split <;> omega
    omega
  have e := hr w
  have c1 := cnt_del w x l
  have c2 := cnt_del w (-x) (del x l)
  simp only [pairBlock, List.cons_append, cnt, cnt_append] at e ⊢
  have hxx : -(-x) = x := by omega
  rw [hxx]
  split at c1 <;> split at c2 <;> split <;> split <;> first | omega | (subst_vars; omega)

theorem descent_pos : ∀ (fuel : Nat) (l : List Int), l.length ≤ fuel → DominatedPos l →
    ∃ pairs res : List Int, Rearr l (pairBlock pairs ++ res) ∧ NonnegAll res := by
  intro fuel
  induction fuel with
  | zero =>
    intro l hlen _
    cases l with
    | nil =>
      exact ⟨[], [], fun _ => rfl, fun x hx => by cases hx⟩
    | cons _ _ => exact absurd hlen (by simp only [List.length_cons]; exact Nat.not_succ_le_zero _)
  | succ f ih =>
    intro l hlen hdom
    cases hf : findNeg l with
    | none => exact ⟨[], l, fun _ => rfl, findNeg_none hf⟩
    | some x =>
      obtain ⟨hx, hcx⟩ := findNeg_some hf
      have hd := hdom (-x) (by omega)
      have hnn : -(-x) = x := by omega
      rw [hnn] at hd
      have hl1 : (del x l).length + 1 = l.length := length_del x l hcx
      have hc1 : 1 ≤ cnt (-x) (del x l) := by
        have := cnt_del (-x) x l
        have h2 : (if -x = x then 1 else 0) = 0 := by split <;> omega
        omega
      have hl2 : (del (-x) (del x l)).length + 1 = (del x l).length :=
        length_del (-x) (del x l) hc1
      obtain ⟨pairs, res, hr, hres⟩ :=
        ih _ (by omega) (step_dominated l x hx hdom)
      exact ⟨(-x) :: pairs, res, step_rearr l x hx hcx hd pairs res hr, hres⟩

theorem cnt_map_neg (v : Int) (l : List Int) : cnt v (l.map (fun x => -x)) = cnt (-v) l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, cnt, ih]
    split <;> split <;> omega

theorem nonneg_map_neg {r : List Int} (h : NonposAll r) : NonnegAll (r.map (fun x => -x)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have := h y hy
  omega

theorem dominated_certificate_pos (l : List Int) (h : DominatedPos l) :
    Certificate l := by
  obtain ⟨pairs, res, hr, hs⟩ := descent_pos l.length l (Nat.le_refl _) h
  exact ⟨pairs, res, hr, Or.inl hs⟩

theorem dominated_certificate_neg (l : List Int) (h : DominatedNeg l) :
    Certificate l := by
  have hd : DominatedPos (l.map (fun x => -x)) := by
    intro v hv
    rw [cnt_map_neg, cnt_map_neg]
    have := h v hv
    have hh : -(-v) = v := by omega
    rw [hh]
    exact this
  obtain ⟨pairs, res, hr, hs⟩ := descent_pos _ _ (Nat.le_refl _) hd
  refine ⟨pairs, res.map (fun x => -x), fun w => ?_, Or.inr ?_⟩
  · have e := hr (-w)
    have hb := cnt_pairBlock_balanced pairs w
    rw [cnt_map_neg] at e
    have hh : -(-w) = w := by omega
    rw [hh] at e
    rw [cnt_append, cnt_map_neg]
    rw [cnt_append] at e
    omega
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hs y hy
    omega

theorem certificate_iff_dominated (l : List Int) : Certificate l ↔ Dominated l :=
  ⟨certificate_dominated, fun h => h.elim (dominated_certificate_pos l)
    (dominated_certificate_neg l)⟩

/-! ## Relation to `List.Perm` -/

theorem rearr_of_perm {l m : List Int} (h : l.Perm m) : Rearr l m := by
  induction h with
  | nil => exact fun _ => rfl
  | cons x _ ih => intro v; simp only [cnt, ih v]
  | swap x y l => intro v; simp only [cnt]; omega
  | trans _ _ ih1 ih2 => exact fun v => (ih1 v).trans (ih2 v)

/-! ## Fixtures -/

/-- The wedge: positive total, no certificate. -/
def wedge : List Int := [-2, -2, -1, 2, 2, 2]

/-- The refusal witness: zero total, no certificate. -/
def refusal : List Int := [2, -1, -1]

theorem wedge_total : total wedge = 1 := by decide

theorem refusal_total : total refusal = 0 := by decide

theorem wedge_no_certificate : ¬ Certificate wedge := by
  intro h
  rcases certificate_dominated h with hp | hn
  · have := hp 1 (by decide)
    revert this; decide
  · have := hn 2 (by decide)
    revert this; decide

theorem refusal_no_certificate : ¬ Certificate refusal := by
  intro h
  rcases certificate_dominated h with hp | hn
  · have := hp 1 (by decide)
    revert this; decide
  · have := hn 2 (by decide)
    revert this; decide

/-- Control: `[1, 2, -1]` is the pair `1, -1` plus the non-negative residual `[2]`. -/
theorem control_certificate :
    Rearr [1, 2, -1] (pairBlock [1] ++ [2]) ∧ NonnegAll [2] := by
  refine ⟨fun v => ?_, fun x hx => ?_⟩
  · simp only [pairBlock, List.cons_append, List.nil_append, cnt]
    split <;> split <;> split <;> omega
  · cases hx with
    | head => decide
    | tail _ h => cases h

theorem control_has_certificate : Certificate [1, 2, -1] :=
  ⟨[1], [2], control_certificate.1, Or.inl control_certificate.2⟩

/-- Helper: with no sign condition on the residual, any list is rearranged into a pair block
(empty) plus itself. -/
theorem signless_certificate_trivial (l : List Int) : Rearr l (pairBlock [] ++ l) :=
  fun _ => rfl

/-- The single-sign condition is needed: the wedge has a rearrangement into a pair block plus a
residual, but no certificate. -/
theorem single_sign_needed :
    (∃ p r : List Int, Rearr wedge (pairBlock p ++ r)) ∧ ¬ Certificate wedge :=
  ⟨⟨[], wedge, signless_certificate_trivial wedge⟩, wedge_no_certificate⟩

theorem pos_not_neg : DominatedPos [1] ∧ ¬ DominatedNeg [1] := by
  refine ⟨fun v hv => ?_, fun h => ?_⟩
  · simp only [cnt]
    split <;> split <;> omega
  · have := h 1 (by decide)
    revert this; decide

theorem neg_not_pos : DominatedNeg [-1] ∧ ¬ DominatedPos [-1] := by
  refine ⟨fun v hv => ?_, fun h => ?_⟩
  · simp only [cnt]
    split <;> split <;> omega
  · have := h 1 (by decide)
    revert this; decide

end WitnessedDifference.CancellationCertificate
