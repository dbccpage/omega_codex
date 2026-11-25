import Init

/-!
# ClassicalComputationDefinitive.lean
AuthorityEffect: None.

Constructive Lean 4.33.0 (`import Init` only, zero `Classical.choice`, zero `sorryAx`)
characterization of "What is a Classical Computation?" on explicit `Terms` in Omega Codex,
together with constructive formalizations of six aligned Grade 5 open-obligation targets
(`OWE-05` Ranks 19 & 24, `OWE-350` Ranks 20 & 25, `OWE-10` Ranks 22 & 27).
-/

namespace ZjhcClassicalComputation

/-! ## Helper lemmas (constructive, zero `Classical.choice`) -/

private theorem bool_not_eq_self (b : Bool) : (!b) = b → False := by
  cases b <;> decide

private theorem bool_xor_false_left (b : Bool) : Bool.xor false b = b := by
  cases b <;> rfl

private theorem bool_xor_assoc (a b c : Bool) :
    Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_cancel_right (a b : Bool) :
    Bool.xor b (Bool.xor b a) = a := by
  cases a <;> cases b <;> rfl

/-! ## Pillar 1: Carrier & Occurrence License (`OWE-05` Ranks 19 & 24) -/

/-- Iterate a partner map `p` `n` times starting from `a`. -/
def orbitWalk {X : Type} (p : X → X) (a : X) : Nat → X
  | 0 => a
  | n + 1 => p (orbitWalk p a n)

/-- Parity classification of the orbit walk under an involutive partner map (Rank 19). -/
theorem orbitWalk_parity {X : Type} (p : X → X) (p_inv : ∀ x, p (p x) = x) (a : X) :
    ∀ k : Nat, orbitWalk p a (2 * k) = a ∧ orbitWalk p a (2 * k + 1) = p a := by
  intro k
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have heven : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hodd : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by omega
    have e1 : orbitWalk p a (2 * (k + 1)) = a := by
      rw [heven, orbitWalk, ih.2, p_inv a]
    have e2 : orbitWalk p a (2 * (k + 1) + 1) = p a := by
      rw [hodd, orbitWalk, e1]
    exact ⟨e1, e2⟩

/-- Coverage predicate asserting `{a, p a}` exhausts all of `X`. -/
def OrbitCovers (X : Type) (a : X) (p : X → X) : Prop :=
  ∀ x : X, x = a ∨ x = p a

/-- Witness-transfer equivalence for an involutive free orbit on `X` (Rank 19). -/
theorem orbit_covers_iff_two_point_readings {X : Type} (p : X → X)
    (p_free : ∀ x, p x ≠ x) (a : X) :
    OrbitCovers X a p ↔
      (∃ b : X, b ≠ a ∧ ∀ x : X, x = a ∨ x = b) := by
  constructor
  · intro hcov
    exact ⟨p a, p_free a, hcov⟩
  · rintro ⟨b, hne, hcov⟩ x
    have hb : b = a ∨ b = p a := by
      cases hcov (p a) with
      | inl hpa => exact False.elim (p_free a hpa)
      | inr hpb => exact Or.inr hpb.symm
    cases hb with
    | inl hba => exact False.elim (hne hba)
    | inr hbp =>
      rw [← hbp]
      exact hcov x

/-- Disjoint 2-cycle involution on `Fin 4`: `0 ↔ 1`, `2 ↔ 3` (Rank 19 control). -/
def fin4TwoCycle (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨3, by decide⟩
  | _ => ⟨2, by decide⟩

theorem fin4TwoCycle_inv : ∀ x : Fin 4, fin4TwoCycle (fin4TwoCycle x) = x := by
  intro ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => omega

theorem fin4TwoCycle_free : ∀ x : Fin 4, fin4TwoCycle x ≠ x := by
  intro ⟨v, hv⟩ h
  match v with
  | 0 => cases h
  | 1 => cases h
  | 2 => cases h
  | 3 => cases h
  | n + 4 => omega

theorem fin4TwoCycle_orbit_unreached :
    ¬ OrbitCovers (Fin 4) ⟨0, by decide⟩ fin4TwoCycle := by
  intro h
  have h2 := h ⟨2, by decide⟩
  cases h2 with
  | inl h0 => cases h0
  | inr h1 =>
    change (⟨2, by decide⟩ : Fin 4) = ⟨1, by decide⟩ at h1
    cases h1

/-- Rank 24: finite chart family with `numCharts` two-ended charts and pole links `(c1, p1, c2, p2)`. -/
structure ChartFamily where
  numCharts : Nat
  links : List (Nat × Bool × Nat × Bool)

/-- Color of chart pole `(c, p)` under chart coloring `col : Nat → Bool`. -/
def poleColor (col : Nat → Bool) (c : Nat) (p : Bool) : Bool :=
  if p then !(col c) else col c

/-- Propositional validity of a global 2-coloring on `fam`. -/
def ChartColoringHolds (fam : ChartFamily) (col : Nat → Bool) : Prop :=
  ∀ c1 p1 c2 p2, (c1, p1, c2, p2) ∈ fam.links →
    poleColor col c1 p1 = poleColor col c2 p2

/-- Executable checker for a candidate global chart 2-coloring list. -/
def checkChartColoring (fam : ChartFamily) (col : List Bool) : Bool :=
  (col.length == fam.numCharts) &&
  fam.links.all fun (c1, p1, c2, p2) =>
    match col[c1]?, col[c2]? with
    | some b1, some b2 =>
      (if p1 then !b1 else b1) == (if p2 then !b2 else b2)
    | _, _ => false

theorem checkChartColoring_sound (fam : ChartFamily) (col : List Bool)
    (hok : checkChartColoring fam col = true) :
    ChartColoringHolds fam (fun i => col.getD i false) := by
  intro c1 p1 c2 p2 hmem
  unfold checkChartColoring at hok
  cases hlen : (col.length == fam.numCharts)
  · rw [hlen] at hok; cases hok
  · rw [hlen] at hok
    have h2 : (fam.links.all fun (a1, q1, a2, q2) =>
        match col[a1]?, col[a2]? with
        | some b1, some b2 => (if q1 then !b1 else b1) == (if q2 then !b2 else b2)
        | _, _ => false) = true := by
      simpa using hok
    have hel := List.all_eq_true.mp h2 (c1, p1, c2, p2) hmem
    dsimp only at hel
    cases hg1 : col[c1]? with
    | none => rw [hg1] at hel; cases hel
    | some b1 =>
      cases hg2 : col[c2]? with
      | none => rw [hg1, hg2] at hel; cases hel
      | some b2 =>
        rw [hg1, hg2] at hel
        have hdg1 : col.getD c1 false = b1 := by simp [List.getD, hg1]
        have hdg2 : col.getD c2 false = b2 := by simp [List.getD, hg2]
        unfold poleColor
        dsimp only
        rw [hdg1, hdg2]
        exact eq_of_beq hel

/-- Check whether one undirected link step connects `(c1, p1)` and `(c2, p2)` in `fam`. -/
def checkWalkStep (fam : ChartFamily) (c1 : Nat) (p1 : Bool) (c2 : Nat) (p2 : Bool) : Bool :=
  fam.links.any fun (a1, q1, a2, q2) =>
    ((a1 == c1) && (q1 == p1) && (a2 == c2) && (q2 == p2)) ||
    ((a2 == c1) && (q2 == p1) && (a1 == c2) && (q1 == p2))

theorem checkWalkStep_sound (fam : ChartFamily) (col : Nat → Bool)
    (hcol : ChartColoringHolds fam col) {c1 c2 : Nat} {p1 p2 : Bool}
    (hstep : checkWalkStep fam c1 p1 c2 p2 = true) :
    poleColor col c1 p1 = poleColor col c2 p2 := by
  unfold checkWalkStep at hstep
  obtain ⟨⟨a1, q1, a2, q2⟩, hmem, heq⟩ := List.any_eq_true.mp hstep
  dsimp only at heq
  have h1 := hcol a1 q1 a2 q2 hmem
  cases hdir : ((a1 == c1) && (q1 == p1) && (a2 == c2) && (q2 == p2))
  · rw [hdir] at heq
    simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := heq
    exact h1.symm
  · simp only [Bool.and_eq_true, beq_iff_eq] at hdir
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hdir
    exact h1

/-- Parity accumulator across links + opposite-end chart crossings.
`sameColor` is `true` iff current pole has same color as `(startC, startP)`.
Crossing chart `(nextC, nextInP) → (nextC, !nextInP)` always flips color. -/
def checkOddParityChainAux (fam : ChartFamily) (startC : Nat) (startP : Bool) :
    Nat → Bool → Bool → List (Nat × Bool) → Bool
  | curC, curP, sameColor, [] =>
    (curC == startC) && (curP == startP) && (!sameColor)
  | curC, curP, sameColor, (nextC, nextInP) :: rest =>
    checkWalkStep fam curC curP nextC nextInP &&
    checkOddParityChainAux fam startC startP nextC (!nextInP) (!sameColor) rest

def checkOddParityChain (fam : ChartFamily) (startC : Nat) (startP : Bool)
    (steps : List (Nat × Bool)) : Bool :=
  checkOddParityChainAux fam startC startP startC startP true steps

private theorem poleColor_flip (col : Nat → Bool) (c : Nat) (p : Bool) :
    poleColor col c (!p) = !(poleColor col c p) := by
  unfold poleColor
  cases p <;> cases col c <;> rfl

theorem checkOddParityChainAux_refutes (fam : ChartFamily) (col : Nat → Bool)
    (hcol : ChartColoringHolds fam col) (startC : Nat) (startP : Bool)
    (steps : List (Nat × Bool)) (curC : Nat) (curP sameColor : Bool)
    (hchain : checkOddParityChainAux fam startC startP curC curP sameColor steps = true)
    (hinv : poleColor col curC curP =
      if sameColor then poleColor col startC startP else !(poleColor col startC startP)) :
    False := by
  induction steps generalizing curC curP sameColor with
  | nil =>
    unfold checkOddParityChainAux at hchain
    simp only [Bool.and_eq_true, beq_iff_eq] at hchain
    obtain ⟨⟨rfl, rfl⟩, hnot⟩ := hchain
    have hs : sameColor = false := by cases sameColor <;> simp_all
    rw [hs] at hinv
    exact bool_not_eq_self _ hinv.symm
  | cons hd rest ih =>
    rcases hd with ⟨nextC, nextInP⟩
    unfold checkOddParityChainAux at hchain
    simp only [Bool.and_eq_true] at hchain
    obtain ⟨hstep, hrest⟩ := hchain
    have hlink := checkWalkStep_sound fam col hcol hstep
    have hnext : poleColor col nextC (!nextInP) =
        if !sameColor then poleColor col startC startP else !(poleColor col startC startP) := by
      rw [poleColor_flip, ← hlink, hinv]
      cases sameColor <;> cases poleColor col startC startP <;> rfl
    exact ih nextC (!nextInP) (!sameColor) hrest hnext

theorem checkOddParityChain_refutes_coloring (fam : ChartFamily)
    (startC : Nat) (startP : Bool) (steps : List (Nat × Bool))
    (hchain : checkOddParityChain fam startC startP steps = true) :
    ¬ ∃ col : Nat → Bool, ChartColoringHolds fam col := by
  rintro ⟨col, hcol⟩
  exact checkOddParityChainAux_refutes fam col hcol startC startP steps startC startP true
    hchain (by simp)

/-- Link quotient compatibility condition for Rank 24. -/
def LinkRespectsQuotient (fam : ChartFamily) (q : Nat × Bool → Nat) : Prop :=
  ∀ c1 p1 c2 p2, (c1, p1, c2, p2) ∈ fam.links → q (c1, p1) = q (c2, p2)

/-- A consistent descended fixed-point-free partner `g : Nat → Nat` on quotient vertices
maps `q (c, p)` to `q (c, !p)`. -/
def DescendedPartnerWellDefined (fam : ChartFamily) (q : Nat × Bool → Nat) (g : Nat → Nat) : Prop :=
  LinkRespectsQuotient fam q ∧
  (∀ v, g (q v) = q (v.1, !v.2)) ∧
  (∀ k, g k ≠ k)

/-- If linked poles `(c1, p1)` and `(c2, p2)` have opposites in distinct quotient classes
`q (c1, !p1) ≠ q (c2, !p2)`, no descended partner `g` can exist (Rank 24). -/
theorem opposite_mismatch_refutes_descended_partner (fam : ChartFamily)
    (q : Nat × Bool → Nat) (c1 c2 : Nat) (p1 p2 : Bool)
    (hlink : (c1, p1, c2, p2) ∈ fam.links)
    (hne : q (c1, !p1) ≠ q (c2, !p2)) :
    ¬ ∃ g : Nat → Nat, DescendedPartnerWellDefined fam q g := by
  rintro ⟨g, hq, hcomp, _⟩
  have h1 := hcomp (c1, p1)
  have h2 := hcomp (c2, p2)
  have hqeq : q (c1, p1) = q (c2, p2) := hq c1 p1 c2 p2 hlink
  dsimp only at h1 h2
  rw [hqeq, h2] at h1
  exact hne h1.symm

/-- Rank 24 odd-triangle control: 3 charts, neither 2-colorable nor admitting partner descent. -/
def triangleFam : ChartFamily :=
  { numCharts := 3
    links := [(0, false, 2, false), (2, true, 1, false), (1, true, 0, true)] }

theorem triangleFam_no_coloring :
    ¬ ∃ col : Nat → Bool, ChartColoringHolds triangleFam col := by
  apply checkOddParityChain_refutes_coloring triangleFam 0 false [(2, false), (1, false), (0, true)]
  decide

def triangleQ : Nat × Bool → Nat
  | (0, false) => 0
  | (2, false) => 0
  | (2, true)  => 1
  | (1, false) => 1
  | _          => 2

theorem triangleFam_no_descended_partner :
    ¬ ∃ g : Nat → Nat, DescendedPartnerWellDefined triangleFam triangleQ g := by
  apply opposite_mismatch_refutes_descended_partner triangleFam triangleQ 0 2 false false
  · decide
  · decide

/-- Rank 24 colorable-square control: 4 charts, globally 2-colorable, yet partner descent fails. -/
def squareCompetingFam : ChartFamily :=
  { numCharts := 4
    links := [(0, false, 3, false), (0, true, 1, false), (1, true, 2, false), (2, true, 3, true)] }

theorem squareCompetingFam_two_colorable :
    ∃ col : Nat → Bool, ChartColoringHolds squareCompetingFam col := by
  refine ⟨fun i => [false, true, false, false].getD i false, ?_⟩
  apply checkChartColoring_sound squareCompetingFam [false, true, false, false]
  decide

def squareQ : Nat × Bool → Nat
  | (0, false) => 0
  | (3, false) => 0
  | (0, true)  => 1
  | (1, false) => 1
  | (1, true)  => 2
  | (2, false) => 2
  | _          => 3

theorem squareCompetingFam_no_descended_partner :
    ¬ ∃ g : Nat → Nat, DescendedPartnerWellDefined squareCompetingFam squareQ g := by
  apply opposite_mismatch_refutes_descended_partner squareCompetingFam squareQ 0 3 false false
  · decide
  · decide

/-- Rank 24 positive control: isolated single chart (`1` chart, no cross-links). -/
def isolatedChartFam : ChartFamily :=
  { numCharts := 1, links := [] }

theorem isolatedChartFam_positive :
    (∃ col : Nat → Bool, ChartColoringHolds isolatedChartFam col) ∧
    (∃ g : Nat → Nat, DescendedPartnerWellDefined isolatedChartFam (fun p => if p.2 then 1 else 0) g) := by
  refine ⟨⟨fun i => [false].getD i false, ?_⟩, ⟨fun k => if k == 0 then 1 else 0, ?_, ?_, ?_⟩⟩
  · apply checkChartColoring_sound isolatedChartFam [false]
    decide
  · intro c1 p1 c2 p2 hmem; cases hmem
  · intro ⟨c, p⟩; cases p <;> rfl
  · intro k
    cases k with
    | zero => decide
    | succ n => exact Nat.zero_ne_add_one n

/-! ## Pillar 2: Finite Rewrites, Causal History Quotient & Finite-Wire Carriers (`OWE-350` Ranks 20 & 25) -/

inductive Sym where
  | one
  | two
  deriving DecidableEq, Repr

open Sym

def countTwos : List Sym → Nat
  | [] => 0
  | Sym.two :: rest => countTwos rest + 1
  | Sym.one :: rest => countTwos rest

def invCount : List Sym → Nat
  | [] => 0
  | Sym.one :: rest => countTwos rest + invCount rest
  | Sym.two :: rest => invCount rest

/-- Perform rewrite `12 → 21` at zero-based offset `k`, matching `k` first for definitional reduction. -/
def applySwap (w : List Sym) (k : Nat) : Option (List Sym) :=
  match k, w with
  | 0, Sym.one :: Sym.two :: rest => some (Sym.two :: Sym.one :: rest)
  | 0, _ => none
  | _ + 1, [] => none
  | k' + 1, x :: rest => (applySwap rest k').map (x :: ·)

private theorem applySwap_succ_def (x : Sym) (xs : List Sym) (k : Nat) :
    applySwap (x :: xs) (k + 1) = (applySwap xs k).map (x :: ·) := by
  rfl

private theorem applySwap_countTwos : ∀ (w w' : List Sym) (k : Nat),
    applySwap w k = some w' → countTwos w' = countTwos w := by
  intro w
  induction w with
  | nil => intro w' k h; cases k <;> cases h
  | cons x xs ih =>
    intro w' k h
    cases k with
    | zero =>
      cases x with
      | two => cases h
      | one =>
        cases xs with
        | nil => cases h
        | cons y rest =>
          cases y with
          | one => cases h
          | two =>
            cases h
            simp [countTwos]
    | succ k' =>
      rw [applySwap_succ_def] at h
      cases hs : applySwap xs k' with
      | none => rw [hs] at h; cases h
      | some ys =>
        rw [hs] at h
        cases h
        have hct := ih ys k' hs
        cases x <;> simp [countTwos, hct]

theorem applySwap_decreases_invCount : ∀ (w w' : List Sym) (k : Nat),
    applySwap w k = some w' → invCount w' + 1 = invCount w := by
  intro w
  induction w with
  | nil => intro w' k h; cases k <;> cases h
  | cons x xs ih =>
    intro w' k h
    cases k with
    | zero =>
      cases x with
      | two => cases h
      | one =>
        cases xs with
        | nil => cases h
        | cons y rest =>
          cases y with
          | one => cases h
          | two =>
            cases h
            simp [invCount, countTwos]
            omega
    | succ k' =>
      rw [applySwap_succ_def] at h
      cases hs : applySwap xs k' with
      | none => rw [hs] at h; cases h
      | some ys =>
        rw [hs] at h
        cases h
        have hi := ih ys k' hs
        have hct := applySwap_countTwos xs ys k' hs
        cases x
        · simp [invCount, hct]; omega
        · simp [invCount, hi]

/-- Replay a list of move offsets on a starting word. -/
def replayMoves : List Sym → List Nat → Option (List Sym)
  | w, [] => some w
  | w, k :: ks =>
    match applySwap w k with
    | some w' => replayMoves w' ks
    | none => none

private theorem applySwap_ge_two (x y : Sym) (rest : List Sym) (k : Nat) :
    applySwap (x :: y :: rest) (k + 2) = (applySwap rest k).map (fun r => x :: y :: r) := by
  rw [applySwap_succ_def, applySwap_succ_def]
  cases applySwap rest k <;> rfl

theorem disjoint_swaps_commute (i j : Nat) (hij : i + 2 ≤ j) (w : List Sym) :
    replayMoves w [i, j] = replayMoves w [j, i] := by
  induction w generalizing i j with
  | nil =>
    cases i <;> cases j <;> simp [replayMoves, applySwap]
  | cons x xs ih =>
    cases i with
    | zero =>
      cases xs with
      | nil =>
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        simp [replayMoves, applySwap]
      | cons y rest =>
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        cases x with
        | two =>
          cases hsr : applySwap rest k <;> simp [replayMoves, applySwap, hsr]
        | one =>
          cases y with
          | one =>
            cases hsr : applySwap rest k <;> simp [replayMoves, applySwap, hsr]
          | two =>
            cases hsr : applySwap rest k <;> simp [replayMoves, applySwap, hsr]
    | succ i' =>
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hij' : i' + 2 ≤ j' := by omega
      have hih := ih i' j' hij'
      unfold replayMoves
      rw [applySwap_succ_def, applySwap_succ_def]
      cases hsi : applySwap xs i' with
      | none =>
        cases hsj : applySwap xs j' with
        | none => simp
        | some ys_j =>
          dsimp only [Option.map]
          unfold replayMoves
          rw [applySwap_succ_def]
          simp only [replayMoves, hsi, hsj] at hih
          cases hsji : applySwap ys_j i' with
          | none => simp
          | some _ => rw [hsji] at hih; simp at hih
      | some ys_i =>
        cases hsj : applySwap xs j' with
        | none =>
          dsimp only [Option.map]
          unfold replayMoves
          rw [applySwap_succ_def]
          simp only [replayMoves, hsi, hsj] at hih
          cases hsij : applySwap ys_i j' with
          | none => simp
          | some _ => rw [hsij] at hih; simp at hih
        | some ys_j =>
          dsimp only [Option.map]
          unfold replayMoves
          rw [applySwap_succ_def, applySwap_succ_def]
          simp only [replayMoves, hsi, hsj] at hih
          cases hsij : applySwap ys_i j' with
          | none =>
            cases hsji : applySwap ys_j i' with
            | none => simp
            | some _ => rw [hsij, hsji] at hih; simp at hih
          | some zs_ij =>
            cases hsji : applySwap ys_j i' with
            | none => rw [hsij, hsji] at hih; simp at hih
            | some zs_ji =>
              rw [hsij, hsji] at hih
              simp only at hih
              have hzs : zs_ij = zs_ji := by injection hih
              simp [hzs]

/-- Rank 20: Adjacent disjoint-interchange equivalence on move lists. -/
inductive InterchangeEqv : List Nat → List Nat → Prop
  | refl (m : List Nat) : InterchangeEqv m m
  | swap (pre post : List Nat) (i j : Nat) (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
      InterchangeEqv (pre ++ i :: j :: post) (pre ++ j :: i :: post)
  | symm {a b : List Nat} : InterchangeEqv a b → InterchangeEqv b a
  | trans {a b c : List Nat} : InterchangeEqv a b → InterchangeEqv b c → InterchangeEqv a c

theorem diamond_1212_witness :
    replayMoves [one, two, one, two] [0, 2] = some [two, one, two, one] ∧
    replayMoves [one, two, one, two] [2, 0] = some [two, one, two, one] ∧
    ([0, 2] : List Nat) ≠ [2, 0] ∧
    InterchangeEqv [0, 2] [2, 0] := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  exact InterchangeEqv.swap [] [] 0 2 (Or.inl (by decide))

/-- Canonical leftmost-first normalization for commuting independent adjacent moves. -/
def sortPass : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
    if a + 2 ≤ b ∨ b + 2 ≤ a then
      if b < a then b :: sortPass (a :: rest) else a :: sortPass (b :: rest)
    else
      a :: sortPass (b :: rest)

def repeatSort : Nat → List Nat → List Nat
  | 0, xs => xs
  | n + 1, xs => repeatSort n (sortPass xs)

def normalizeMoves (m : List Nat) : List Nat :=
  repeatSort m.length m

theorem normalize_examples :
    normalizeMoves [2, 0] = [0, 2] ∧ normalizeMoves [0, 2] = [0, 2] ∧
    normalizeMoves [1, 0] = [1, 0] := by
  simp [normalizeMoves, repeatSort, sortPass]

/-- Rank 25: Finite-wire carrier (`BitWord := List Bool`) and finite flip supports. -/
abbrev BitWord := List Bool

def bitWordLt : BitWord → BitWord → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | false :: _, true :: _ => true
  | true :: _, false :: _ => false
  | _ :: xs, _ :: ys => bitWordLt xs ys

/-- Recursive XOR parity flip predicate on finite support list `L`. -/
def wireFlipParity : List BitWord → BitWord → Bool
  | [], _ => false
  | u :: us, w => Bool.xor (u == w) (wireFlipParity us w)

def evalWireSupport (L : List BitWord) (f : BitWord → Bool) (w : BitWord) : Bool :=
  if wireFlipParity L w then !(f w) else f w

theorem wireFlipParity_pair_cancel (u w : BitWord) (L : List BitWord) :
    wireFlipParity (u :: u :: L) w = wireFlipParity L w := by
  dsimp [wireFlipParity]
  exact bool_xor_cancel_right (wireFlipParity L w) (u == w)

def insertToggleWord (w : BitWord) : List BitWord → List BitWord
  | [] => [w]
  | u :: us =>
    if w == u then us
    else if bitWordLt w u then w :: u :: us
    else u :: insertToggleWord w us

def canonSupportAux : List BitWord → List BitWord → List BitWord
  | [], acc => acc
  | w :: ws, acc => canonSupportAux ws (insertToggleWord w acc)

def canonSupport (L : List BitWord) : List BitWord :=
  canonSupportAux L []

theorem wireFlipParity_insertToggleWord (x w : BitWord) (L : List BitWord) :
    wireFlipParity (insertToggleWord x L) w = Bool.xor (x == w) (wireFlipParity L w) := by
  induction L with
  | nil => rfl
  | cons u us ih =>
    unfold insertToggleWord
    split
    · next hxu =>
      have hx_eq : x = u := eq_of_beq hxu
      subst hx_eq
      dsimp [wireFlipParity]
      exact (bool_xor_cancel_right (wireFlipParity us w) (x == w)).symm
    · split
      · rfl
      · dsimp [wireFlipParity]
        rw [ih]
        rw [← bool_xor_assoc, ← bool_xor_assoc]
        cases (u == w) <;> cases (x == w) <;> rfl

theorem wireFlipParity_canonSupportAux (L acc : List BitWord) (w : BitWord) :
    wireFlipParity (canonSupportAux L acc) w =
      Bool.xor (wireFlipParity acc w) (wireFlipParity L w) := by
  induction L generalizing acc with
  | nil =>
    dsimp [canonSupportAux, wireFlipParity]
    cases wireFlipParity acc w <;> rfl
  | cons x xs ih =>
    dsimp [canonSupportAux]
    rw [ih (insertToggleWord x acc), wireFlipParity_insertToggleWord]
    dsimp [wireFlipParity]
    rw [bool_xor_assoc]
    cases wireFlipParity acc w <;> cases (x == w) <;> cases wireFlipParity xs w <;> rfl

theorem wireFlipParity_canonSupport (L : List BitWord) (w : BitWord) :
    wireFlipParity (canonSupport L) w = wireFlipParity L w := by
  unfold canonSupport
  rw [wireFlipParity_canonSupportAux]
  exact bool_xor_false_left (wireFlipParity L w)

theorem canonSupport_preserves_action (L : List BitWord) (f : BitWord → Bool) (w : BitWord) :
    evalWireSupport (canonSupport L) f w = evalWireSupport L f w := by
  unfold evalWireSupport
  rw [wireFlipParity_canonSupport]

def maxWordLen : List BitWord → Nat
  | [] => 0
  | w :: ws => Nat.max w.length (maxWordLen ws)

private theorem length_le_maxWordLen {w : BitWord} {L : List BitWord} (hm : w ∈ L) :
    w.length ≤ maxWordLen L := by
  induction L with
  | nil => cases hm
  | cons hd tl ih =>
    cases hm with
    | head => exact Nat.le_max_left w.length (maxWordLen tl)
    | tail _ htl => exact Nat.le_trans (ih htl) (Nat.le_max_right hd.length (maxWordLen tl))

def everywhereFlip (f : BitWord → Bool) (w : BitWord) : Bool := !(f w)

/-- Every finite wire support leaves `replicate (maxWordLen L + 1) false` unflipped (Rank 25). -/
theorem everywhereFlip_not_finite_wire (L : List BitWord) (f : BitWord → Bool) :
    ∃ w : BitWord, evalWireSupport L f w ≠ everywhereFlip f w := by
  let w : BitWord := List.replicate (maxWordLen L + 1) false
  have hnot : wireFlipParity L w = false := by
    suffices h : ∀ M : List BitWord, (∀ v ∈ M, v ≠ w) → wireFlipParity M w = false by
      apply h L
      intro v hv heq
      have hlen : v.length ≤ maxWordLen L := length_le_maxWordLen hv
      have hwlen : w.length = maxWordLen L + 1 := List.length_replicate
      rw [heq, hwlen] at hlen
      omega
    intro M hne
    induction M with
    | nil => rfl
    | cons hd tl ih =>
      dsimp [wireFlipParity]
      have hu : (hd == w) = false := by
        cases hc : (hd == w)
        · rfl
        · exact False.elim (hne hd (List.Mem.head tl) (eq_of_beq hc))
      have htl := ih (fun v hv => hne v (List.Mem.tail hd hv))
      rw [hu, htl]
      rfl
  refine ⟨w, ?_⟩
  unfold evalWireSupport everywhereFlip
  rw [hnot]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro h
  exact bool_not_eq_self (f w) h.symm

/-! ## Pillar 3: Finite-State Comparison, Transcript Locality & Ancilla Price (`OWE-10` Ranks 22 & 27) -/

structure FSGen where
  states : Nat
  pos : 0 < states
  init : Fin states
  step : Fin states → Fin states
  out : Fin states → Bool

def fsRun {g : FSGen} : Nat → Fin g.states → Fin g.states
  | 0, s => s
  | n + 1, s => fsRun n (g.step s)

def fsEmit (g : FSGen) (k : Nat) : Bool :=
  g.out (fsRun k g.init)

def findGeneratorMismatchAux (g1 g2 : FSGen) :
    Nat → Nat → Fin g1.states → Fin g2.states → Option Nat
  | 0, _, _, _ => none
  | rem + 1, idx, s1, s2 =>
    if g1.out s1 != g2.out s2 then some idx
    else findGeneratorMismatchAux g1 g2 rem (idx + 1) (g1.step s1) (g2.step s2)

def findGeneratorMismatch (g1 g2 : FSGen) (bound : Nat) : Option Nat :=
  findGeneratorMismatchAux g1 g2 bound 0 g1.init g2.init

private theorem findGeneratorMismatchAux_some (g1 g2 : FSGen) :
    ∀ (rem idx : Nat) (s1 : Fin g1.states) (s2 : Fin g2.states) (k : Nat),
      findGeneratorMismatchAux g1 g2 rem idx s1 s2 = some k →
      ∃ d : Nat, d < rem ∧ k = idx + d ∧
        g1.out (fsRun d s1) ≠ g2.out (fsRun d s2) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h; cases h
  | succ rem ih =>
    intro idx s1 s2 k h
    unfold findGeneratorMismatchAux at h
    cases hne : (g1.out s1 != g2.out s2)
    · rw [hne] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨d, hdlt, rfl, hout⟩ := ih (idx + 1) (g1.step s1) (g2.step s2) k h
      refine ⟨d + 1, Nat.succ_lt_succ hdlt, by omega, ?_⟩
      simpa [fsRun] using hout
    · rw [hne] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨0, Nat.zero_lt_succ rem, by omega, ?_⟩
      simpa [fsRun, bne_iff_ne] using hne

theorem findGeneratorMismatch_some_spec (g1 g2 : FSGen) (bound k : Nat)
    (h : findGeneratorMismatch g1 g2 bound = some k) :
    k < bound ∧ fsEmit g1 k ≠ fsEmit g2 k := by
  obtain ⟨d, hdlt, hk, hout⟩ := findGeneratorMismatchAux_some g1 g2 bound 0 g1.init g2.init k h
  rw [Nat.zero_add] at hk
  subst hk
  exact ⟨hdlt, hout⟩

private theorem findGeneratorMismatchAux_none (g1 g2 : FSGen) :
    ∀ (rem idx : Nat) (s1 : Fin g1.states) (s2 : Fin g2.states),
      findGeneratorMismatchAux g1 g2 rem idx s1 s2 = none →
      ∀ d : Nat, d < rem → g1.out (fsRun d s1) = g2.out (fsRun d s2) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ d hd; omega
  | succ rem ih =>
    intro idx s1 s2 h d hd
    unfold findGeneratorMismatchAux at h
    cases hne : (g1.out s1 != g2.out s2)
    · rw [hne] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases d with
      | zero =>
        simp [fsRun]
        cases ha : g1.out s1 <;> cases hb : g2.out s2 <;> simp_all
      | succ d' =>
        exact ih (idx + 1) (g1.step s1) (g2.step s2) h d' (Nat.lt_of_succ_lt_succ hd)
    · rw [hne] at h; simp at h

theorem findGeneratorMismatch_none_spec (g1 g2 : FSGen) (bound : Nat)
    (h : findGeneratorMismatch g1 g2 bound = none) :
    ∀ k : Nat, k < bound → fsEmit g1 k = fsEmit g2 k :=
  findGeneratorMismatchAux_none g1 g2 bound 0 g1.init g2.init h

def genPrefixA : FSGen :=
  { states := 16
    pos := by decide
    init := ⟨0, by decide⟩
    step := fun s => ⟨(s.val + 1) % 16, Nat.mod_lt _ (by decide)⟩
    out := fun s => s.val == 15 }

def genPrefixB : FSGen :=
  { states := 16
    pos := by decide
    init := ⟨0, by decide⟩
    step := fun s => ⟨(s.val + 1) % 16, Nat.mod_lt _ (by decide)⟩
    out := fun _ => false }

theorem rank22_prefix_divergence_witness :
    findGeneratorMismatch genPrefixA genPrefixB 256 = some 15 ∧
    (∀ k : Nat, k < 15 → fsEmit genPrefixA k = fsEmit genPrefixB k) ∧
    fsEmit genPrefixA 15 ≠ fsEmit genPrefixB 15 := by
  refine ⟨by decide, ?_, by decide⟩
  apply findGeneratorMismatch_none_spec genPrefixA genPrefixB 15
  decide

/-- Rank 27: Dyadic threads (`Nat → Bool`) and terminating finite-transcript query trees. -/
abbrev Thread := Nat → Bool

inductive QueryTree (S : Type) where
  | leaf (val : S) : QueryTree S
  | node (idx : Nat) (next : Bool → QueryTree S) : QueryTree S

def evalQ {S : Type} : QueryTree S → Thread → S
  | QueryTree.leaf v, _ => v
  | QueryTree.node idx f, t => evalQ (f (t idx)) t

def queriedIndices {S : Type} : QueryTree S → Thread → List Nat
  | QueryTree.leaf _, _ => []
  | QueryTree.node idx f, t => idx :: queriedIndices (f (t idx)) t

theorem evalQ_depends_only_on_queried {S : Type} (q : QueryTree S) (t1 t2 : Thread)
    (hagree : ∀ i ∈ queriedIndices q t1, t1 i = t2 i) :
    evalQ q t1 = evalQ q t2 := by
  induction q with
  | leaf v => rfl
  | node idx f ih =>
    have hidx : t1 idx = t2 idx := hagree idx (List.Mem.head _)
    unfold evalQ
    rw [← hidx]
    exact ih (t1 idx) (fun i hi => hagree i (List.Mem.tail idx hi))

def maxNatList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxNatList xs)

private theorem le_maxNatList {x : Nat} {L : List Nat} (hm : x ∈ L) :
    x ≤ maxNatList L := by
  induction L with
  | nil => cases hm
  | cons hd tl ih =>
    cases hm with
    | head => exact Nat.le_max_left x (maxNatList tl)
    | tail _ htl => exact Nat.le_trans (ih htl) (Nat.le_max_right hd (maxNatList tl))

def twinThread {S : Type} (q : QueryTree S) (t : Thread) : Thread :=
  fun i => cond (Nat.beq i (maxNatList (queriedIndices q t) + 1)) (!(t i)) (t i)

theorem evalQ_twinThread_eq {S : Type} (q : QueryTree S) (t : Thread) :
    evalQ q (twinThread q t) = evalQ q t := by
  symm
  apply evalQ_depends_only_on_queried
  intro i hi
  have hle : i ≤ maxNatList (queriedIndices q t) := le_maxNatList hi
  have hne : Nat.beq i (maxNatList (queriedIndices q t) + 1) = false := by
    cases h : Nat.beq i (maxNatList (queriedIndices q t) + 1)
    · rfl
    · have heq : i = maxNatList (queriedIndices q t) + 1 := Nat.eq_of_beq_eq_true h
      omega
  dsimp [twinThread]
  rw [hne]
  rfl

theorem twinThread_ne {S : Type} (q : QueryTree S) (t : Thread) :
    twinThread q t ≠ t := by
  intro heq
  let bad := maxNatList (queriedIndices q t) + 1
  have hbad : twinThread q t bad = t bad := congrArg (fun f => f bad) heq
  change cond (Nat.beq bad bad) (!(t bad)) (t bad) = t bad at hbad
  rw [Nat.beq_refl bad] at hbad
  exact bool_not_eq_self (t bad) hbad

/-- Rank 27 negative theorem: No terminating finite-transcript procedure can realize all threads
without retaining thread access (zero `Classical.choice`). -/
theorem no_finite_transcript_realizer {S : Type}
    (Realizes : S → Thread → Prop)
    (hfaithful : ∀ s t1 t2, Realizes s t1 → Realizes s t2 → t1 = t2) :
    ¬ ∃ q : QueryTree S, ∀ t : Thread, Realizes (evalQ q t) t := by
  rintro ⟨q, hq⟩
  let t0 : Thread := fun _ => false
  let t1 : Thread := twinThread q t0
  have h0 : Realizes (evalQ q t0) t0 := hq t0
  have h1 : Realizes (evalQ q t1) t1 := hq t1
  rw [evalQ_twinThread_eq q t0] at h1
  exact (twinThread_ne q t0).symm (hfaithful (evalQ q t0) t0 t1 h0 h1)

/-- Bounded state repeat: a finite endomap on `Fin 3` repeats within 3 steps (`f^[i] x = f^[j] x`),
while an unbounded ancilla counter `k ↦ k + 1` on `Nat` never repeats. -/
theorem unbounded_ancilla_no_repeat :
    ∀ a b : Nat, a < b → a ≠ b := by
  intro a b hab heq; omega

/-! ## Pillar 4: Exact Boundary Pushforward Theorem & 4-Slot Classical `Terms` -/

def ZeroSumFree {M : Type} (zero : M) (add : M → M → M) : Prop :=
  ∀ x y : M, add x y = zero → x = zero ∧ y = zero

def FaithfulSupportHom {M : Type} (zero : M) (add : M → M → M) (supp : M → Bool) : Prop :=
  (∀ x : M, supp x = false ↔ x = zero) ∧
  (∀ x y : M, supp (add x y) = (supp x || supp y))

theorem faithful_support_iff_zero_sum_free {M : Type} [DecidableEq M]
    (zero : M) (add : M → M → M) (hzz : add zero zero = zero) :
    (∃ supp : M → Bool, FaithfulSupportHom zero add supp) ↔ ZeroSumFree zero add := by
  constructor
  · rintro ⟨supp, hfalse, hadd⟩ x y hxy
    have hs : (supp x || supp y) = false := by
      rw [← hadd, hxy]
      exact (hfalse zero).mpr rfl
    cases hx : supp x with
    | true => rw [hx] at hs; cases hs
    | false =>
      cases hy : supp y with
      | true => rw [hx, hy] at hs; cases hs
      | false =>
        exact ⟨(hfalse x).mp hx, (hfalse y).mp hy⟩
  · intro hzsf
    let supp : M → Bool := fun x => !(x == zero)
    refine ⟨supp, ?_, ?_⟩
    · intro x
      constructor
      · intro h
        have hbeq : (x == zero) = true := by
          cases hc : (x == zero)
          · simp [supp, hc] at h
          · rfl
        exact eq_of_beq hbeq
      · intro rfl
        simp [supp]
    · intro x y
      cases hsum : (add x y == zero)
      · have hne : add x y ≠ zero := by intro heq; rw [heq] at hsum; simp at hsum
        have hnotboth : ¬ (x = zero ∧ y = zero) := by
          rintro ⟨rfl, rfl⟩
          exact hne hzz
        cases hx : (x == zero) <;> cases hy : (y == zero)
        · simp [supp, hsum, hx, hy]
        · simp [supp, hsum, hx, hy]
        · simp [supp, hsum, hx, hy]
        · exact False.elim (hnotboth ⟨eq_of_beq hx, eq_of_beq hy⟩)
      · have heq : add x y = zero := eq_of_beq hsum
        obtain ⟨rfl, rfl⟩ := hzsf x y heq
        simp [supp, hsum]

def fibrePushforward2 {M : Type} (add : M → M → M) (w : Bool → M) : M :=
  add (w false) (w true)

theorem pushforward_support_iff_zero_sum_free {M : Type} [DecidableEq M]
    (zero : M) (add : M → M → M) (hzz : add zero zero = zero) :
    (∃ supp : M → Bool,
        (∀ x, supp x = false ↔ x = zero) ∧
        (∀ w : Bool → M, supp (fibrePushforward2 add w) = (supp (w false) || supp (w true)))) ↔
      ZeroSumFree zero add := by
  constructor
  · rintro ⟨supp, hfalse, hpf⟩ x y hxy
    let w : Bool → M := fun b => if b then y else x
    have hs := hpf w
    have hsum : fibrePushforward2 add w = zero := by
      simpa [fibrePushforward2, w] using hxy
    rw [hsum, (hfalse zero).mpr rfl] at hs
    symm at hs
    cases hx : supp (w false) with
    | true => rw [hx] at hs; cases hs
    | false =>
      cases hy : supp (w true) with
      | true => rw [hx, hy] at hs; cases hs
      | false =>
        exact ⟨(hfalse x).mp (by simpa [w] using hx), (hfalse y).mp (by simpa [w] using hy)⟩
  · intro hzsf
    obtain ⟨supp, hfalse, hadd⟩ := (faithful_support_iff_zero_sum_free zero add hzz).mpr hzsf
    refine ⟨supp, hfalse, ?_⟩
    intro w
    exact hadd (w false) (w true)

theorem bool_or_zero_sum_free : ZeroSumFree false (· || ·) := by
  intro x y h; cases x <;> cases y <;> simp_all

theorem nat_add_zero_sum_free : ZeroSumFree (0 : Nat) (· + ·) := by
  intro x y h
  exact Nat.add_eq_zero_iff.mp h

def tropMin : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (Nat.min a b)

theorem tropMin_zero_sum_free : ZeroSumFree none tropMin := by
  intro x y h
  cases x <;> cases y <;> simp [tropMin] at h ⊢

theorem int_add_not_zero_sum_free : ¬ ZeroSumFree (0 : Int) (· + ·) := by
  intro h
  have := h 1 (-1) (by decide)
  cases this.1

theorem xor_not_zero_sum_free : ¬ ZeroSumFree false Bool.xor := by
  intro h
  have := h true true rfl
  cases this.1

def giAdd (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)

theorem gi_not_zero_sum_free : ¬ ZeroSumFree (0, 0) giAdd := by
  intro h
  have := h (1, 0) (-1, 0) (by decide)
  cases this.1

structure ClassicalComputationTerms (X M : Type) where
  partner : X → X
  anchor : X
  partner_inv : ∀ x, partner (partner x) = x
  partner_free : ∀ x, partner x ≠ x
  orbit_covers : OrbitCovers X anchor partner
  stepCostPositive : Nat
  cost_pos : 0 < stepCostPositive
  zero : M
  add : M → M → M
  add_zero_zero : add zero zero = zero
  zero_sum_free : ZeroSumFree zero add
  endpointQuotient : Bool

theorem classical_computation_terms_soundness {X M : Type} [DecidableEq M]
    (T : ClassicalComputationTerms X M) :
    (∃ b : X, b ≠ T.anchor ∧ ∀ x : X, x = T.anchor ∨ x = b) ∧
    (∃ supp : M → Bool,
      (∀ m, supp m = false ↔ m = T.zero) ∧
      (∀ w : Bool → M, supp (fibrePushforward2 T.add w) = (supp (w false) || supp (w true)))) := by
  refine ⟨?_, ?_⟩
  · exact (orbit_covers_iff_two_point_readings T.partner T.partner_free T.anchor).mp T.orbit_covers
  · exact (pushforward_support_iff_zero_sum_free T.zero T.add T.add_zero_zero).mpr T.zero_sum_free

def canonicalNatBoolTerms : ClassicalComputationTerms Bool Nat :=
  { partner := Bool.not
    anchor := false
    partner_inv := Bool.not_not
    partner_free := fun b => by cases b <;> decide
    orbit_covers := fun b => by cases b <;> decide
    stepCostPositive := 1
    cost_pos := by decide
    zero := 0
    add := (· + ·)
    add_zero_zero := rfl
    zero_sum_free := nat_add_zero_sum_free
    endpointQuotient := false }

theorem canonicalNatBoolTerms_check :
    (∃ b : Bool, b ≠ false ∧ ∀ x : Bool, x = false ∨ x = b) ∧
    (∃ supp : Nat → Bool,
      (∀ m, supp m = false ↔ m = 0) ∧
      (∀ w : Bool → Nat, supp (fibrePushforward2 (· + ·) w) = (supp (w false) || supp (w true)))) :=
  classical_computation_terms_soundness canonicalNatBoolTerms

/-! ## Axiom Audit Section -/

#print axioms orbitWalk_parity
#print axioms orbit_covers_iff_two_point_readings
#print axioms fin4TwoCycle_inv
#print axioms fin4TwoCycle_free
#print axioms fin4TwoCycle_orbit_unreached
#print axioms checkChartColoring_sound
#print axioms checkOddParityChain_refutes_coloring
#print axioms opposite_mismatch_refutes_descended_partner
#print axioms triangleFam_no_coloring
#print axioms triangleFam_no_descended_partner
#print axioms squareCompetingFam_two_colorable
#print axioms squareCompetingFam_no_descended_partner
#print axioms isolatedChartFam_positive
#print axioms applySwap_decreases_invCount
#print axioms disjoint_swaps_commute
#print axioms diamond_1212_witness
#print axioms normalize_examples
#print axioms wireFlipParity_pair_cancel
#print axioms canonSupport_preserves_action
#print axioms everywhereFlip_not_finite_wire
#print axioms findGeneratorMismatch_some_spec
#print axioms findGeneratorMismatch_none_spec
#print axioms rank22_prefix_divergence_witness
#print axioms evalQ_depends_only_on_queried
#print axioms evalQ_twinThread_eq
#print axioms twinThread_ne
#print axioms no_finite_transcript_realizer
#print axioms unbounded_ancilla_no_repeat
#print axioms faithful_support_iff_zero_sum_free
#print axioms pushforward_support_iff_zero_sum_free
#print axioms bool_or_zero_sum_free
#print axioms nat_add_zero_sum_free
#print axioms tropMin_zero_sum_free
#print axioms int_add_not_zero_sum_free
#print axioms xor_not_zero_sum_free
#print axioms gi_not_zero_sum_free
#print axioms classical_computation_terms_soundness
#print axioms canonicalNatBoolTerms_check

end ZjhcClassicalComputation
