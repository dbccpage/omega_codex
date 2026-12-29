import WitnessedDifference.SpinSubsetArea

/-! Finite spin identification from integer amplitudes and the existing subset
Casimir. The checker receives a carrier size and amplitudes. Its result is
computed before any spin label or area reading is supplied. -/
namespace WitnessedDifference.SpinBeforeArea

open SpinSubsetArea
open H3SeedThirdFourth (enumWords countFalse enum_complete enum_spec count_length)
open AreaSpectrumLadder (area2)

def coordinates (sites : Nat) : List (List Bool) :=
  (List.range (sites+1)).flatMap (enumWords sites)

theorem coordinate_iff (sites : Nat) (w : List Bool) :
    w ∈ coordinates sites ↔ w.length = sites := by
  constructor
  · intro h
    obtain ⟨level, _, hw⟩ := List.mem_flatMap.mp h
    exact (enum_spec sites level w hw).1
  · intro h
    apply List.mem_flatMap.mpr
    have counts := count_length w
    exact ⟨countFalse w, List.mem_range.mpr (by omega), enum_complete _ _ _ h rfl⟩

/-- Read a trial integer eigenvalue from one nonzero coordinate. Re-evaluate
the entire eigenvector equation, including every zero coordinate, before
returning it. A nonintegral ratio or a mixed-sector vector cannot pass. -/
def recoverCasimir (sites : Nat) (state : State) : Option Int :=
  let rows := coordinates sites
  match rows.find? (fun w => state w != 0) with
  | none => none
  | some pivot =>
    let q := casimir sites state pivot / state pivot
    if rows.all (fun w => casimir sites state w == q * state w) then some q else none

def NonzeroEigenstate (sites : Nat) (state : State) (q : Int) : Prop :=
  (∃ w, w.length = sites ∧ state w ≠ 0) ∧
    ∀ w, w.length = sites → casimir sites state w = q * state w

/-- Exact specification for every finite carrier and integer amplitude vector. -/
theorem recover_iff (sites : Nat) (state : State) (q : Int) :
    recoverCasimir sites state = some q ↔ NonzeroEigenstate sites state q := by
  unfold recoverCasimir
  dsimp only
  cases hp : (coordinates sites).find? (fun w => state w != 0) with
  | none =>
    constructor
    · intro h; contradiction
    rintro ⟨⟨w, hw, hn⟩, _⟩
    have absent := List.find?_eq_none.mp hp w ((coordinate_iff _ _).mpr hw)
    simp [hn] at absent
  | some pivot =>
    dsimp only
    have hm := List.mem_of_find?_eq_some hp
    have hlen := (coordinate_iff _ _).mp hm
    have hn : state pivot ≠ 0 := by simpa using List.find?_some hp
    constructor
    · intro h
      split at h
      next checked =>
        obtain rfl := Option.some.inj h
        refine ⟨⟨pivot, hlen, hn⟩, ?_⟩
        intro w hw
        exact eq_of_beq (List.all_eq_true.mp checked w ((coordinate_iff _ _).mpr hw))
      next => contradiction
    · rintro ⟨_, eqs⟩
      have ratio : casimir sites state pivot / state pivot = q := by
        rw [eqs pivot hlen, Int.mul_ediv_cancel _ hn]
      rw [ratio]
      have checked : (coordinates sites).all (fun w => casimir sites state w == q * state w) = true := by
        apply List.all_eq_true.mpr
        intro w hw
        exact decide_eq_true (eqs w ((coordinate_iff _ _).mp hw))
      simp [checked]

/-- Decode the measured Casimir on the doubled-spin ladder. The carrier size
bounds the search; it is not used as the answer. A value outside this ladder is
left undecoded. -/
def identifySpin (sites : Nat) (state : State) : Option Nat := do
  let q ← recoverCasimir sites state
  (List.range (sites+1)).find? fun n => (area2 n : Int) == q

theorem distinct_labels (a b : Nat) (eqs : area2 a = area2 b) : a = b := by
  rcases Nat.lt_trichotomy a b with lt | same | gt
  · have h := AreaSpectrumLadder.area2_strict_mono _ _ lt
    omega
  · exact same
  · have h := AreaSpectrumLadder.area2_strict_mono _ _ gt
    omega

private theorem lookup_iff (sites : Nat) (q : Int) (n : Nat) :
    ((List.range (sites+1)).find? (fun d => (area2 d : Int) == q)) = some n ↔
      n ≤ sites ∧ (area2 n : Int) = q := by
  constructor
  · intro found
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some found)),
      eq_of_beq (List.find?_some (p := fun d => (area2 d : Int) == q) found)⟩
  · rintro ⟨bound, level⟩
    cases h : (List.range (sites+1)).find? (fun d => (area2 d : Int) == q) with
    | none =>
      have absent := List.find?_eq_none.mp h n (List.mem_range.mpr (Nat.lt_succ_of_le bound))
      exact False.elim (absent (decide_eq_true level))
    | some d =>
      have same : (area2 d : Int) = q := eq_of_beq (List.find?_some (p := fun d => (area2 d : Int) == q) h)
      exact congrArg some (distinct_labels d n (Int.ofNat_inj.mp (same.trans level.symm)))

/-- An identified spin is exactly a bounded ladder label whose measured
eigenstate is nonzero. Every qualifying label is recovered. -/
theorem identify_iff (sites : Nat) (state : State) (n : Nat) :
    identifySpin sites state = some n ↔
      n ≤ sites ∧ NonzeroEigenstate sites state (area2 n) := by
  rw [← recover_iff]
  unfold identifySpin
  cases observed : recoverCasimir sites state with
  | none => simp
  | some q =>
    change ((List.range (sites+1)).find? (fun d => (area2 d : Int) == q)) = some n ↔
      n ≤ sites ∧ some q = some (area2 n : Int)
    rw [lookup_iff]
    simp [eq_comm]

/-- Satisfying the full coordinate equations does not identify a spin on
the zero vector. Every integer is a formal eigenvalue candidate for it. -/
theorem zero_equations (sites : Nat) (q : Int) (w : List Bool) (hw : w.length = sites) :
    casimir sites (fun _ => 0) w = q * 0 := by
  have h := casimir_symmetric sites (fun _ => 0) w hw
  change casimir sites (fun _ => 0) w = ((sites : Int) * (sites + 2)) * 0 at h
  simpa using h

/-- The zero input is rejected at every carrier size. -/
theorem reject_zero (sites : Nat) : recoverCasimir sites (fun _ => 0) = none := by
  have empty : (coordinates sites).find? (fun _ => false) = none :=
    List.find?_eq_none.mpr (by simp)
  simp only [recoverCasimir, bne_self_eq_false, empty]

def oneSite : State := orbit 1
def sixSite : State := orbit 3

/-- A single occupied site; at six sites the equal-amplitude weight-three layer
has twenty occupied basis coordinates among the sixty-four possible words. -/
theorem preparation_sizes :
    (coordinates 1).length = 2 ∧
    ((coordinates 1).filter (fun w => oneSite w != 0)).length = 1 ∧
    (coordinates 6).length = 64 ∧
    ((coordinates 6).filter (fun w => sixSite w != 0)).length = 20 := by decide

/-- A two-site single-subset basis vector has a nonzero transformed
coordinate outside its support; checking just a pivot would accept 4. -/
def mixed : State
  | [false,true] => 1
  | _ => 0

theorem mixed_control :
    casimir 2 mixed [false,true] = 4 ∧ mixed [true,false] = 0 ∧
    casimir 2 mixed [true,false] = 4 ∧ recoverCasimir 2 mixed = none := by decide

theorem two_site_controls :
    recoverCasimir 2 (orbit 1) = some 8 ∧ identifySpin 2 (orbit 1) = some 2 ∧
    recoverCasimir 2 antisymmetric = some 0 ∧ identifySpin 2 antisymmetric = some 0 ∧
    antisymmetric [false,true] = 1 := by decide

set_option maxRecDepth 8000 in
theorem recovered_fixtures :
    recoverCasimir 1 oneSite = some 3 ∧ identifySpin 1 oneSite = some 1 ∧
    recoverCasimir 6 sixSite = some 48 ∧ identifySpin 6 sixSite = some 6 := by decide

#print axioms coordinate_iff
#print axioms recover_iff
#print axioms distinct_labels
#print axioms identify_iff
#print axioms zero_equations
#print axioms reject_zero
#print axioms preparation_sizes
#print axioms mixed_control
#print axioms two_site_controls
#print axioms recovered_fixtures

end WitnessedDifference.SpinBeforeArea
