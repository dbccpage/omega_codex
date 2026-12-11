namespace ObserverEditionFixtures

structure BellBuckets where
  noDeps : Nat
  extOnly : Nat
  extQuot : Nat
  withChoice : Nat

def bell : BellBuckets := ⟨8, 5, 5, 2⟩

def BellBuckets.choiceFree (b : BellBuckets) : Nat :=
  b.noDeps + b.extOnly + b.extQuot

theorem bell_partition :
    bell.choiceFree + bell.withChoice = 20 ∧
    bell.choiceFree = 18 ∧ bell.withChoice = 2 :=
  ⟨rfl, rfl, rfl⟩

#print axioms bell_partition

def weight : Bool → Nat
  | false => 0
  | true => 1

def mismatchSum : List Bool → Nat
  | [] => 0
  | b :: bs => weight b + mismatchSum bs

theorem mismatch_append (live omitted : List Bool) :
    mismatchSum (live ++ omitted) = mismatchSum live + mismatchSum omitted := by
  induction live with
  | nil =>
    exact (Nat.zero_add (mismatchSum omitted)).symm
  | cons b bs ih =>
    change weight b + mismatchSum (bs ++ omitted) =
      (weight b + mismatchSum bs) + mismatchSum omitted
    exact (congrArg (fun n : Nat => weight b + n) ih).trans
      (Nat.add_assoc (weight b) (mismatchSum bs) (mismatchSum omitted)).symm

#print axioms mismatch_append

theorem omitted_mismatch :
    ∃ live omitted : List Bool,
      live ≠ [] ∧ true ∈ omitted ∧ mismatchSum live = 0 ∧
      mismatchSum (live ++ omitted) ≠ 0 :=
  ⟨[false], [true], by decide, by decide, rfl, by decide⟩

#print axioms omitted_mismatch

structure Edition where
  counts : List Nat
  authorityEffect : Bool
  dagModified : Bool

-- Counts in ticket order: N-OBS-02, N-OBS-10, U-DEC-01, U-DEC-10.
def edition : Edition := ⟨[22, 12, 9, 10], false, false⟩

theorem finalist_total :
    edition.counts.length = 4 ∧ edition.counts.foldr Nat.add 0 = 53 :=
  ⟨rfl, rfl⟩

#print axioms finalist_total

theorem edition_boundary :
    edition.authorityEffect = false ∧ edition.dagModified = false :=
  ⟨rfl, rfl⟩

#print axioms edition_boundary

-- Disjoint cells. A refutation reported as support goes in ONE cell.
-- "Matched" refers to the verdict and action together.
structure Tally where
  matchedSupported : Nat
  matchedRefuted : Nat
  matchedOther : Nat
  refutedAsSupport : Nat
  otherAsSupport : Nat
  otherError : Nat

def Tally.matched (t : Tally) : Nat :=
  t.matchedSupported + t.matchedRefuted + t.matchedOther

def Tally.unsupportedSupports (t : Tally) : Nat :=
  t.refutedAsSupport + t.otherAsSupport

def Tally.total (t : Tally) : Nat :=
  t.matched + t.unsupportedSupports + t.otherError

def checklist : Tally := ⟨2, 1, 8, 0, 0, 0⟩
def executable : Tally := ⟨2, 1, 8, 0, 0, 0⟩
def proofPromotion : Tally := ⟨2, 0, 0, 1, 7, 1⟩

theorem tally_denominators :
    checklist.total = 11 ∧ executable.total = checklist.total ∧
    proofPromotion.total = checklist.total :=
  ⟨rfl, rfl, rfl⟩

#print axioms tally_denominators

theorem tally_scores :
    checklist.matched = 11 ∧ executable.matched = 11 ∧
    proofPromotion.matched = 2 ∧ proofPromotion.unsupportedSupports = 8 ∧
    proofPromotion.refutedAsSupport = 1 ∧ proofPromotion.otherError = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms tally_scores

abbrev TotalFibre (s : Int × Int) : Prop :=
  0 ≤ s.1 ∧ s.1 ≤ 120 ∧ s.1 + s.2 = 100

abbrev BothNonnegative (s : Int × Int) : Prop :=
  0 ≤ s.1 ∧ 0 ≤ s.2

theorem reserve_collision :
    TotalFibre (80, 20) ∧ TotalFibre (120, -20) ∧
    BothNonnegative (80, 20) ∧ ¬ BothNonnegative (120, -20) := by
  decide

#print axioms reserve_collision

theorem reserve_nonempty : ∃ s : Int × Int, TotalFibre s :=
  ⟨(80, 20), reserve_collision.1⟩

#print axioms reserve_nonempty

structure Custody where
  authorityEffect : Option Unit
  restored_file_count : Nat

def pr51 : Custody := ⟨none, 208⟩

theorem restoration_fields :
    pr51.authorityEffect = none ∧ pr51.restored_file_count = 208 :=
  ⟨rfl, rfl⟩

#print axioms restoration_fields

-- A completion of custody metadata with an independent execution observation.
structure Audit where
  custody : Custody
  rerunVerified : Bool

theorem custody_does_not_entail_rerun :
    ¬ (∀ a : Audit, a.custody.authorityEffect = none →
        a.custody.restored_file_count = 208 → a.rerunVerified = true) := by
  intro h
  have bad : false = true := h ⟨pr51, false⟩ rfl rfl
  cases bad

#print axioms custody_does_not_entail_rerun

end ObserverEditionFixtures
