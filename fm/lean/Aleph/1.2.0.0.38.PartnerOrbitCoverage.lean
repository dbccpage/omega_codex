import Aleph.«1.2.0.0.22.EncounterPerformance»
import Aleph.«1.1.0.0.115.MarkBytePositions»

/-!
# Aleph.«1.2.0.0.38.PartnerOrbitCoverage»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/PartnerOrbitCoverage.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.38.PartnerOrbitCoverage` is a filing address.
-/


/-! OWE-05, Grade 5 rank 19. The anchor and partner operation are supplied.
The two positions of the mark are interpreted relative to this anchor. -/

namespace OmegaCodex.Cosmos.PartnerOrbitCoverage

open WitnessedDifference
open BoundaryReceipt ReceiptAdmission MarkBytePositions EncounterPerformance

def walk {X : Type} (partner : X → X) (a : X) : Nat → X
  | 0 => a
  | n + 1 => partner (walk partner a n)

/-- Return in two steps at the anchor suffices for every word in this one operation. -/
theorem walk_parity {X : Type} (p : X → X) (a : X) (back : p (p a) = a) (n : Nat) :
    walk p a n = if n % 2 = 0 then a else p a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih]
    by_cases even : n % 2 = 0
    · simp [even, show (n + 1) % 2 ≠ 0 by omega]
    · simp [even, show (n + 1) % 2 = 0 by omega, back]

def position {X : Type} (p : X → X) (a : X) (i : BytePosition) : X :=
  if i = 0 then a else p a

/-- Compare each reading to the anchor's reading. Complementing both readings
retains this comparison. The receiver itself does not choose the anchor. -/
def reading {X : Type} (report : X → Bool) (a x : X) : Bool := report x != report a

theorem binds_positions {X : Type} (p : X → X) (a : X) (report : X → Bool)
    (apart : report (p a) ≠ report a) : Binds (position p a) (reading report a) := by
  intro i
  rcases byte_positions_apart.2 i with rfl | rfl
  · change (report a != report a) = false
    simp
  · change (report (p a) != report a) = true
    simpa using apart

def ReachesAll {X : Type} (p : X → X) (a : X) : Prop := ∀ x, ∃ n, walk p a n = x

theorem covers_iff_reaches {X : Type} (p : X → X) (a : X) (back : p (p a) = a) :
    Covers (position p a) ↔ ReachesAll p a := by
  constructor
  · intro covers x
    obtain ⟨i, rfl⟩ := covers x
    rcases byte_positions_apart.2 i with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro reaches x
    obtain ⟨n, rfl⟩ := reaches x
    rw [walk_parity p a back n]
    split
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem licensed_iff_reaches {X : Type} (p : X → X) (a : X) (report : X → Bool)
    (back : p (p a) = a) (apart : report (p a) ≠ report a) (scope : Nat) :
    Licensed markBytes scope scope (reading report a) ↔ ReachesAll p a :=
  (OccurrenceChartGluing.bound_license_iff_coverage (offer_and_missing_offer scope).2.1
    (position p a) (reading report a) (binds_positions p a report apart)).trans
    (covers_iff_reaches p a back)

theorem unique_occurrence_of_reaches {X : Type} (p : X → X) (a : X) (report : X → Bool)
    (back : p (p a) = a) (apart : report (p a) ≠ report a) (scope : Nat)
    (reaches : ReachesAll p a) :
    ∃ o : Aleph.Unpointed.UnorderedOccurrence X, FirstThings.Denotes FirstThings.inscription o ∧
      ∀ other, FirstThings.Denotes FirstThings.inscription other → other = o :=
  licensed_has_unique_occurrence ((licensed_iff_reaches p a report back apart scope).2 reaches)

/-- For either party separately, all carriers compatible with its actual view count. -/
theorem warrants_license_iff {H V : Type} {X : H → Type} (view : H → V) (here : H)
    (p : ∀ h, X h → X h) (a : ∀ h, X h) (report : ∀ h, X h → Bool)
    (back : ∀ h, p h (p h (a h)) = a h) (apart : ∀ h, report h (p h (a h)) ≠ report h (a h))
    (scope : Nat) :
    WarrantsAt view (fun h => Licensed markBytes scope scope (reading (report h) (a h))) here ↔
      ∀ h, view h = view here → ReachesAll (p h) (a h) := by
  apply (warrantsAt_iff _ _ _).trans
  constructor <;> intro all h same
  · exact (licensed_iff_reaches _ _ _ (back h) (apart h) scope).1 (all h same)
  · exact (licensed_iff_reaches _ _ _ (back h) (apart h) scope).2 (all h same)

def flipWithinCycle (x : Bool × Bool) : Bool × Bool := (x.1, !x.2)

/-- Every word has the same reading as on Bool. Even global freeness and
involutivity leave the other component invisible to the anchored experiment. -/
theorem two_cycles_control (scope : Nat) :
    (∀ x, flipWithinCycle (flipWithinCycle x) = x ∧ flipWithinCycle x ≠ x) ∧
    (∀ n, walk flipWithinCycle (false, false) n = (false, walk Bool.not false n)) ∧
    Licensed markBytes scope scope (reading id false) ∧
    ¬ Licensed markBytes scope scope (reading Prod.snd (false, false)) := by
  have same (n : Nat) : walk flipWithinCycle (false, false) n = (false, walk Bool.not false n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [walk, ih]; rfl
  have free (x : Bool × Bool) : flipWithinCycle (flipWithinCycle x) = x ∧ flipWithinCycle x ≠ x := by
    obtain ⟨i, b⟩ := x
    cases i <;> cases b <;> decide
  refine ⟨free, same, (licensed_iff_reaches Bool.not false id rfl (by decide) scope).2 ?_,
    fun license => ?_⟩
  · intro x
    cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · obtain ⟨n, hn⟩ := (licensed_iff_reaches flipWithinCycle (false, false) Prod.snd rfl (by decide) scope).1
      license (true, false)
    rw [same n] at hn
    exact Bool.noConfusion (congrArg Prod.fst hn)

/-- For any proposed covering pair, changing one coordinate of each yields a missed vertex. -/
theorem two_cycles_have_no_occurrence : ¬ Nonempty (Aleph.Unpointed.UnorderedOccurrence (Bool × Bool)) := by
  rintro ⟨o⟩
  induction o using Quot.ind with
  | _ label =>
    obtain ⟨a, b, _, covers⟩ := label
    rcases covers (!a.1, !b.2) with eq | eq
    · have bad : (!a.1) = a.1 := congrArg Prod.fst eq
      exact (by decide : ∀ x : Bool, (!x) ≠ x) _ bad
    · have bad : (!b.2) = b.2 := congrArg Prod.snd eq
      exact (by decide : ∀ x : Bool, (!x) ≠ x) _ bad

end OmegaCodex.Cosmos.PartnerOrbitCoverage
