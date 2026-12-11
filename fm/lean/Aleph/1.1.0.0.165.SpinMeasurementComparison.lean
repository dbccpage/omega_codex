import Aleph.«1.1.0.0.164.SpinAreaReadings»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/SpinMeasurementComparison.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
Two measurement protocols for OWE-10702. The stored natural is nine times a
squared nonnegative normalized reading. Only homogeneous repetitions are used
to model ordinary addition, so no irrational amplitude needs representation.
The finite cut below is a proposed geometry for an elementary crossing test.
-/
namespace WitnessedDifference.SpinMeasurementComparison

open AreaSpectrumLadder (area2)
open SpinAreaReadings

/-- Nine times the square of the ordinary sum of c copies of one area reading. -/
def ordinarySumSquared (read : Reading) (c : Nat) (b : Bool) (n : Nat) : Nat :=
  (c * c) * read (.hit b) n

/-- Candidate terms: compare homogeneous panels at equal total Casimir signal;
the instrument sums ordinary nonnegative area readings before squaring. -/
def OrdinaryRepeatLaw (read : Reading) : Prop :=
  ∀ a b n d e m, a * area2 n = d * area2 m →
    ordinarySumSquared read a b n = ordinarySumSquared read d e m

theorem linear_has_ordinary_law : OrdinaryRepeatLaw linearSquared := by
  intro a b n d e m signals
  change (a * a) * (area2 n * area2 n) = (d * d) * (area2 m * area2 m)
  calc
    _ = (a * area2 n) * (a * area2 n) := by ac_rfl
    _ = (d * area2 m) * (d * area2 m) := by rw [signals]
    _ = _ := by ac_rfl

/-- Three copies of n against k=n(n+2) copies of spin half suffice. -/
theorem ordinary_law_iff_linear (read : Reading) (terms : ReadingTerms read) :
    OrdinaryRepeatLaw read ↔ ∀ p n, read p n = linearSquared p n := by
  constructor
  · intro law p n
    cases p with
    | miss => exact terms.miss n
    | hit b =>
      let k := area2 n
      have signals : 3 * area2 n = k * area2 1 := Nat.mul_comm 3 k
      have same := law 3 b n k b 1 signals
      simp only [ordinarySumSquared, terms.halfSpin] at same
      change 9 * read (.hit b) n = (k * k) * 9 at same
      change read (.hit b) n = k * k
      omega
  · intro same
    have models : read = linearSquared := funext (fun p => funext (same p))
    rw [models]
    exact linear_has_ordinary_law

/-- At the first noncalibration spin, the two composition instructions conflict. -/
theorem incompatible_instruments (read : Reading) (terms : ReadingTerms read) :
    ¬ (PanelLaw read ∧ OrdinaryRepeatLaw read) := by
  intro ⟨hs, ho⟩
  have sq := realized_panel_selects read terms hs (.hit true) 2
  have ord := ((ordinary_law_iff_linear read terms).mp ho) (.hit true) 2
  change read (.hit true) 2 = 24 at sq
  change read (.hit true) 2 = 64 at ord
  omega

theorem ordinary_panel_controls :
    3 * area2 2 = 8 * area2 1 ∧
    ordinarySumSquared rootSquared 3 true 2 = 216 ∧
    ordinarySumSquared rootSquared 8 false 1 = 576 ∧
    ordinarySumSquared linearSquared 3 true 2 = 576 ∧
    ordinarySumSquared linearSquared 8 false 1 = 576 := by decide

/-- TFQ-2304's tabulated ordinary-area degeneracy, expressed as a possible
measurement at independently labeled hits and the same fixed scale. -/
def SpinThreeComparison (read : Reading) : Prop :=
  ordinarySumSquared read 1 true 6 = ordinarySumSquared read 4 false 1

theorem spin_three_measurement (read : Reading) (terms : ReadingTerms read) :
    SpinThreeComparison read ↔ read (.hit true) 6 = 144 := by
  change 1 * read (.hit true) 6 = 16 * read (.hit false) 1 ↔ _
  rw [Nat.one_mul, terms.halfSpin]


/-- The tabulated degeneracy distinguishes the named rival, if it can be
measured. Even matching every root reading up to spin three still permits
disagreement at spin seven halves. -/
theorem scope_of_spin_three_measurement :
    SpinThreeComparison rootSquared ∧ ¬ SpinThreeComparison linearSquared ∧
    ReadingTerms (delayedSquared 6) ∧ SpinThreeComparison (delayedSquared 6) ∧
    rootSquared (.hit true) 7 < delayedSquared 6 (.hit true) 7 := by
  obtain ⟨terms, _, next⟩ := finite_calibration_boundary 6 (by decide)
  refine ⟨rfl, ?_, terms, rfl, next true⟩
  intro same
  have wrong := (spin_three_measurement linearSquared linear_terms).mp same
  change 2304 = 144 at wrong
  contradiction

/-- An edge between two vertices classified by a decidable two-sided cut.
A change of side on this elementary edge is defined to be one crossing. -/
structure Edge where
  site : Bool
  startSide : Bool
  endSide : Bool
  deriving DecidableEq

def Edge.rev (e : Edge) : Edge := ⟨e.site, e.endSide, e.startSide⟩

def detectSides (s t : Bool) : Piercing :=
  if s = t then .miss else .hit t

def detect (e : Edge) : Piercing := detectSides e.startSide e.endSide

theorem detect_miss_iff (e : Edge) : detect e = .miss ↔ e.startSide = e.endSide := by
  rcases e with ⟨i,s,t⟩
  cases s <;> cases t <;> simp [detect, detectSides]

theorem reverse_edge (e : Edge) : detect e.rev = reverse (detect e) := by
  rcases e with ⟨i,s,t⟩
  cases s <;> cases t <;> rfl

/-- The cut only counts consecutive changes the observer actually records. -/
def crossingCount (s : Bool) : List Bool → Nat
  | [] => 0
  | t :: ts => (if s = t then 0 else 1) + crossingCount t ts

def finish (s : Bool) : List Bool → Bool
  | [] => s
  | t :: ts => finish t ts

def signedHit : Piercing → Int
  | .miss => 0
  | .hit true => 1
  | .hit false => -1

def sideValue (s : Bool) : Int := if s then 1 else 0

def signedCount (s : Bool) : List Bool → Int
  | [] => 0
  | t :: ts => signedHit (detectSides s t) + signedCount t ts

theorem signed_edge (s t : Bool) :
    signedHit (detectSides s t) = sideValue t - sideValue s := by
  cases s <;> cases t <;> decide

/-- Signed flux telescopes even when individual opposite piercings are lost. -/
theorem signed_path (s : Bool) (ts : List Bool) :
    signedCount s ts = sideValue (finish s ts) - sideValue s := by
  induction ts generalizing s with
  | nil => simp [signedCount, finish]
  | cons t ts ih =>
    simp only [signedCount, finish, signed_edge, ih]
    omega

/-- The pair of endpoint classifications cannot recover the unsigned count
on all recorded paths. A two-step transverse return and a stationary path
have the same endpoints and the same signed flux. -/
theorem no_endpoint_crossing_count :
    ¬ ∃ count : Bool → Bool → Nat,
      ∀ s ts, count s (finish s ts) = crossingCount s ts := by
  rintro ⟨count, all⟩
  have still := all false [false, false]
  have across := all false [true, false]
  change count false false = 0 at still
  change count false false = 2 at across
  omega

/-- The spin mark belongs to an undirected edge; orientation belongs to the
cut detector. No calibration on one site records a spin at another site. -/
structure Marking where
  spin : Edge → Nat
  undirected : ∀ e, spin e.rev = spin e

def siteMark (other : Nat) : Marking where
  spin e := if e.site then other else 1
  undirected _ := rfl

def crossing (site : Bool) : Edge := ⟨site, false, true⟩

def measured (read : Reading) (marks : Marking) (e : Edge) : Nat :=
  read (detect e) (marks.spin e)

theorem measurement_reversal (read : Reading) (terms : ReadingTerms read)
    (marks : Marking) (e : Edge) : measured read marks e.rev = measured read marks e := by
  simp only [measured, reverse_edge, marks.undirected, terms.orientation]

/-- Both worlds can use the very same selected squared-response instrument;
the mark varies only on the second site. Quantification includes both
orientations and all same-side elementary observations on the reference site. -/
theorem calibrated_geometry_two_markings :
    PanelLaw rootSquared ∧
    (∀ e : Edge, e.site = false →
      measured rootSquared (siteMark 2) e = measured rootSquared (siteMark 3) e) ∧
    detect (crossing false) = detect (crossing true) ∧
    measured rootSquared (siteMark 2) (crossing false) = 9 ∧
    measured rootSquared (siteMark 2) (crossing true) = 24 ∧
    measured rootSquared (siteMark 3) (crossing true) = 45 := by
  refine ⟨(panel_law_iff_root rootSquared root_terms).mpr (by intros; rfl), ?_,
    rfl, rfl, rfl, rfl⟩
  intro e onReference
  simp [measured, siteMark, onReference]

/-- An actual paired hit measurement identifies its doubled spin on the
strict-response terms. This applies to either calibrated composition law. -/
theorem equal_hit_reads_iff_spin (read : Reading) (terms : ReadingTerms read)
    (b c : Bool) (n m : Nat) : read (.hit b) n = read (.hit c) m ↔ n = m := by
  have ignoreSign : ∀ (u v : Bool) (i : Nat), read (.hit u) i = read (.hit v) i := by
    intro u v i
    cases u <;> cases v
    · rfl
    · exact terms.orientation (.hit true) i
    · exact terms.orientation (.hit false) i
    · rfl
  rw [ignoreSign c b m]
  constructor
  · intro same
    rcases Nat.lt_trichotomy n m with lt | eq | gt
    · have := terms.increasing b n m lt
      omega
    · exact eq
    · have := terms.increasing b m n gt
      omega
  · rintro rfl
    rfl

/-- A local gain scales an ordinary area reading, so its square scales the
stored output. The natural-valued gains suffice for the independence test. -/
def gainRead (gain : Bool → Nat) (read : Reading) (marks : Marking) (e : Edge) : Nat :=
  (gain e.site * gain e.site) * measured read marks e

def localGain (other : Nat) (site : Bool) : Nat := if site then other else 1

/-- A second countermodel keeps the spin labeling fixed, including on the
test edge. Calibrating one site does not establish transport of its gain. -/
theorem calibrated_geometry_two_gains :
    (∀ e : Edge, e.site = false →
      gainRead (localGain 1) rootSquared (siteMark 1) e =
        gainRead (localGain 2) rootSquared (siteMark 1) e) ∧
    gainRead (localGain 1) rootSquared (siteMark 1) (crossing false) = 9 ∧
    gainRead (localGain 1) rootSquared (siteMark 1) (crossing true) = 9 ∧
    gainRead (localGain 2) rootSquared (siteMark 1) (crossing true) = 36 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro e reference
  simp [gainRead, localGain, reference]

/-- An independently prepared spin-half hit at each site tests gain transport
on this family. Having a reference that cannot be prepared at the second
site supplies no such comparison. -/
theorem transfer_halfspin_tests_gain (read : Reading) (terms : ReadingTerms read)
    (gain : Bool → Nat) :
    gainRead gain read (siteMark 1) (crossing false) =
      gainRead gain read (siteMark 1) (crossing true) ↔ gain false = gain true := by
  change (gain false * gain false) * read (.hit true) 1 =
    (gain true * gain true) * read (.hit true) 1 ↔ gain false = gain true
  rw [terms.halfSpin]
  have strict : ∀ a b : Nat, a < b → a*a < b*b := by
    intro a b h
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt h))
      (Nat.mul_lt_mul_of_pos_left h (by omega))
  constructor
  · intro out
    rcases Nat.lt_trichotomy (gain false) (gain true) with lt | eq | gt
    · have h := strict _ _ lt
      omega
    · exact eq
    · have h := strict _ _ gt
      omega
  · intro eq
    change (gain false * gain false) * 9 = (gain true * gain true) * 9
    rw [eq]

#print axioms linear_has_ordinary_law
#print axioms ordinary_law_iff_linear
#print axioms incompatible_instruments
#print axioms ordinary_panel_controls
#print axioms spin_three_measurement
#print axioms scope_of_spin_three_measurement
#print axioms detect_miss_iff
#print axioms reverse_edge
#print axioms signed_edge
#print axioms signed_path
#print axioms no_endpoint_crossing_count
#print axioms measurement_reversal
#print axioms calibrated_geometry_two_markings
#print axioms equal_hit_reads_iff_spin
#print axioms calibrated_geometry_two_gains
#print axioms transfer_halfspin_tests_gain

end WitnessedDifference.SpinMeasurementComparison
