import Aleph.«0.3.0.3.0.FinitePractice»
import Aleph.«0.2.1.2.0.FeatureReports»
import Aleph.«0.8.2.0.0.PassageCertificates»

/-!
# Interpreting four-occasion practice in the passage machine

The domain is the supplied enumeration of Fin 4. A Boolean lesson becomes the
list of positions on which it returns true. Practice stores the newest feature
first; the passage appends its column. Reversing the column readings gives the
practice report on every occasion. A successful lesson requires a retained,
protected ordered pair and the funding and license of the source machine.
-/

namespace Aleph.PracticePassage

open PrimitivePassage OmegaCodex.Genesis.GenesisReadings PassageReports PassageCertificates

def featureColumn (f : Fin 4 → Bool) : List Nat :=
  (FinitePractice.world4.filter f).map Fin.val

theorem featureColumn_mem (f : Fin 4 → Bool) (a : Fin 4) :
    a.val ∈ featureColumn f ↔ f a = true := by
  unfold featureColumn
  constructor
  · intro member
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp member
    have same : b = a := Fin.ext eq
    simpa [same] using (List.mem_filter.mp hb).2
  · intro bit
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨FinitePractice.world4_complete a, bit⟩, rfl⟩

theorem feature_bit (f : Fin 4 → Bool) (a : Fin 4) :
    decide (a.val ∈ featureColumn f) = f a := by
  cases bit : f a with
  | false =>
    apply decide_eq_false
    intro h
    have t := (featureColumn_mem f a).mp h
    simp [bit] at t
  | true => exact decide_eq_true ((featureColumn_mem f a).mpr bit)

def columns (fs : List (Fin 4 → Bool)) := (fs.map featureColumn).reverse

theorem practice_readout (fs : List (Fin 4 → Bool)) (a : Fin 4) :
    readout fs a = fs.map (fun f => f a) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [readout, ih]

theorem reading_features (fs : List (Fin 4 → Bool)) (a : Fin 4) :
    columnReading (columns fs) a.val = (readout fs a).reverse := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change columnReading ((featureColumn f :: fs.map featureColumn).reverse) a.val =
      (f a :: readout fs a).reverse
    rw [List.reverse_cons, reading_append_column, feature_bit, List.reverse_cons]
    exact congrArg (· ++ [f a]) ih

theorem same_reading (p : FinitePractice.State) (a : Fin 4) :
    columnReading (columns p.features) a.val = (FinitePractice.report p a).reverse := by
  rw [reading_features, practice_readout]
  rfl

theorem mistake_iff (p : FinitePractice.State) (a b : Fin 4) :
    FinitePractice.mistake p a b = true ↔
      Obstruction.O (FinitePractice.report p) FinitePractice.parity a b := by
  simp [FinitePractice.mistake, Obstruction.O]

/-- At a witnessed error, learning with a separating lesson executes a new
report. Dropping the most recent feature recovers each old report. -/
theorem learn_repairs {lesson : FinitePractice.Lesson} {p : FinitePractice.State} {a b : Fin 4}
    (wrong : FinitePractice.mistake p a b = true) (separates : lesson a b a ≠ lesson a b b) :
    let q := FinitePractice.learn lesson p (a, b)
    q.ledger = (a, b) :: p.ledger ∧
    (∀ x, (FinitePractice.report q x).tail = FinitePractice.report p x) ∧
    ¬ Obstruction.O (FinitePractice.report q) FinitePractice.parity a b := by
  simp only [FinitePractice.learn, wrong, if_true, FinitePractice.report, List.map_cons]
  refine ⟨True.intro, fun _ => rfl, ?_⟩
  intro collision
  exact separates (List.cons.inj collision.1).1

/-- Both machines execute the same new bit at every occasion, under their
respective guards. The passage certificate also records discharge, the old
report projection and the payment of one budget unit. -/
theorem learn_as_passage (h : List PEvent) (p : FinitePractice.State)
    (lesson : FinitePractice.Lesson) (a b : Fin 4)
    (observed : (replayP h genesisP).obs = some (columns p.features))
    (protectedPair : (a.val, b.val) ∈ (replayP h genesisP).prot)
    (wrong : FinitePractice.mistake p a b = true)
    (separates : lesson a b a ≠ lesson a b b)
    (authorized : (Operation.extend (featureColumn (lesson a b))).authorized (replayP h genesisP) = true) :
    let s := replayP h genesisP
    let op := Operation.extend (featureColumn (lesson a b))
    let t := step s op.event
    let q := FinitePractice.learn lesson p (a, b)
    Certificate h s op t (a.val, b.val) 1 .projectOldReport ∧
    t.obs = some (columns q.features) ∧
    ∀ x, columnReading (columns q.features) x.val = (FinitePractice.report q x).reverse := by
  let s := replayP h genesisP
  let f := lesson a b
  let op := Operation.extend (featureColumn f)
  let t := step s op.event
  have old := (mistake_iff p a b).mp wrong
  have retained := reachable_protected_pair h a.val b.val protectedPair
  have before : obstP s a.val b.val = true :=
    (reachable_obstruction_iff h _ observed a.val b.val).mpr
      ⟨retained.1, protectedPair, by rw [same_reading, same_reading, old.1], retained.2.2.1⟩
  have hf : sepCol (featureColumn f) a.val b.val = true := by
    simpa [sepCol, feature_bit, f] using separates
  have gates := authorized
  simp only [Operation.authorized, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at gates
  have after : obstP t a.val b.val = false :=
    extension_resolves s (featureColumn f) a.val b.val _ observed gates.2.1 hf
      gates.2.2 gates.1.2 gates.1.1
  refine ⟨(check_iff_certificate h s op t (a.val, b.val) 1 .projectOldReport).mp ?_, ?_, same_reading _⟩
  · exact decide_eq_true ⟨rfl, authorized, rfl, before, after, rfl, rfl⟩
  · change (step s op.event).obs = _
    rw [authorized_step observed authorized]
    simp [FinitePractice.learn, wrong, columns, Operation.columns]

/-- A performed finite replay for a need-free lesson selected from the pool. -/
def practiceHistory : List PEvent :=
  [.admitOcc 0, .admitOcc 1, .admitOcc 2, .admitOcc 3,
   .assertWit 0 1, .admitWit 0 1, .protect 0 1, .declareObs, .setBudget 1]

theorem pool_lesson_replay :
    let s := replayP practiceHistory genesisP
    let f := FinitePractice.poolLesson 0 1
    let op := Operation.extend (featureColumn f)
    let q := FinitePractice.learn FinitePractice.poolLesson FinitePractice.bare (0, 1)
    check practiceHistory s op (step s op.event) (0, 1) 1 .projectOldReport = true ∧
    (step s op.event).obs = some (columns q.features) ∧
    FinitePractice.mistake q 0 1 = false := by decide

#print axioms featureColumn_mem
#print axioms reading_features
#print axioms mistake_iff
#print axioms learn_repairs
#print axioms learn_as_passage
#print axioms pool_lesson_replay

end Aleph.PracticePassage
